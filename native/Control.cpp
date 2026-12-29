#include "Memory.hpp"

#include <algorithm>
#include <array>

namespace llvos {

Word Control::lookup(Word slot) const {
    const auto id = sites.at(slot);
    require(id != UINT64_MAX, "unbound resource slot");
    return id;
}

Word Control::issue(Word slot) {
    require(next != UINT64_MAX, "resource generation exhausted");
    return sites.at(slot) = next++;
}

Word Control::resolve(Word slot, Word literal) {
    if (argumentSite == UINT64_MAX) return literal;
    require(argumentSite == slot && !literal, "dynamic argument bound to the wrong launch");
    argumentSite = UINT64_MAX;
    return argument;
}

// No MPI calls, including on destruction. All independently reachable
// private peaks have already been charged to the appropriate host.
Word Control::scratch(const World &world, Word step, Word op, Word slot, Word offset, Word value) {
    if (op == 8) {
        require(value && nextLocal != UINT64_MAX, "invalid rank-private allocation");
        const auto inserted = buffers.try_emplace(slot);
        require(inserted.second, "duplicate rank-private allocation");
        inserted.first->second.generation = nextLocal++;
        inserted.first->second.cells.resize(value);
    }
    auto &buffer = buffers.at(slot);
    if (op == 9) buffer.cells.at(offset) = value;
    if (op == 10) value = buffer.cells.at(offset);
    world.protocolTrace.event("flow-local", step, buffer.generation, op, slot, offset, value);
    world.lifetimeTrace.event("flow-local", step, buffer.generation, op, slot, offset, value);
    if (op == 11) buffers.erase(slot);
    return value;
}

// Match Storage.command and Control.rename. Only site references are
// remapped: counts, offsets, literal arguments and physical PIDs are data.
void Control::translate(std::vector<Word> &d) {
    const Word code = d.at(0);
    auto bind = [&](size_t i) { d.at(i) = issue(d.at(i)); };
    auto use = [&](size_t i) { d.at(i) = lookup(d.at(i)); };
    switch (code) {
    case 0: bind(1); break;                      // alloc
    case 1:                                     // launch
        if (!d.at(3)) d.at(4) = resolve(d.at(1), d.at(4));
        bind(1); use(2);
        break;
    case 11: bind(1); use(2); break;             // startRead
    case 12:                                    // stencil
        require(d.size() >= 11, "incomplete stencil descriptor");
        d[d.size() - 3] = resolve(d.at(1), d[d.size() - 3]);
        bind(1); use(2); use(3);
        break;
    case 2: case 5: case 7: case 8: use(1); break;
    case 3:
        if (readRange) {
            Memory::clipRead(d, *readRange);
            readRange.reset();
        }
        bind(1); use(2);
        if (d.at(4) == 2) use(5);                // accumulation group
        break;
    case 4: case 9: use(1); bind(2); break;      // window read, shard.sum
    case 6:
        if (argumentSite != UINT64_MAX) {
            require(!d.at(2), "cannot replace a field contribution");
            const Word value = resolve(d.at(1), 0);
            for (size_t i = 5; i < d.size(); i += 2) {
                require(!d[i], "nonzero argument template");
                d[i] = value;
            }
        }
        use(1);
        if (d.at(2)) for (size_t i = 5; i < d.size(); i += 2) use(i);
        break;
    case 10: case 13: use(1); use(2); break;     // shard.fill, finishRead
    case 14:                                    // slice argument
        bind(1); use(2);
        if (d.at(3) == 2) use(4);
        break;
    case 15:                                    // slice dispatch
        d.at(3) = resolve(d.at(1), d.at(3));
        use(1);
        break;
    case 16: use(1); break;                      // return one argument
    default: throw std::runtime_error("invalid control memory command");
    }
}

namespace {
using Message = std::array<Word, 3>;
constexpr int notifyTag = 5, confirmTag = 6, resumeTag = 7;

void send(const Message &message, int rank, int tag) {
    mpi(MPI_Send(message.data(), 3, MPI_UINT64_T, rank, tag, MPI_COMM_WORLD));
}

Message receive(int rank, int tag, Word id, Word round) {
    Message actual{};
    MPI_Status status;
    mpi(MPI_Recv(actual.data(), 3, MPI_UINT64_T, rank, tag, MPI_COMM_WORLD, &status));
    int count;
    mpi(MPI_Get_count(&status, MPI_UINT64_T, &count));
    require(status.MPI_SOURCE == rank && status.MPI_TAG == tag && count == 3 &&
            actual[0] == id && actual[1] == round && actual[2] <= 1,
            "inconsistent control delivery");
    return actual;
}
} // namespace

// No communicator construction or barrier. Only holders of the projected
// rights enter this handshake. Tags 0..4 belong to data-plane operations.
Word Control::choose(const World &world, Word step, bool decide, Word id, Word value,
                     const Word *members, Word count) {
    require(count && members && count <= static_cast<Word>(world.size), "invalid choice members");
    const auto owner = static_cast<int>(members[0]);
    require(decide == (world.rank == owner), "wrong choice role");
    auto &round = rounds[id];
    require(round != UINT64_MAX, "choice generation exhausted");
    const auto &trace = world.protocolTrace;
    if (decide) {
        require(value <= 1, "expected a boolean decision");
        const Message message{id, round, value};
        trace.event("flow-decide", step, id, round, value);
        for (Word i = 1; i < count; ++i) send(message, members[i], notifyTag);
        for (Word i = 1; i < count; ++i) {
            const Word peer = members[i];
            require(receive(peer, confirmTag, id, round) == message, "wrong choice confirmation");
            trace.event("flow-confirm", step, id, round, peer);
        }
        for (Word i = 1; i < count; ++i) send(message, members[i], resumeTag);
    } else {
        require(std::find(members + 1, members + count, static_cast<Word>(world.rank)) != members + count,
                "unexpected decision receiver");
        const auto message = receive(owner, notifyTag, id, round);
        value = message[2];
        // Consume the right only after matching the actual delivery.
        trace.event("flow-receive", step, id, round, owner, value);
        send(message, owner, confirmTag);
        require(receive(owner, resumeTag, id, round) == message, "wrong choice continuation");
    }
    trace.event("flow-sync", step, id, round, value);
    ++round;
    return value;
}

} // namespace llvos
