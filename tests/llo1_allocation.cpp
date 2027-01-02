// Exercise the collective failure path without exhausting host memory.
#include "../native/LLO1Runtime.hpp"
#include <new>
#include <stdexcept>

extern "C" int allocation_failure_test() {
    using namespace llvos::cpu;
    Runtime rt(MPI_COMM_WORLD);
    rt.processes = rt.ranks;
    rt.nextRegion = 7;
    auto *result = rt.allocateRegion(24, [&](Word &request) -> Slice * {
        request = 8;
        if (rt.rank == 1) throw std::bad_alloc();
        if (rt.rank == 2) throw std::length_error("test allocation");
        return rt.create(3, 64, 0, &request);
    });
    return !result && rt.message() ==
        "allocation failed on MPI rank 1 for region 7 (24 bytes total, requested chunk 8 bytes)";
}
