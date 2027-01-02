#include "ObjectCache.hpp"
#include <llvm-c/Core.h>
#include <llvm-c/TargetMachine.h>
#include <llvm/ADT/StringRef.h>
#include <llvm/Support/SHA256.h>
#include <cerrno>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fcntl.h>
#include <memory>
#include <sys/stat.h>
#include <system_error>
#include <unistd.h>

namespace llvos {
namespace {

constexpr size_t maxObject = 128 * 1024 * 1024;
constexpr size_t digestLength = 64;
constexpr std::string_view magic = "LLVOS-ORC-1\n";

struct File {
    int fd;
    ~File() { if (fd >= 0) close(fd); }
};

// Frame every field so that different tuples cannot have the same encoding.
std::string digest(std::initializer_list<std::string_view> fields) {
    llvm::SHA256 hash;
    for (auto field : fields) {
        const std::string prefix = std::to_string(field.size()) + ":";
        hash.update(llvm::StringRef(prefix.data(), prefix.size()));
        hash.update(llvm::StringRef(field.data(), field.size()));
    }
    constexpr char digits[] = "0123456789abcdef";
    std::string result;
    result.reserve(digestLength);
    for (auto b : hash.final()) {
        result += digits[b >> 4];
        result += digits[b & 15];
    }
    return result;
}

bool privateFile(const struct stat &st) {
    return st.st_uid == geteuid() && !(st.st_mode & (S_IRWXG | S_IRWXO));
}

bool transfer(int fd, char *data, size_t size, bool writing) {
    while (size) {
        const auto n = writing ? write(fd, data, size) : read(fd, data, size);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return false;
        data += n;
        size -= n;
    }
    return true;
}

} // namespace

ObjectCache::~ObjectCache() {
    if (directory >= 0) close(directory);
}

bool ObjectCache::readEntry(int file) {
    constexpr size_t headerSize = magic.size() + digestLength;
    struct stat st{};
    if (fstat(file, &st) || !S_ISREG(st.st_mode) || !privateFile(st) || st.st_nlink != 1 ||
        st.st_size <= static_cast<off_t>(headerSize) ||
        st.st_size > static_cast<off_t>(maxObject + headerSize)) return false;
    std::string header(headerSize, '\0');
    if (!transfer(file, header.data(), header.size(), false)) return false;
    object.resize(st.st_size - headerSize);
    return transfer(file, object.data(), object.size(), false) &&
           header == std::string(magic) + digest({name, object});
}

bool ObjectCache::lookup(LLVMOrcLLJITRef jit, const std::string &ir, const CacheKey &key) {
    const char *path = std::getenv("LLVOS_JIT_CACHE");
    if (!path || !*path) return false;
    if (*path != '/') throw std::runtime_error("LLVOS_JIT_CACHE requires an absolute directory path");
    if (mkdir(path, 0700) && errno != EEXIST)
        throw std::system_error(errno, std::generic_category(), "cannot create LLVOS_JIT_CACHE");
    directory = open(path, O_DIRECTORY | O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    struct stat st{};
    if (directory < 0 || fstat(directory, &st) || !privateFile(st))
        throw std::runtime_error("LLVOS_JIT_CACHE requires a private directory owned by this user (mode 0700)");
    unsigned major, minor, patch;
    LLVMGetVersion(&major, &minor, &patch);
    using Message = std::unique_ptr<char, decltype(&LLVMDisposeMessage)>;
    Message cpu(LLVMGetHostCPUName(), LLVMDisposeMessage);
    Message features(LLVMGetHostCPUFeatures(), LLVMDisposeMessage);
    name = digest({magic, LLVOS_GENERATOR_ID, key.abi,
                   std::to_string(major), std::to_string(minor), std::to_string(patch),
                   LLVMOrcLLJITGetTripleString(jit), LLVMOrcLLJITGetDataLayoutStr(jit),
                   cpu.get(), features.get(), key.policy,
                   std::to_string(key.size), std::to_string(key.rank), key.domains, key.program, ir}) + ".llvos-obj";
    File file{openat(directory, name.c_str(), O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK)};
    state = file.fd < 0 && errno == ENOENT ? "miss" : "invalid";
    if (file.fd >= 0 && readEntry(file.fd)) {
        state = "hit";
        return true;
    }
    object.clear();
    LLVMOrcObjectTransformLayerSetTransform(LLVMOrcLLJITGetObjTransformLayer(jit), capture, this);
    return false;
}

// ORC owns the buffer. Never pass C++ exceptions through its C callback, or
// publish a partial set if a future compiler emits more than one object.
LLVMErrorRef ObjectCache::capture(void *context, LLVMMemoryBufferRef *input) noexcept {
    auto &cache = *static_cast<ObjectCache *>(context);
    const size_t length = LLVMGetBufferSize(*input);
    try {
        if (!cache.captured && length <= maxObject)
            cache.object.assign(LLVMGetBufferStart(*input), length);
        else cache.object.clear();
    } catch (...) { cache.object.clear(); }
    cache.captured = true;
    return nullptr;
}

void ObjectCache::load(LLVMOrcLLJITRef jit) {
    auto buffer = LLVMCreateMemoryBufferWithMemoryRangeCopy(object.data(), object.size(), "llvos");
    if (auto error = LLVMOrcLLJITAddObjectFile(jit, LLVMOrcLLJITGetMainJITDylib(jit), buffer)) {
        auto message = LLVMGetErrorMessage(error);
        std::string reason(message);
        LLVMDisposeErrorMessage(message);
        throw std::runtime_error("invalid cached object: " + reason);
    }
}

// Install within the opened directory. Concurrent loads always see either
// an old complete entry or a new complete entry, never an in-progress file.
bool ObjectCache::publish() {
    if (object.empty()) return false;
    std::string header = std::string(magic) + digest({name, object});
    // A previous job may have died with the same PID. Never unlink another
    // writer's file, even when multiple ranks share this directory.
    const auto prefix = name + ".tmp." + std::to_string(getpid()) + ".";
    auto nonce = std::chrono::steady_clock::now().time_since_epoch().count();
    std::string temp;
    File file{-1};
    do {
        temp = prefix + std::to_string(nonce++);
        file.fd = openat(directory, temp.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC | O_NOFOLLOW, 0600);
        if (file.fd < 0 && errno != EEXIST) return false;
    } while (file.fd < 0);
    bool ok = transfer(file.fd, header.data(), header.size(), true) &&
              transfer(file.fd, object.data(), object.size(), true);
    if (close(file.fd)) ok = false;
    file.fd = -1;
    if (ok && !renameat(directory, temp.c_str(), directory, name.c_str())) return true;
    unlinkat(directory, temp.c_str(), 0);
    return false;
}

void ObjectCache::commit(int rank) {
    if (enabled() && !publish())
        std::fprintf(stderr, "LLVOS cache rank=%d could not store object. Continuing without saving.\n", rank);
}

} // namespace llvos
