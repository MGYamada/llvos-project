#include "ToolInput.hpp"
#include "Detection.hpp"
#include <lean/lean.h>
#include <array>
#include <cerrno>
#include <cstring>
#include <fcntl.h>
#include <stdexcept>
#include <system_error>
#include <unistd.h>

extern "C" {
lean_object *runtime_initialize_llvos_LLVOS_Toolchain(uint8_t);
uint8_t llvos_is_source(lean_object *);
lean_object *llvos_link_parts(lean_object *);
lean_object *llvos_compile_document(lean_object *, lean_object *, uint8_t);
lean_object *llvos_check_image(lean_object *);
}

namespace llvos {
namespace {

void initialize() {
    static const bool done = [] {
        auto result = runtime_initialize_llvos_LLVOS_Toolchain(1);
        lean_io_mark_end_initialization();
        bool ok = lean_io_result_is_ok(result);
        lean_dec_ref(result);
        if (!ok) throw std::runtime_error("could not initialize the LLVOS reader");
        return true;
    }();
    (void)done;
}

// The checks below return Except String. Keep the Lean object alive
// until the payload has been copied into its C++ owner.
void checkResult(lean_object *result, bool stored) {
    if (lean_obj_tag(result) == 0) {
        std::string error(lean_string_cstr(lean_ctor_get(result, 0)));
        lean_dec_ref(result);
        if (stored) error = "invalid LLVOS image: " + error + ". Reassemble the source with llvos-as";
        throw std::runtime_error(error);
    }
}

} // namespace

std::string readInput(const std::string &path) {
    const int fd = path == "-" ? STDIN_FILENO : open(path.c_str(), O_RDONLY | O_CLOEXEC);
    if (fd < 0) throw std::system_error(errno, std::generic_category(), "cannot open input");
    std::string data;
    try {
        std::array<char, 32768> buffer;
        for (;;) {
            auto n = read(fd, buffer.data(), buffer.size());
            if (n < 0 && errno == EINTR) continue;
            if (n < 0) throw std::system_error(errno, std::generic_category(), "cannot read input");
            if (!n) break;
            data.append(buffer.data(), n);
        }
    } catch (...) {
        if (path != "-") close(fd);
        throw;
    }
    if (path != "-") close(fd);
    return data;
}

bool isSource(const std::string &bytes) {
    if (bitcodeMagic(bytes) || !mightBeSource(bytes)) return false;
    initialize();
    auto value = lean_alloc_sarray(1, bytes.size(), bytes.size());
    std::memcpy(lean_sarray_cptr(value), bytes.data(), bytes.size());
    return llvos_is_source(value);
}

LinkParts splitEntry(const std::string &text) {
    initialize();
    if (text.find('\0') != text.npos) throw std::runtime_error("embedded zero byte in source");
    auto r = llvos_link_parts(lean_mk_string_from_bytes(text.data(), text.size()));
    checkResult(r, false);
    auto outer = lean_ctor_get(r, 0), inner = lean_ctor_get(outer, 1);
    LinkParts parts{lean_string_cstr(lean_ctor_get(outer, 0)),
                    lean_string_cstr(lean_ctor_get(inner, 0)),
                    lean_string_cstr(lean_ctor_get(inner, 1))};
    lean_dec_ref(r);
    return parts;
}

Program compileSource(const std::string &text, std::string *calls) {
    initialize();
    // The mixed-module importer uses IO.Process.output, including its
    // asynchronous stderr reader. Keep that pool out of the MPI runtime.
    lean_init_task_manager_using(1);
    auto io = llvos_compile_document(lean_mk_string_from_bytes(text.data(), text.size()),
                                     lean_mk_string(LLVOS_LLVM_BIN), calls != nullptr);
    lean_finalize_task_manager();
    if (lean_io_result_is_error(io)) {
        lean_dec_ref(io);
        throw std::runtime_error("LLVOS source reader failed");
    }
    auto result = lean_io_result_take_value(io);
    checkResult(result, false);
    auto pair = lean_ctor_get(result, 0);
    Program program{lean_string_cstr(lean_ctor_get(pair, 0))};
    if (calls) *calls = lean_string_cstr(lean_ctor_get(pair, 1));
    lean_dec_ref(result);
    return program;
}

void checkProgram(Program &program) {
    initialize();
    auto image = lean_mk_string_from_bytes(program.image.data(), program.image.size());
    if (program.image != lean_string_cstr(image)) {
        lean_dec_ref(image);
        throw std::runtime_error("invalid program encoding");
    }
    auto result = llvos_check_image(image);
    checkResult(result, true);
    program.shared = lean_unbox(lean_ctor_get(result, 0)) != 0;
    lean_dec_ref(result);
}

} // namespace llvos
