#pragma once

#include <string_view>

namespace llvos {

inline constexpr char programName[] = "__llvos_program";
inline constexpr char programSection[] = "__DATA,__llvos";

inline bool bitcodeMagic(std::string_view bytes) {
    return bytes.substr(0, 4) == "BC\xc0\xde" || bytes.substr(0, 4) == "\xde\xc0\x17\x0b";
}

// Negative filters only. A possible match still has to pass the Lean
// token scanner or the LLVM reader, including in disassembled modules.
inline bool mightBeSource(std::string_view bytes) {
    for (auto pos = bytes.find("llo"); pos != bytes.npos; pos = bytes.find("llo", pos + 3)) {
        if (!pos || bytes[pos - 1] == ' ' || bytes[pos - 1] == '\t' || bytes[pos - 1] == '\r' || bytes[pos - 1] == '\n')
            return true;
    }
    return bytes.find("system") != bytes.npos || bytes.find("protocol") != bytes.npos;
}

inline bool mightBeModule(std::string_view bytes) {
    // LLVM encodes section names in the bitstream but keeps symbol names
    // in the string table. Check the anchor too, even if a tool renamed the
    // private program global.
    return bytes.find(programName) != bytes.npos || bytes.find(programSection) != bytes.npos ||
           bytes.find("llvm.used") != bytes.npos;
}

} // namespace llvos
