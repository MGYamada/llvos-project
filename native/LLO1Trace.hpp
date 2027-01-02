#pragma once
#include "LLO1Runtime.hpp"
#include <llvm/Support/JSON.h>

namespace llvos::cpu {

// Replay checks the launch description before the first entry instruction.
// Execution events are logical actions, independent of MPI delivery timing.
class Trace {
    llvm::json::Object expected, record;
    llvm::json::Array events;
    std::string path;
    bool replay = false, failed = false;
    friend struct Runtime;
public:
    void open(Runtime &rt, const std::string &file, bool checking);
    void begin(const Runtime &rt, const std::string &logicalIR);
    void finish(const Runtime &rt);
};

} // namespace llvos::cpu
