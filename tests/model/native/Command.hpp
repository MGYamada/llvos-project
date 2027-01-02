#pragma once
#include "../../../native/Command.hpp"
#include "Policy.hpp"

namespace llvos::cli {
struct Options {
    size_t input = 0;
    std::string output;
    bool broadcast = false;
    bool perRank = false;
    Policy policy = Policy::Default;
    size_t policyStart = 0, policyEnd = 0;
    bool passthrough = false;
    bool ambiguous = false;
    Args unsupported;
    Args parameters;

    std::string inputFile(const Args &args) const;
};

using TakesValue = bool (*)(const std::string &, const std::string &);
Options options(const Args &args, const std::string &tool, TakesValue takesValue = nullptr);
void requireSupported(const Options &opts, const std::string &tool);
std::string linkWorkers(const Args &args, std::string &output);
[[noreturn]] void launch(const Options &opts, const std::string &file);

} // namespace llvos::cli
