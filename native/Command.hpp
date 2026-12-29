#pragma once

#include "Policy.hpp"
#include <filesystem>
#include <string>
#include <vector>

namespace llvos::cli {
namespace fs = std::filesystem;
using Args = std::vector<std::string>;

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

std::string llvmTool(const std::string &command);
using TakesValue = bool (*)(const std::string &, const std::string &);
Options options(const Args &args, const std::string &tool, TakesValue takesValue = nullptr);
void requireSupported(const Options &opts, const std::string &tool);
fs::path driver();
void configureReader();
std::string linkWorkers(const Args &args, std::string &output);
fs::path stockPath(const std::string &tool);
[[noreturn]] void execute(const fs::path &path, Args args);
[[noreturn]] void stock(Args args, const std::string &tool);
[[noreturn]] void launch(const Options &opts, const std::string &file);

} // namespace llvos::cli
