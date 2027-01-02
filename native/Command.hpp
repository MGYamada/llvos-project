#pragma once

#include <filesystem>
#include <string>
#include <vector>

namespace llvos::cli {
namespace fs = std::filesystem;
using Args = std::vector<std::string>;

std::string llvmTool(const std::string &command);
fs::path driver();
void configureReader();
fs::path stockPath(const std::string &tool);
[[noreturn]] void execute(const fs::path &path, Args args);
[[noreturn]] void stock(Args args, const std::string &tool);
} // namespace llvos::cli
