#pragma once

#include "Program.hpp"

namespace llvos {

std::string readInput(const std::string &path);
bool isSource(const std::string &bytes);
Program compileSource(const std::string &text);
void checkProgram(Program &program);

} // namespace llvos
