#pragma once

#include "Program.hpp"

namespace llvos {

std::string readInput(const std::string &path);
bool isSource(const std::string &bytes);
struct LinkParts {
    std::string entry, ir, calls;
};
LinkParts splitEntry(const std::string &text);
Program compileSource(const std::string &text, std::string *calls = nullptr);
void checkProgram(Program &program);

} // namespace llvos
