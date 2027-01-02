#pragma once

#include "Program.hpp"
#include <functional>
#include <vector>

namespace llvos {

struct Launch {
    std::function<Program()> load;
    // Embedded programs are checked during specialization. File
    // programs must also pass admission before host discovery.
    void (*check)(Program &) = nullptr;
    bool broadcast = false;
    const char *file = nullptr;
    // Always rank-local, even if only rank zero opens the file.
    std::vector<std::string> arguments;
};

int launch(int argc, char **argv, const Launch &input);
int probeRuntime();

} // namespace llvos
