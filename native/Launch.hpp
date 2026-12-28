#pragma once

#include "Program.hpp"
#include <functional>

namespace llvos {

struct Launch {
    std::function<Program()> load;
    // Embedded ABI 8 programs are checked during specialization. File
    // programs must also pass admission before host discovery.
    void (*check)(Program &) = nullptr;
    bool broadcast = false;
    const char *file = nullptr;
};

int launch(int argc, char **argv, const Launch &input);

} // namespace llvos
