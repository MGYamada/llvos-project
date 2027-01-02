#include <stddef.h>
#include "LLO1ABI.h"

int LLVOS_IMAGE_MAIN(int argc, char **argv, const char *image, size_t length);

int main(int argc, char **argv) {
    return LLVOS_IMAGE_MAIN(argc, argv, NULL, 0);
}
