#include <stddef.h>

int llvos_image_main(int argc, char **argv, const char *image, size_t length);

int main(int argc, char **argv) {
    return llvos_image_main(argc, argv, NULL, 0);
}
