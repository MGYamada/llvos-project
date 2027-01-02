/* Observe the MPI payload via the standard profiling interface. The
 * three i16 values and their successors must each travel as six bytes. */
#include "llvos/llo1.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const uint16_t input[] = {65535, 255, 32768};
static const uint16_t output[] = {0, 256, 32769};
static unsigned saw_input, saw_output, full_blocks;

int MPI_Bcast(void *buffer, int count, MPI_Datatype type, int root, MPI_Comm comm) {
    int rc = PMPI_Bcast(buffer, count, type, root, comm);
    if (rc == MPI_SUCCESS && type == MPI_BYTE && count == 65536) ++full_blocks;
    if (rc == MPI_SUCCESS && type == MPI_BYTE && count == 6) {
        if (!memcmp(buffer, input, 6)) ++saw_input;
        if (!memcmp(buffer, output, 6)) ++saw_output;
    }
    return rc;
}

int main(int argc, char **argv) {
    MPI_Init(&argc, &argv);
    int rank;
    MPI_Comm_rank(MPI_COMM_WORLD, &rank);
    FILE *file = argc == 2 ? fopen(argv[1], "rb") : NULL;
    if (!file) MPI_Abort(MPI_COMM_WORLD, 1);
    fseek(file, 0, SEEK_END);
    long size = ftell(file);
    rewind(file);
    char *image = malloc(size);
    if (!image || fread(image, 1, size, file) != (size_t)size) MPI_Abort(MPI_COMM_WORLD, 1);
    fclose(file);

    /* Deliberately unaligned. The two canaries must survive writeback. */
    unsigned char bytes[8] = {17, 0, 0, 0, 0, 0, 0, 23};
    memcpy(bytes+1, input, 6);
    llvos_part part = {0, 3, bytes+1};
    llvos_array a = {"x", 16, LLVOS_ACCESS_MUT, 3, rank == 0, &part};
    llvos_call call = {0};
    call.image = image;
    call.image_size = size;
    call.array_count = 1;
    call.arrays = &a;
    call.placement = "1";
    char msg[256];
    int rc = llvos_run_image(MPI_COMM_WORLD, &call, msg, sizeof msg);
    int ok = !rc && saw_input && saw_output && bytes[0] == 17 && bytes[7] == 23 &&
             memcmp(bytes+1, rank ? input : output, 6) == 0;
    if (!ok) fprintf(stderr, "rank %d: expected 6-byte transfers, saw %u inputs and %u outputs, %s\n",
                     rank, saw_input, saw_output, msg);
    /* Reverse caller order and place each final element beyond the first
     * transfer block. The two parts must be written back in caller order. */
    const size_t length = rank ? 32769 : 32770;
    const size_t start = rank ? 0 : 32769;
    uint16_t *large = malloc((length + 2) * sizeof *large);
    if (!large) MPI_Abort(MPI_COMM_WORLD, 1);
    large[0] = 17;
    large[length+1] = 23;
    for (size_t i = 0; i < length; ++i) large[i+1] = (uint16_t)(i + start);
    part = (llvos_part){start, length, large+1};
    a.length = 65539;
    a.part_count = 1;
    rc = llvos_run_image(MPI_COMM_WORLD, &call, msg, sizeof msg);
    int streamed = !rc && full_blocks >= 4 && large[0] == 17 && large[length+1] == 23;
    for (size_t i = 0; i < length; ++i) streamed &= large[i+1] == (uint16_t)(i + start + 1);
    if (!streamed)
        fprintf(stderr, "rank %d: large interval writeback failed (%u blocks), %s\n", rank, full_blocks, msg);
    ok &= streamed;
    free(large);
    free(image);
    MPI_Finalize();
    return ok ? 0 : 1;
}
