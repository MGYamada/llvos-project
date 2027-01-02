/* Count the actual MPI payloads from the internal arrays in llo1_transfer.py.
 * Their chunks are larger than the 4096-byte agreement buffer. No caller
 * arrays are imported or exported and the entry returns only one scalar. */
#include "LLO1ABI.h"
#include <mpi.h>
#include <stdio.h>
#include <stdlib.h>

int LLVOS_IMAGE_MAIN(int argc, char **argv, const char *image, size_t length);

static size_t payload;

int MPI_Bcast(void *buffer, int count, MPI_Datatype type, int root, MPI_Comm comm) {
    int rc = PMPI_Bcast(buffer, count, type, root, comm);
    if (rc == MPI_SUCCESS && type == MPI_BYTE && count > 4096) payload += count;
    return rc;
}

int main(int argc, char **argv) {
    if (argc < 3) return 1;
    const size_t expected = strtoul(argv[1], NULL, 10);
    argv[1] = argv[0];
    int rc = LLVOS_IMAGE_MAIN(argc - 1, argv + 1, NULL, 0);
    if (rc) return rc;
    if (payload == expected) return 0;
    fprintf(stderr, "expected %zu input bytes per rank, observed %zu\n", expected, payload);
    return 1;
}
