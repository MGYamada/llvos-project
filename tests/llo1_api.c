/* Exercise borrowed native buffers across repeated calls on an existing
 * communicator. Every negative case must leave the caller's data intact. */
#include "llvos/llo1.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int rank;
int allocation_failure_test(void);

static void require(int condition, const char *what) {
    int ok = 0;
    MPI_Allreduce(&condition, &ok, 1, MPI_INT, MPI_MIN, MPI_COMM_WORLD);
    if (!ok) {
        if (!condition) fprintf(stderr, "rank %d: %s\n", rank, what);
        MPI_Abort(MPI_COMM_WORLD, 1);
    }
}

static void read_image(llvos_call *c, const char *path) {
    FILE *fp = fopen(path, "rb");
    require(fp != NULL, "missing Image");
    fseek(fp, 0, SEEK_END);
    long len = ftell(fp);
    rewind(fp);
    void *bytes = malloc(len);
    require(bytes && len > 0 && fread(bytes, 1, len, fp) == (size_t)len, "failed reading Image");
    fclose(fp);
    c->image = bytes;
    c->image_size = len;
}

int main(int argc, char **argv) {
    MPI_Init(&argc, &argv);
    MPI_Comm_rank(MPI_COMM_WORLD, &rank);
    int size = 0;
    MPI_Comm_size(MPI_COMM_WORLD, &size);
    require(argc == 4 && size == 3, "expected three ranks and three images");
    require(allocation_failure_test(), "collective allocation failure diagnostic");
    char error[256];
    uint64_t data[2] = {rank ? 2 : 1, rank ? 3 : 4};
    llvos_part endpoints[] = {{3, 1, data+1}, {0, 1, data}};
    llvos_part middle[] = {{1, 2, data}};
    llvos_array a = {"data", 64, LLVOS_ACCESS_MUT, 4, rank == 2 ? 0 : rank ? 1 : 2,
                     rank == 2 ? NULL : rank ? middle : endpoints};
    llvos_call c = {0};
    read_image(&c, argv[1]);
    c.array_count = 1;
    c.arrays = &a;
    c.placement = "2,0,2";
    require(llvos_run_image(MPI_COMM_WORLD, &c, error, sizeof error) == 0, error);
    require(rank == 2 || (data[0] == (rank ? 3 : 4) && data[1] == (rank ? 2 : 1)), "writeback");
    const uint64_t before[] = {data[0], data[1]};
    endpoints[0].data = data;
    require(llvos_run_image(MPI_COMM_WORLD, &c, error, sizeof error) == 1, "mutable alias");
    endpoints[0].data = data+1;
    if (rank == 2) a.type = 8;
    require(llvos_run_image(MPI_COMM_WORLD, &c, error, sizeof error) == 1, "inconsistent type");
    require(memcmp(before, data, sizeof data) == 0, "invalid input modified a buffer");
    free((void *)c.image);

    read_image(&c, argv[2]);
    data[0] = 8;
    data[1] = 12;
    llvos_part part[] = {{0, 1, data}, {0, 1, data}};
    llvos_array arrays[] = {{"a", 64, LLVOS_ACCESS_MUT, 1, !rank, part},
                            {"b", 64, LLVOS_ACCESS_MUT, 1, !rank, part+1}};
    const char *first[] = {"first=1"};
    c.array_count = 2;
    c.arrays = arrays;
    c.arguments = first;
    c.argument_count = 1;
    require(llvos_run_image(MPI_COMM_WORLD, &c, error, sizeof error) == 1, "inter-argument alias");
    require(data[0] == 8 && data[1] == 12, "rejected launch wrote to buffer");
    part[1].data = data+1;
    require(llvos_run_image(MPI_COMM_WORLD, &c, error, sizeof error) == 2, "kernel failure status");
    require(strstr(error, "failed at wait") && data[0] == (rank ? 8 : 16) && data[1] == 12,
            "earlier wait must commit");
    free((void *)c.image);

    read_image(&c, argv[3]);
    llvos_scalar output[2] = {{0}};
    first[0] = "n=3";
    c.array_count = 0;
    c.result_count = 2;
    c.results = output;
    c.placement = "0,1,0,1";
    require(llvos_run_image(MPI_COMM_WORLD, &c, error, sizeof error) == 0, error);
    require(output[0].type == 64 && output[0].bits == 3 && output[1].type == 64 && output[1].bits == 8,
            "tuple results");
    free((void *)c.image);
    MPI_Finalize();
    return 0;
}
