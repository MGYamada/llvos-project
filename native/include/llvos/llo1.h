#ifndef LLVOS_LLO1_H
#define LLVOS_LLO1_H

#include <mpi.h>
#include <stddef.h>
#include <stdint.h>
#include "LLO1ABI.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Global coordinates are in elements. A buffer is contiguous, in native
 * byte order, and valid only in the submitting process. No pointer crosses
 * an MPI boundary. A caller with no data supplies zero parts. */
typedef struct {
    uint64_t start, count;
    void *data;
} llvos_part;

typedef struct {
    const char *name;
    unsigned type;             /* Integer bit width, LLVOS_FLOAT or LLVOS_DOUBLE */
    unsigned access;           /* LLVOS_ACCESS_READ or LLVOS_ACCESS_MUT */
    uint64_t length;
    size_t part_count;
    const llvos_part *parts;
} llvos_array;

typedef struct {
    unsigned type;
    uint64_t bits;
} llvos_scalar;

typedef struct {
    const void *image;
    size_t image_size;
    size_t argument_count;
    const char *const *arguments; /* Scalar NAME=VALUE pairs */
    size_t array_count;
    const llvos_array *arrays;
    const char *placement;       /* Comma-separated ranks or NULL for cyclic */
    uint64_t kernel_limit;       /* Zero selects the default */
    size_t result_count;
    llvos_scalar *results;
} llvos_call;

/* The generated header maps llvos_run_image to a symbol qualified by
 * the language generation and Runtime version. A mismatched client fails
 * to link before the runtime can interpret a descriptor.
 *
 * Collective on an initialized MPI intracommunicator. All processes call
 * from the main thread. The call borrows all buffers until it returns.
 * Status 0 returns typed scalar results. Status 1 rejects the launch and
 * leaves all buffers untouched. Status 2 retains committed array updates
 * through the last successful wait. error may be NULL with capacity 0. */
int llvos_run_image(MPI_Comm comm, const llvos_call *call, char *error, size_t capacity);

#ifdef __cplusplus
}
#endif
#endif
