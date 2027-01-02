#ifndef LLVOS_CHECK_H
#define LLVOS_CHECK_H

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

#define LLVOS_CHECK_API_VERSION 1u

typedef struct llvos_check_result llvos_check_result;

unsigned llvos_check_api_version(void);

/*
 * Invoke an explicit LLVOS executable, without a shell or PATH search.
 * args contains argc full --llvos-arg=NAME=VALUE options. Use 0, NULL for
 * structural checking. All input buffers are borrowed only during the call.
 *
 * An accepted, rejected or erroneous check returns an owned handle. NULL
 * indicates an API or process error (see errno), never a program rejection.
 * SIGCHLD may be ignored. The client preserves the caller's signal policy.
 * If the OS discards the exit status, a complete CLI v1 report is required
 * to recover it. A missing or truncated report fails with EIO.
 * No MPI runtime or program code is started by these calls.
 */
llvos_check_result *llvos_check_file(const char *executable, const char *path,
                                     size_t argc, const char *const args[]);
llvos_check_result *llvos_check_buffer(const char *executable, const void *data, size_t length,
                                       size_t argc, const char *const args[]);

/* The status is the CLI exit code (0 or 1). The immutable, NUL-terminated
 * UTF-8 JSON belongs to result. Its size excludes the terminator. */
int llvos_check_exit_code(const llvos_check_result *result);
const char *llvos_check_json(const llvos_check_result *result);
size_t llvos_check_json_size(const llvos_check_result *result);

/* Release the handle and its JSON together. A NULL handle is permitted. */
void llvos_check_dispose(llvos_check_result *result);

#ifdef __cplusplus
}
#endif
#endif
