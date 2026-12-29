#include "llvos/check.h"
#include <errno.h>
#include <fcntl.h>
#include <spawn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <crt_externs.h>
#define environment (*_NSGetEnviron())
#else
extern char **environ;
#define environment environ
#endif

struct llvos_check_result {
    int exit_code;
    size_t length;
    char json[];
};

unsigned llvos_check_api_version(void) { return LLVOS_CHECK_API_VERSION; }
int llvos_check_exit_code(const llvos_check_result *result) { return result->exit_code; }
const char *llvos_check_json(const llvos_check_result *result) { return result->json; }
size_t llvos_check_json_size(const llvos_check_result *result) { return result->length; }
void llvos_check_dispose(llvos_check_result *result) { free(result); }

static llvos_check_result *report(FILE *out, int status) {
    if (!WIFEXITED(status) || WEXITSTATUS(status) > 1) {
        errno = EIO;
        return NULL;
    }
    if (fseek(out, 0, SEEK_END)) return NULL;
    long length = ftell(out);
    if (length < 0 || fseek(out, 0, SEEK_SET)) return NULL;
    if (!length || (size_t)length > SIZE_MAX - sizeof(llvos_check_result) - 1) {
        errno = EIO;
        return NULL;
    }
    llvos_check_result *result = malloc(sizeof(*result) + (size_t)length + 1);
    if (!result) return NULL;
    result->exit_code = WEXITSTATUS(status);
    result->length = (size_t)length;
    if (fread(result->json, 1, result->length, out) != result->length || result->json[0] != '{') {
        free(result);
        errno = EIO;
        return NULL;
    }
    result->json[length] = '\0';
    return result;
}

// Unlinked temporary files let both streams exceed the pipe capacity, and
// keep the parent independent of SIGPIPE handling and MPI thread support.
static llvos_check_result *check(const char *executable, const char *path, const void *data, size_t length,
                                 size_t argc, const char *const args[]) {
    if (!executable || !*executable || (!data && length) || (argc && !args) ||
        argc > SIZE_MAX / sizeof(char *) - 5) {
        errno = EINVAL;
        return NULL;
    }
    for (size_t i = 0; i < argc; ++i) {
        if (!args[i] || strncmp(args[i], "--llvos-arg=", sizeof("--llvos-arg=") - 1)) {
            errno = EINVAL;
            return NULL;
        }
    }
    llvos_check_result *result = NULL;
    char **argv = calloc(argc + 5, sizeof(*argv));
    if (!argv) return NULL;
    argv[0] = (char *)executable;
    argv[1] = "--check";
    argv[2] = path ? (char *)path : "-";
    argv[3] = "--json";
    for (size_t i = 0; i < argc; ++i) argv[i + 4] = (char *)args[i];
    FILE *in = NULL, *out = NULL;
    int input = -1, output = -1;
    posix_spawn_file_actions_t actions;
    int rc = posix_spawn_file_actions_init(&actions);
    if (rc) {
        free(argv);
        errno = rc;
        return NULL;
    }
    if (!(in = tmpfile()) || !(out = tmpfile())) goto cleanup;
    if (length && (fwrite(data, 1, length, in) != length || fseek(in, 0, SEEK_SET))) goto cleanup;
    // Use descriptors above stderr even when a client closed stdin/stdout.
    if (fcntl(fileno(in), F_SETFD, FD_CLOEXEC) || fcntl(fileno(out), F_SETFD, FD_CLOEXEC)) goto cleanup;
    input = fcntl(fileno(in), F_DUPFD_CLOEXEC, 3);
    output = fcntl(fileno(out), F_DUPFD_CLOEXEC, 3);
    if (input < 0 || output < 0) goto cleanup;
    pid_t pid;
    if ((rc = posix_spawn_file_actions_adddup2(&actions, input, STDIN_FILENO)) ||
        (rc = posix_spawn_file_actions_adddup2(&actions, output, STDOUT_FILENO)) ||
        (rc = posix_spawn(&pid, executable, &actions, NULL, argv, environment))) {
        errno = rc;
        goto cleanup;
    }
    int status;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) goto cleanup;
    }
    result = report(out, status);
cleanup: {
        int error = errno;
        if (input >= 0) close(input);
        if (output >= 0) close(output);
        if (in) fclose(in);
        if (out) fclose(out);
        posix_spawn_file_actions_destroy(&actions);
        free(argv);
        errno = error;
        return result;
    }
}

llvos_check_result *llvos_check_file(const char *executable, const char *path,
                                     size_t argc, const char *const args[]) {
    if (!path || !*path) {
        errno = EINVAL;
        return NULL;
    }
    if (*path != '-') return check(executable, path, NULL, 0, argc, args);
    size_t n = strlen(path);
    char *relative = malloc(n + 3);
    if (!relative) return NULL;
    memcpy(relative, "./", 2);
    memcpy(relative + 2, path, n + 1);
    llvos_check_result *result = check(executable, relative, NULL, 0, argc, args);
    int error = errno;
    free(relative);
    errno = error;
    return result;
}

llvos_check_result *llvos_check_buffer(const char *executable, const void *data, size_t length,
                                       size_t argc, const char *const args[]) {
    return check(executable, NULL, data, length, argc, args);
}
