#pragma once

#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

/* PMPI observations contain application data. Create them with the same
 * owner-only permissions as the native rank traces, even in a guest
 * where the MPI launcher does not inherit the host's umask. */
static FILE *open_profile(const char *directory, int rank) {
    if (!directory) return NULL;
    char path[4096];
    int count = snprintf(path, sizeof path, "%s/rank-%d.pmpi", directory, rank);
    if (count < 0 || (size_t)count >= sizeof path) return NULL;
    int fd = open(path, O_CREAT | O_EXCL | O_WRONLY, 0600);
    if (fd < 0) return NULL;
    FILE *stream = fdopen(fd, "w");
    if (!stream) close(fd);
    return stream;
}
