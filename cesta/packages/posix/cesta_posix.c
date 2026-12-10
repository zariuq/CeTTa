#define _POSIX_C_SOURCE 200809L
#include "cesta_posix.h"

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

static PosixFd *wrap_fd(int raw_fd) {
    if (raw_fd < 0) return NULL;
    PosixFd *handle = (PosixFd *)malloc(sizeof(*handle));
    if (!handle) {
        close(raw_fd);
        return NULL;
    }
    handle->fd = raw_fd;
    return handle;
}

PosixFd *cesta_posix_open_read(const char *path) {
    if (!path) return NULL;
    return wrap_fd(open(path, O_RDONLY | O_CLOEXEC));
}

PosixFd *cesta_posix_open_temp(void) {
    const char *dir = getenv("TMPDIR");
    if (!dir || !dir[0]) dir = "/tmp";
    char tmpl[512];
    int n = snprintf(tmpl, sizeof(tmpl), "%s/cesta-posix-XXXXXX", dir);
    if (n < 0 || (size_t)n >= sizeof(tmpl)) return NULL;
    int raw_fd = mkstemp(tmpl);
    if (raw_fd < 0) return NULL;
    unlink(tmpl);
    return wrap_fd(raw_fd);
}

ssize_t cesta_posix_write(const PosixFd *fd, PosixReadBytes src) {
    if (!fd || fd->fd < 0) return -1;
    ssize_t n;
    do {
        n = write(fd->fd, src.data, src.len);
    } while (n < 0 && errno == EINTR);
    return n;
}

ssize_t cesta_posix_read(const PosixFd *fd, PosixWriteBytes dst) {
    if (!fd || fd->fd < 0) return -1;
    ssize_t n;
    do {
        n = read(fd->fd, dst.data, dst.len);
    } while (n < 0 && errno == EINTR);
    return n;
}

int cesta_posix_rewind(const PosixFd *fd) {
    if (!fd || fd->fd < 0) return -1;
    return lseek(fd->fd, 0, SEEK_SET) == (off_t)-1 ? -1 : 0;
}

void cesta_posix_close(PosixFd *fd) {
    if (!fd) return;
    if (fd->fd >= 0) close(fd->fd);
    fd->fd = -1;
    free(fd);
}
