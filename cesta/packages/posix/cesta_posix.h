#ifndef CESTA_POSIX_H
#define CESTA_POSIX_H

#include <stddef.h>
#include <stdint.h>
#include <sys/types.h>

typedef struct {
    const uint8_t *data;
    size_t len;
} PosixReadBytes;

typedef struct {
    uint8_t *data;
    size_t len;
} PosixWriteBytes;

typedef struct PosixFd {
    int fd;
} PosixFd;

PosixFd *cesta_posix_open_read(const char *path);
PosixFd *cesta_posix_open_temp(void);
ssize_t cesta_posix_write(const PosixFd *fd, PosixReadBytes src);
ssize_t cesta_posix_read(const PosixFd *fd, PosixWriteBytes dst);
int cesta_posix_rewind(const PosixFd *fd);
void cesta_posix_close(PosixFd *fd);

#endif
