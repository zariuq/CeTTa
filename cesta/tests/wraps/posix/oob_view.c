#include "cesta_posix.h"
ssize_t oob(void) { PosixFd *fd = cesta_posix_open_temp(); if (!fd) return 0; uint8_t b[4] = {0}; PosixWriteBytes v = {b, 8}; ssize_t n = cesta_posix_read(fd, v); cesta_posix_close(fd); return n; }
