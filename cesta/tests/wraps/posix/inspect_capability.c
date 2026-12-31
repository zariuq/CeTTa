#include "cesta_posix.h"
int peek_raw(void) { PosixFd *fd = cesta_posix_open_temp(); if (!fd) return 0; int raw = fd->fd; cesta_posix_close(fd); return raw; }
