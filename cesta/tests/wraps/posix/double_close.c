#include "cesta_posix.h"
void dbl(void) { PosixFd *fd = cesta_posix_open_temp(); if (!fd) return; cesta_posix_close(fd); cesta_posix_close(fd); }
