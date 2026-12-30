#include "cesta_posix.h"
int uac(void) { PosixFd *fd = cesta_posix_open_temp(); if (!fd) return 0; cesta_posix_close(fd); return cesta_posix_rewind(fd); }
