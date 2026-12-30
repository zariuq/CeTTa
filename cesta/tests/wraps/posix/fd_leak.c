#include "cesta_posix.h"
int leak(void) { PosixFd *fd = cesta_posix_open_temp(); if (!fd) return 1; return 0; }
