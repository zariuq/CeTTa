#include "cesta_posix.h"

static int verify_roundtrip(void) {
    PosixFd *fd = cesta_posix_open_temp();
    if (!fd) return 1;
    uint8_t msg[8] = {'c', 'e', 's', 't', 'a', '!', '\n', 0};
    PosixReadBytes src = {msg, 7};
    ssize_t wrote = cesta_posix_write(fd, src);
    if (wrote != 7 || cesta_posix_rewind(fd) != 0) {
        cesta_posix_close(fd);
        return 2;
    }
    uint8_t buf[8] = {0};
    PosixWriteBytes dst = {buf, 7};
    ssize_t got = cesta_posix_read(fd, dst);
    cesta_posix_close(fd);
    if (got != 7) return 3;
    for (size_t i = 0; i < 7; ++i) {
        if (buf[i] != msg[i]) return 4;
    }
    return 0;
}

int main(void) {
    return verify_roundtrip();
}
