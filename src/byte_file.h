#ifndef CETTA_BYTE_FILE_H
#define CETTA_BYTE_FILE_H

#include "byte_source.h"
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>

/* A file owns its input window. A NULL path borrows standard input.
 * The reader borrows the window until the file closes. */
typedef struct {
    CettaByteWindow window;
    int fd;
    bool owned;
} CettaByteFile;

static inline ptrdiff_t cetta_byte_file_read(void *context, uint8_t *target, size_t room) {
    const CettaByteFile *file = context;
    ssize_t n;
    do n = read(file->fd, target, room); while (n < 0 && errno == EINTR);
    return n;
}

static inline bool cetta_byte_file_open(CettaByteFile *file, const char *path) {
    *file = (CettaByteFile){
        .fd = path ? open(path, O_RDONLY | O_CLOEXEC) : STDIN_FILENO,
        .owned = path != NULL,
        .window = {.read=cetta_byte_file_read, .context=file}
    };
    return file->fd >= 0;
}

static inline void cetta_byte_file_close(CettaByteFile *file) {
    if (file->owned && file->fd >= 0) close(file->fd);
    file->fd = -1;
    cetta_byte_window_free(&file->window);
}

#endif
