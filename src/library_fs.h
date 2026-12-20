#ifndef CETTA_LIBRARY_FS_H
#define CETTA_LIBRARY_FS_H

#include "call_outcome.h"
#include <stddef.h>
#include <stdint.h>
struct CettaLibraryContext;

typedef enum {
    CETTA_FS_CODEC_OK = 0,
    CETTA_FS_CODEC_INVALID_UTF8,
    CETTA_FS_CODEC_SURROGATE_ERROR,
    CETTA_FS_CODEC_OVERFLOW,
    CETTA_FS_CODEC_NOMEM
} CettaFsCodecStatus;

typedef struct {
    size_t byte_offset;
    size_t cp_start;
    size_t cp_end;
    uint32_t codepoint;
} CettaFsCodecError;

/* Pure POSIX UTF-8 surrogateescape codec (CPython 3.12 os.fsencode / os.fsdecode
 * on UTF-8 POSIX locales). Embedded NUL is accepted as ordinary data; syscall
 * NUL refusal remains at each OS operation boundary. */
CettaFsCodecStatus cetta_fs_os_encode(const char *in, size_t in_len,
                                      char **out_buf, size_t *out_len,
                                      CettaFsCodecError *err_out);
CettaFsCodecStatus cetta_fs_os_decode(const char *in, size_t in_len,
                                      char **out_buf, size_t *out_len);

/* Stateful filesystem observations are completed values. Resource operations
 * must be serialized with explicit close and context teardown. */
bool cetta_fs_call(struct CettaLibraryContext *ctx, Arena *arena,
                   Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out);

#endif
