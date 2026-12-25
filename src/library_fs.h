#ifndef CETTA_LIBRARY_FS_H
#define CETTA_LIBRARY_FS_H

#include "call_outcome.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/types.h>

/* The library's bit in a session's import mask. */
#define CETTA_LIBRARY_FS (1u << 1)

struct CettaLibraryContext;
struct Space;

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
/* Whether fs:open-read has answered a reader. If not, the answer says why. */
bool cetta_fs_is_reader(Atom *answer);
/* Unconditionally close an owned file-reader handle during scope teardown,
 * ignoring host interruption and treating an already-closed handle as a no-op. */
void cetta_fs_close_owned_silent(struct CettaLibraryContext *ctx, Atom *owner);
/* Scoped file-reader bracket implemented in eval.c: opens PATH, invokes FN
 * with the owned handle in the caller's space and dialect, and closes the
 * handle unconditionally on return, empty, error, raise, or interruption. */
bool cetta_eval_fs_with_open_read(struct CettaLibraryContext *ctx,
                                  struct Space *space, Arena *arena,
                                  Atom *head, Atom **args, uint32_t nargs,
                                  CettaCallOutcome *out);

/* Whole files, the operations behind fs:read-text, fs:write, fs:append-text
 * and fs:exists.  A file's bytes, any bytes, NUL-terminated in memory of
 * malloc's, *len their count; NULL when the file cannot be read, with ERROR
 * "cannot open file: WHY" or "cannot read file: WHY" (WHY the C library's
 * text for errno).  Writing TEXT replaces the file, or extends it with
 * APPEND; the device path of a standard stream writes through the stream.
 * False with ERROR "cannot open|write|close file: WHY".  ERROR may be NULL. */
char *cetta_fs_read_file(const char *path, size_t *len, char *error, size_t error_size);
bool cetta_fs_write_file(const char *path, const char *text, size_t len, bool append,
                         char *error, size_t error_size);
bool cetta_fs_exists(const char *path);
/* PATH as a directory, with every directory above it that is missing (each
 * made with MODE); true when it exists already. */
bool cetta_fs_make_directories(const char *path, mode_t mode);

#endif
