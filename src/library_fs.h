#ifndef CETTA_LIBRARY_FS_H
#define CETTA_LIBRARY_FS_H

#include "call_outcome.h"

#include <stdbool.h>
#include <stddef.h>
#include <sys/types.h>

struct CettaLibraryContext;

/* Stateful filesystem observations are completed values. Resource operations
 * must be serialized with explicit close and context teardown. */
bool cetta_fs_call(struct CettaLibraryContext *ctx, Arena *arena,
                   Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out);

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
