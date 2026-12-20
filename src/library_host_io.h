#ifndef CETTA_LIBRARY_HOST_IO_H
#define CETTA_LIBRARY_HOST_IO_H
#include "call_outcome.h"
#include "native_handle.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
struct CettaLibraryContext;
bool cetta_host_io_call(struct CettaLibraryContext *ctx, Arena *arena,
    Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out);
bool cetta_host_buffer_acquire_fixed_bytes(struct CettaLibraryContext *ctx,
    Atom *handle, CettaNativeHandleUse *use, const uint8_t **ptr_out,
    size_t *len_out, int *errno_out);
bool cetta_host_buffer_acquire_fixed_slice(struct CettaLibraryContext *ctx,
    Atom *handle, size_t offset, size_t len,
    CettaNativeHandleUse *use, uint8_t **ptr_out, int *errno_out);
void cetta_host_buffer_release_slice(CettaNativeHandleUse *use);
#endif
