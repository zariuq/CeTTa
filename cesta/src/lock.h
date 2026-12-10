#ifndef CESTA_LOCK_H
#define CESTA_LOCK_H

#include "cesta.h"

enum {
    CE_PIN_SOURCE = 1u,
    CE_PIN_INTERFACE = 2u,
    CE_PIN_ABI = 4u,
    CE_PIN_RECEIPT = 8u
};

/* Declarative package specification read from cesta.project. */
typedef struct {
    const char *name;
    char *const *includes; size_t nincludes;
    char *const *headers; size_t nheaders;
    char *const *sources; size_t nsources;
    char *const *interfaces; size_t ninterfaces;
    char *const *abi_constants; size_t nabi_constants;
    char *const *flags; size_t nflags;
    char *const *link; size_t nlink;
    const char *receipt;
    unsigned pin_mask; /* 0 = default (source | interface | abi | receipt-if-present) */
} CePackageSpec;

/* Pinned digest record stored in (cesta lock/1 ...). */
typedef struct {
    const char *name;
    char abi[64];
    bool has_source, has_interface, has_abi, has_receipt;
    char source_sha256[65];
    char interface_sha256[65];
    char abi_sha256[65];
    char receipt_sha256[65];
} CePackageLock;

bool ce_lock_compute_package(CeArena *arena, const char *compiler,
                             const CePackageSpec *spec, CePackageLock *out,
                             CeError *error);

bool ce_lock_write(CeArena *arena, const char *lock_path,
                   const CePackageLock *locks, size_t nlocks,
                   CeError *error);

/* Verifies every spec in specs[0..nspecs) against lock_path. When json_diags
   is non-NULL, structured drift/missing diagnostics are written there instead
   of stderr. If out_locks is non-NULL (length >= nspecs), populated with live
   computed lock records. */
bool ce_lock_verify(CeArena *arena, const char *lock_path, const char *compiler,
                    const CePackageSpec *specs, size_t nspecs,
                    FILE *json_diags, bool *diag_written,
                    CePackageLock *out_locks, CeError *error);

void ce_lock_write_package_json(FILE *out, const CePackageLock *lock);

#endif
