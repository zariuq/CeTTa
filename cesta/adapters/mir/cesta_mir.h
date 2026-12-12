#ifndef CESTA_MIR_H
#define CESTA_MIR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct {
    const char *name;
    void *addr;
} CeMirSymbol;

typedef struct {
    const char *name;
    const char *value; /* NULL => #define NAME 1 */
} CeMirDefine;

typedef struct {
    const char *name;
    const char *value;
} CeMirParam;

/* Optional custom heap allocator forwarded to MIR_init2.
   When NULL, Cesta uses a built-in byte-tracking malloc/calloc/realloc/free allocator. */
typedef struct {
    void *(*malloc_fn)(size_t size, void *user_data);
    void *(*calloc_fn)(size_t num, size_t size, void *user_data);
    void *(*realloc_fn)(void *ptr, size_t old_size, size_t new_size, void *user_data);
    void (*free_fn)(void *ptr, void *user_data);
    void *user_data;
} CeMirHeapAlloc;

/* Optional custom executable-code allocator forwarded to MIR_init2.
   When NULL, Cesta uses a built-in byte-tracking mmap/munmap/mprotect allocator. */
typedef struct {
    void *(*mem_map)(size_t len, void *user_data);
    int (*mem_unmap)(void *addr, size_t len, void *user_data);
    int (*mem_protect)(void *addr, size_t len, bool writable, void *user_data);
    void *user_data;
} CeMirCodeAlloc;

typedef struct {
    const char *mode; /* "pure", "borrow-write" (default), or "host" */
    const char *cc;   /* optional host compiler for preprocessing in jit-check (spawn path only) */
    const char *const *allow_foreign;
    size_t nallow_foreign;
    const CeMirSymbol *symbols;
    size_t nsymbols;
    const CeMirDefine *defines;
    size_t ndefines;
    const CeMirParam *params;
    size_t nparams;
    const char *const *include_dirs;
    size_t ninclude_dirs;
    unsigned opt_level; /* MIR_gen optimization level (0..3, default 2) */
    bool interpret;     /* true => MIR_set_interp_interface instead of MIR_gen */
    bool lazy;          /* true => MIR_set_lazy_gen_interface (avoids compiling unused header inlines) */
    bool no_globals;
    size_t max_pp_lines;       /* 0 => unbounded */
    size_t max_header_inlines; /* 0 => unbounded */
    size_t max_heap_bytes;     /* 0 => unbounded MIR heap budget */
    size_t max_code_bytes;     /* 0 => unbounded MIR code-page budget */
    const CeMirHeapAlloc *heap_alloc; /* optional custom MIR heap allocator */
    const CeMirCodeAlloc *code_alloc; /* optional custom MIR code allocator */
    const char *gen_debug_path; /* diagnostic-only MIR_gen debug dump path (NULL in production; MIR debug level >=1 invokes objdump via popen) */
    int gen_debug_level;        /* diagnostic MIR_gen verbosity when gen_debug_path is set (default 1; ignored when gen_debug_path is NULL) */
} CeMirOptions;

typedef struct {
    double admit_us;
    double c2mir_us;
    double link_gen_us;
    size_t nexports;
    size_t nimports;
    size_t heap_bytes;
    size_t heap_peak_bytes;
    size_t code_bytes;
    size_t code_peak_bytes;
    char source_sha256[65];
    char c_sha256[65];
} CeMirStats;

typedef struct CeMirModule CeMirModule;

/* Pure in-memory compilation of an already-admitted closed preprocessed C11
   snapshot + cesta jit-manifest/1 (c2mir no_prepro_p = 1, zero subprocesses).
   Verifies (closed-tu 1), non-instantiable, (target "mir"), (abi ...),
   (char-signed ...), c-sha256, requested mode/globals/header budgets/
   allow_foreign, refuses opts->ndefines > 0 or opts->nparams > 0, and binds
   only manifest-declared imports present in opts->symbols. */
bool ce_mir_compile_admitted(const char *c_source, size_t c_len,
                             const char *manifest_text, size_t manifest_len,
                             const char *source_name,
                             const CeMirOptions *opts,
                             CeMirModule **out_module,
                             CeMirStats *out_stats,
                             char *error, size_t error_cap);

/* Pure in-memory instantiation + compilation of a build-time admitted
   `cesta jit-check --instantiable` template body + manifest (zero fork/execvp,
   zero preprocessor, zero cc on PATH).
   Verifies (closed-tu 1), (instantiable 1), (renderer-version 1), (target "mir"),
   (abi ...), (char-signed ...), body-sha256, mode/globals/budgets/allow_foreign/
   symbols, validates opts->params against (static-params-schema ...), splices
   the canonical prologue at the single slot marker, and compiles with c2mir
   (no_prepro_p = 1) + MIR_init2 allocator hooks. */
bool ce_mir_compile_instance(const char *body_source, size_t body_len,
                             const char *manifest_text, size_t manifest_len,
                             const char *source_name,
                             const CeMirOptions *opts,
                             CeMirModule **out_module,
                             CeMirStats *out_stats,
                             char *error, size_t error_cap);

/* Pure in-memory verification + canonical concrete C11 rendering for an
   instantiable template body + manifest. Caller frees *out_c with free().
   Used to audit byte-for-byte identity with `cesta jit-check --param --emit-c`. */
bool ce_mir_render_instance(const char *body_source, size_t body_len,
                            const char *manifest_text, size_t manifest_len,
                            const CeMirParam *params, size_t nparams,
                            char **out_c, size_t *out_len,
                            char *error, size_t error_cap);

/* Development/test spawn path (implemented ONLY in cesta_mir_spawn.c; never
   linked into host runtimes that embed cesta_mir.c alone). Runs `cesta jit-check`
   fail-closed with TOCTOU SHA-256 verification and compiles in memory. */
bool ce_mir_load_cesta(const char *cesta_bin, const char *cesta_path,
                       const CeMirOptions *opts,
                       CeMirModule **out_module,
                       CeMirStats *out_stats,
                       char *error, size_t error_cap);

/* Look up a verified exported function address (callable directly from C
   in both JIT and interpreter modes). Returns NULL if not exported. */
void *ce_mir_lookup(const CeMirModule *module, const char *symbol);

/* Return true if SYMBOL is a verified pure/specializable export. */
bool ce_mir_is_pure(const CeMirModule *module, const char *symbol);

/* Query current live MIR heap + executable-code bytes accounted via MIR_init2. */
size_t ce_mir_memory_bytes(const CeMirModule *module,
                           size_t *out_heap_bytes,
                           size_t *out_code_bytes);

/* Release MIR code buffers, context, and allocator state associated with MODULE. */
void ce_mir_unload(CeMirModule *module);

#endif
