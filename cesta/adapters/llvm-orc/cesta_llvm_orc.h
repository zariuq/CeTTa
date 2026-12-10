#ifndef CESTA_LLVM_ORC_H
#define CESTA_LLVM_ORC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct {
    const char *name;
    void *addr;
} CeOrcSymbol;

typedef struct {
    const char *name;
    const char *value; /* NULL => #define NAME 1 */
} CeOrcDefine;

typedef struct {
    const char *mode;  /* "pure", "borrow-write" (default), or "host" */
    const char *clang; /* optional clang executable for C11 -> LLVM bitcode (default "clang") */
    const char *const *allow_foreign;
    size_t nallow_foreign;
    const CeOrcSymbol *symbols;
    size_t nsymbols;
    const CeOrcDefine *defines;
    size_t ndefines;
    const char *const *include_dirs;
    size_t ninclude_dirs;
    unsigned opt_level; /* 0..3, default 2 */
    bool no_globals;
    size_t max_pp_lines;
    size_t max_header_inlines;
} CeOrcOptions;

typedef struct {
    double admit_us;
    double bitcode_us;
    double orc_link_us;
    size_t nexports;
    size_t nimports;
    char source_sha256[65];
    char c_sha256[65];
} CeOrcStats;

typedef struct CeOrcModule CeOrcModule;

/* Compile an already-admitted closed preprocessed C11 snapshot + cesta jit-manifest/1
   into an isolated LLVM ORC LLJIT instance (clang -x cpp-output, no preprocessing).
   Verifies (closed-tu 1), (target "llvm-orc"), c-sha256, requested mode/globals/
   header budgets/allow_foreign, and refuses post-admission opts->ndefines > 0. */
bool ce_orc_compile_admitted(const char *c_source, size_t c_len,
                             const char *manifest_text, size_t manifest_len,
                             const CeOrcOptions *opts,
                             CeOrcModule **out_module,
                             CeOrcStats *out_stats,
                             char *error, size_t error_cap);

/* Run `cesta jit-check --target llvm-orc` fail-closed (with TOCTOU check) and
   load the verified unit into an isolated LLVM ORC LLJIT instance. */
bool ce_orc_load_cesta(const char *cesta_bin, const char *cesta_path,
                       const CeOrcOptions *opts,
                       CeOrcModule **out_module,
                       CeOrcStats *out_stats,
                       char *error, size_t error_cap);

void *ce_orc_lookup(const CeOrcModule *module, const char *symbol);
bool ce_orc_is_pure(const CeOrcModule *module, const char *symbol);
void ce_orc_unload(CeOrcModule *module);

#endif
