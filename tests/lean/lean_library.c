/* Incremental use of the native checker. A file has its own export
 * indices. A declaration belongs to the library only after admission. */
#include "lean_library.h"
#include "lean_fast.h"

#include <stdlib.h>
#include <string.h>

struct LeanLibrary {
    FastKernel kernel;
    uint64_t total_work;
    uint32_t first;
};

LeanLibrary *lean_library_new(const CettaLeanCliOpts *opts, const char **error) {
    LeanLibrary *lib = malloc(sizeof(*lib));
    if (!lib) { *error = "library allocation"; return NULL; }
    CettaLeanStrategy strat = fk_default_strategy();
    strat.profile = opts->profile;
    strat.max_work = opts->max_steps;
    strat.per_declaration = opts->per_declaration;
    strat.num_threads = opts->num_threads ? opts->num_threads : 1u;
    /* The library must retain bodies for later proof hashes and axioms. */
    strat.hash_input = true;
    if (!fk_init(&lib->kernel, &strat)) {
        *error = lib->kernel.reason ? lib->kernel.reason : "library initialization";
        lean_library_free(lib);
        return NULL;
    }
    lib->total_work = 0;
    lib->first = 0;
    return lib;
}

void lean_library_free(LeanLibrary *lib) {
    if (lib) fk_destroy(&lib->kernel);
    free(lib);
}

void lean_library_budget(LeanLibrary *lib, uint64_t budget) {
    lib->kernel.strat.max_work = budget;
    lib->kernel.strat.per_declaration = false;
}

LeanHistoryInfo lean_library_info(const LeanLibrary *lib) {
    const FastKernel *k = &lib->kernel;
    return (LeanHistoryInfo){.size=k->root_count, .added=k->root_count-lib->first, .work=lib->total_work};
}

char *lean_library_name(const LeanLibrary *lib, size_t index) {
    const FastKernel *k = &lib->kernel;
    return index < k->root_count ? fk_display_name(k, k->roots[index]) : NULL;
}

bool lean_library_lookup(LeanLibrary *lib, const char *root, LeanDeclaration *out) {
    FastKernel *k = &lib->kernel;
    const FastDecl *d = fk_root_decl(k, root);
    if (!d || !out) return d != NULL;
    if (!fk_decl_hashes(k, d, &out->type, &out->proof)) return false;
    out->kind = lean_decl_kind(d->kind);
    out->has_proof = d->value != FEXPR_NONE;
    out->name = fk_display_name(k, d->name);
    return out->name != NULL;
}

bool lean_library_axioms(LeanLibrary *lib, const char *root, char ***names, size_t *count) {
    FastKernel *k = &lib->kernel;
    const FastDecl *d = fk_root_decl(k, root);
    return d && fk_collect_axioms(k, d, names, count);
}

char *lean_library_explain(LeanLibrary *lib, const char *root, LeanVerdict *status) {
    return fk_explain_json(&lib->kernel, root, false, status);
}

/* Pools grow by appending. The hash indexes are rebuilt in insertion
 * order when they grow. Removing the most recently inserted entries in
 * reverse order therefore leaves every older probe chain intact. */
typedef struct {
    const LeanVersion *version;
    uint8_t quot;
    uint32_t decls, roots, names, levels, exprs, bigs;
    uint32_t fn, fl, nf, guards;
    size_t bytes;
} LibraryMark;

static LibraryMark mark_library(const FastKernel *k) {
    return (LibraryMark){
        .version=k->version, .quot=k->quot_seen,
        .decls=k->decl_count, .roots=k->root_count, .names=k->names_len,
        .levels=k->levels_len, .exprs=k->exp_len, .bigs=k->bigs_len,
        .fn=k->fn_pool_len, .fl=k->fl_pool_len, .nf=k->nf_pool_len,
        .guards=k->guard_pool_len, .bytes=k->bytes_len
    };
}

static void remove_last(uint32_t *table, uint32_t cap, uint32_t hash, uint32_t index) {
    uint32_t mask = cap - 1u, slot = hash & mask;
    while (table[slot] && table[slot] != index) slot = (slot + 1u) & mask;
    table[slot] = 0;
}

static void rewind_library(FastKernel *k, LibraryMark m) {
    /* No cached expression or universe scope from the branch may become
     * an answer about the next occupants of these positions. */
    fk_restore(k, m.decls, m.quot);
    fk_reset_pers_working_set(k);
    k->version = m.version;
    k->root_count = m.roots;
    k->exp_len = m.exprs;
    k->fn_pool_len = m.fn;
    k->fl_pool_len = m.fl;
    while (k->bigs_len > m.bigs) cetta_big_free(&k->bigs[--k->bigs_len]);
    while (k->names_len > m.names) {
        uint32_t i = --k->names_len;
        remove_last(k->name_hash, k->name_hash_cap, k->names[i].hash, i);
    }
    k->bytes_len = m.bytes;
    while (k->levels_len > m.levels) {
        uint32_t i = --k->levels_len;
        remove_last(k->level_hash, k->level_hash_cap, k->levels[i].hash, i);
    }
    /* A level present before the branch may first have been normalized
     * inside it. Invalidate those slices before releasing the pools. */
    if (k->nf_pool_len != m.nf) {
        for (uint32_t i = 0; i < m.levels; ++i) {
            FastLevel *u = &k->levels[i];
            if (u->nf_off > m.nf) u->nf_off = u->nf_len = 0;
        }
    }
    k->nf_pool_len = m.nf;
    k->guard_pool_len = m.guards;
}

static void reset_document(FastKernel *k) {
    k->status = LEAN_ACCEPT;
    k->limit = LEAN_NO_LIMIT;
    k->reason = k->doubt = NULL;
    k->skipped_literals = 0;
    k->attempted_name = FNAME_NONE;
    k->pending_quot = 0;
    k->line = k->checked = 0;
    k->work = 0;
    k->remaining = k->strat.max_work;
    k->diag_lhs = k->diag_rhs = FEXPR_NONE;
    k->digest[0] = 0;
    k->stats = (FastStats){0};
}

LeanVerdict lean_library_read(LeanLibrary *lib, FILE *input, bool retain, bool observe, LeanObservation *out) {
    FastKernel *k = &lib->kernel;
    LibraryMark before = mark_library(k);
    lib->first = before.roots;
    reset_document(k);
    fk_check_stream(k, input);
    lib->total_work += k->work;
    *out = (LeanObservation){.added=k->root_count-before.roots};
    LeanVerdict verdict = k->status;
    if (verdict != LEAN_ACCEPT) {
        out->attempted = fk_display_name(k, k->attempted_name);
        out->reason = k->reason;
    } else if (observe && k->root_count &&
               (!lean_library_lookup(lib, NULL, &out->root) ||
                !lean_library_axioms(lib, NULL, &out->axioms, &out->naxioms))) {
        out->reason = "declaration observations";
        verdict = LEAN_RESOURCE;
    }

    /* A temporary read keeps its answer and work charge, never its
     * declarations. An extending read preserves each admitted prefix. */
    k->status = LEAN_ACCEPT;
    k->reason = NULL;
    if (!retain || (verdict && k->root_count == before.roots)) {
        rewind_library(k, before);
        reset_document(k);
    }
    return verdict;
}
