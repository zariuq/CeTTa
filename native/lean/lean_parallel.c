/* lean_parallel.c - opt-in prefix-scoped parallel wave engine for Shared Lean.
 *
 * Algebraic design:
 *   1. Eligible safe singletons (LD_THM, LD_OPAQUE, LD_AXIOM, and ordinary
 *      non-arithmetic/non-lookup LD_DEF) with unique names and closed, well-scoped
 *      syntax are tentatively installed at master->decls[base .. base + N - 1]
 *      with conservative hidden = true.
 *   2. During wave execution, master->terms and master->decls[0 .. base + N - 1]
 *      are frozen read-only. Each worker attaches a lightweight TcTerms overlay
 *      once per wave and claims items in strictly increasing index order k via
 *      cetta_mam_prefix_wave.h, setting wk->count = base + k so lean_find sees
 *      the exact serial prefix [0 .. base + k - 1] with zero dependency wave breaks.
 *   3. Because each worker visits strictly increasing prefixes inside one frozen
 *      wave, worker-local LeanPositiveHistory + LeanPausedGraphs + TcBinder +
 *      level/instantiation/head caches stay warm across all items that worker
 *      checks in the wave, eliminating redundant proof-step work.
 *   4. On wave completion, cetta_mam_prefix_wave.h commits [0 .. f - 1] in order,
 *      sets exact d->hidden, updates roots/stats, and on any failure rolls back
 *      master->decls to base + f via lean_restore and replays item f once on
 *      master so diagnostics and --explain comparison_heads match -j 1 bit-for-bit.
 */
#define _POSIX_C_SOURCE 200809L
#include "lean_parallel.h"
#include "native/mam/cetta_mam_order.h"
#include "native/mam/cetta_mam_prefix_wave.h"
#include "native/tcalc/tcalc_memory.h"
#include "native/tcalc/tcalc_records.h"
#include "deep_call.h"
#include "eval.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    LEAN_WAVE_MAX_BATCH = 16384,
    LEAN_WAVE_PAR_MIN = 4,
    LEAN_WAVE_OVERLAY_SOFT_CAP = 393216,
    LEAN_REGION_DEFAULT_BATCH = 64,
    LEAN_REGION_MAX_BATCH = 16384
};

typedef struct {
    LeanDecl  decl;
    LeanBlock ind_block;
    size_t    decl_idx;
    size_t    decl_count;
    size_t    checked_idx;
    bool      is_inductive;
    bool      mentioned;
    size_t    line;
    LeanTerm  attempted;
    uint64_t  remaining;
} LeanWaveItem;

/* Compact serialized constructor field_levels (zero overlay pointer escape). */
typedef struct {
    uint32_t *words;
    size_t    len;
    size_t    cap;
} LeanLevelSer;

typedef struct {
    bool          hidden;
    bool          hidden_fam;
    bool          mismatch;
    uint64_t      work;
    uint64_t      proofs;
    LeanLevelSer  ctor_levels;
    uint8_t       _pad[8];
} LeanStagedResult;

typedef struct {
    LeanKernel kernel;
    TcTerms   *overlay;
    uint64_t   synced_wave_id;
    uint64_t   synced_master_collections;
    uint64_t   synced_rollback_gen;
    bool       initialized;
} LeanWaveWorker;

struct LeanWaveDriver {
    LeanHistory           *history;
    LeanReadStats         *stats;
    LeanSerialAdmitFn      serial_admit;
    LeanSerialBlockFn      serial_block;
    void                  *stream_ctx;
    uint32_t               num_threads;
    size_t                 max_wave;
    size_t                 worker_stack_bytes;
    bool                   explain;
    LeanWaveItem          *items;
    LeanStagedResult      *staged;
    size_t                 count;
    size_t                 wave_base_count;
    size_t                 wave_base_checked;
    uint8_t                wave_base_quot;
    uint64_t               wave_id;
    CettaMamPrefixEpoch    epoch;
    CettaMamPrefixSession *session;
    LeanWaveWorker        *single_worker;
    bool                   single_region;
    bool                   serial_failed_on_master;
};

/* What a worker has found out lasts as long as its own table does. All these tables together may become as large as the
 * common one. */
static size_t overlay_room(const LeanWaveDriver *drv) {
    size_t share = drv->history->kernel.terms->nodes / drv->num_threads;
    return share > LEAN_WAVE_OVERLAY_SOFT_CAP ? share : LEAN_WAVE_OVERLAY_SOFT_CAP;
}

/* ---- Worker callbacks declared in lean_kernel.h ----------------------------- */

void lean_wave_note_neg_read(const LeanKernel *k, LeanTerm name) {
    if (!k || !k->wave_neg_footprint || !name || !k->terms) return;
    if (name >= k->terms->base_nodes) return;
    CettaMamPrefixFootprint *fp = (CettaMamPrefixFootprint *)k->wave_neg_footprint;
    CettaMamPrefixKey key = { .hash = (uint64_t)name * UINT64_C(0x9e3779b97f4a7c15),
                              .id = (uint64_t)name, .payload = NULL };
    (void)cetta_mam_footprint_add_neg(fp, key);
}

bool lean_wave_cancelled(const LeanKernel *k) {
    if (!k || !k->wave_cancel) return false;
    return cetta_mam_prefix_cancelled((const CettaMamPrefixCancel *)k->wave_cancel);
}

uint32_t lean_wave_resolve_threads(uint32_t requested) {
    if (requested >= 1u) return requested;
    const char *env = getenv("CETTA_LEAN_THREADS");
    if (!env || !*env) return 1u;
    char *end = NULL;
    unsigned long n = strtoul(env, &end, 10);
    if (!end || *end != '\0' || n <= 1ul) return 1u;
    if (n > 64ul) n = 64ul;
    return (uint32_t)n;
}

size_t lean_wave_resolve_region_batch(void) {
    const char *env = getenv("CETTA_LEAN_REGION");
    if (!env || !*env) return 0u;
    if (strcmp(env, "on") == 0 || strcmp(env, "yes") == 0 || strcmp(env, "true") == 0)
        return LEAN_REGION_DEFAULT_BATCH;
    char *end = NULL;
    unsigned long n = strtoul(env, &end, 10);
    if (!end || *end != '\0' || n == 0ul) return 0u;
    if (n > (unsigned long)LEAN_REGION_MAX_BATCH) n = (unsigned long)LEAN_REGION_MAX_BATCH;
    return (size_t)n;
}

/* ---- Eligibility & syntax pre-checks (must never change serial semantics) --- */

enum { LSER_DIRECT = 0, LSER_ZERO = 1, LSER_SUCC = 2, LSER_MAX = 3, LSER_IMAX = 4, LSER_PARAM = 5 };

static bool lser_push(LeanLevelSer *b, uint32_t w) {
    if (b->len == b->cap) {
        size_t nc = b->cap ? b->cap * 2u : 32u;
        uint32_t *nw = (uint32_t *)realloc(b->words, nc * sizeof(*nw));
        if (!nw) return false;
        b->words = nw; b->cap = nc;
    }
    b->words[b->len++] = w;
    return true;
}

static bool lser_encode_level(const LeanKernel *wk, LeanLevelSer *b, LeanTerm lv) {
    if (lv < wk->terms->base_nodes)
        return lser_push(b, LSER_DIRECT) && lser_push(b, lv);
    switch (tag(wk, lv)) {
    case L_ZERO: return lser_push(b, LSER_ZERO);
    case L_SUCC: return lser_push(b, LSER_SUCC) && lser_encode_level(wk, b, first(wk, lv));
    case L_MAX:  return lser_push(b, LSER_MAX) && lser_encode_level(wk, b, first(wk, lv)) &&
                        lser_encode_level(wk, b, second(wk, lv));
    case L_IMAX: return lser_push(b, LSER_IMAX) && lser_encode_level(wk, b, first(wk, lv)) &&
                        lser_encode_level(wk, b, second(wk, lv));
    case L_PARAM: {
        LeanTerm nm = first(wk, lv);
        if (nm >= wk->terms->base_nodes) return false;
        return lser_push(b, LSER_PARAM) && lser_push(b, nm);
    }
    default: return false;
    }
}

static bool lser_encode_ctors(const LeanKernel *wk, LeanLevelSer *b,
                              const LeanTerm *fls, uint32_t nctors) {
    if (!lser_push(b, nctors)) return false;
    for (uint32_t c = 0; c < nctors; ++c) {
        LeanTerm fl = fls[c];
        if (!fl || fl < wk->terms->base_nodes) {
            if (!lser_push(b, UINT32_MAX) || !lser_push(b, fl)) return false;
        } else {
            uint32_t nf = width(wk, fl);
            if (nf == UINT32_MAX || !lser_push(b, nf)) return false;
            for (uint32_t i = 0; i < nf; ++i)
                if (!lser_encode_level(wk, b, part(wk, fl, i))) return false;
        }
    }
    return true;
}

static LeanTerm lser_decode_level(LeanKernel *master, const LeanLevelSer *b, size_t *pos) {
    if (*pos >= b->len) return 0;
    uint32_t op = b->words[(*pos)++];
    switch (op) {
    case LSER_DIRECT: return (*pos < b->len) ? b->words[(*pos)++] : 0;
    case LSER_ZERO:   return master->zero;
    case LSER_SUCC: {
        LeanTerm x = lser_decode_level(master, b, pos);
        return x ? succ(master, x) : 0;
    }
    case LSER_MAX: case LSER_IMAX: {
        LeanTerm x = lser_decode_level(master, b, pos);
        LeanTerm y = x ? lser_decode_level(master, b, pos) : 0;
        return y ? LEAN_NODE(master, op == LSER_MAX ? L_MAX : L_IMAX, x, y) : 0;
    }
    case LSER_PARAM: {
        if (*pos >= b->len) return 0;
        return LEAN_NODE(master, L_PARAM, b->words[(*pos)++]);
    }
    default: return 0;
    }
}

static bool lser_apply_ctors(LeanKernel *master, size_t ctor_start, uint32_t nctors,
                             const LeanLevelSer *b) {
    if (!b || !b->words || b->len < 1u) return nctors == 0;
    size_t pos = 0;
    if (b->words[pos++] != nctors) return false;
    LeanTerm stack[32];
    for (uint32_t c = 0; c < nctors; ++c) {
        if (pos >= b->len) return false;
        uint32_t tag_n = b->words[pos++];
        LeanTerm fl = 0;
        if (tag_n == UINT32_MAX) {
            if (pos >= b->len) return false;
            fl = b->words[pos++];
        } else {
            LeanTerm *arr = tag_n <= 32 ? stack : (LeanTerm *)malloc(tag_n * sizeof(*arr));
            if (tag_n && !arr) return false;
            bool ok = true;
            for (uint32_t i = 0; ok && i < tag_n; ++i) {
                arr[i] = lser_decode_level(master, b, &pos);
                if (!arr[i]) ok = false;
            }
            if (ok) fl = lean_vector(master, arr, tag_n);
            if (arr != stack) free(arr);
            if (!ok || !fl) return false;
        }
        master->decls[ctor_start + c].field_levels = fl;
    }
    return pos == b->len && master->status == LEAN_ACCEPT;
}

static void free_wave_items(LeanWaveDriver *drv, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        if (drv->staged) {
            if (drv->staged[i].ctor_levels.words) {
                free(drv->staged[i].ctor_levels.words);
                drv->staged[i].ctor_levels = (LeanLevelSer){0};
            }
            drv->staged[i].mismatch = false;
        }
        if (drv->items[i].is_inductive && drv->items[i].ind_block.decls) {
            for (uint32_t j = 0; j < drv->items[i].ind_block.size; ++j)
                free(drv->items[i].ind_block.decls[j].rules);
            free(drv->items[i].ind_block.decls);
            drv->items[i].ind_block = (LeanBlock){0};
            drv->items[i].is_inductive = false;
        }
    }
}

static bool is_builtin_ind_name(const LeanKernel *k, LeanTerm nm) {
    return nm == k->nat || nm == k->nat_zero || nm == k->nat_succ ||
           nm == k->boolean || nm == k->yes || nm == k->no ||
           nm == k->string || nm == k->string_of_list ||
           nm == k->list || nm == k->cons || nm == k->nil_ctor ||
           nm == k->character || nm == k->char_of_nat ||
           nm == k->eq || nm == k->byte_array || nm == k->byte_size ||
           nm == k->byte_get || nm == k->byte || nm == k->byte_of_nat ||
           nm == k->array_of_list;
}

static bool syntactic_family_level(const LeanKernel *k, const LeanDecl *d, LeanTerm *out_level) {
    LeanTerm it = d->type;
    uint32_t total = d->num_params + d->indices;
    for (uint32_t i = 0; i < total; ++i) {
        if (tag(k, it) != L_PI) return false;
        it = body_of(k, it);
    }
    if (tag(k, it) != L_SORT) return false;
    *out_level = first(k, it);
    return *out_level != 0;
}

/* Compute exact syntactic field_uses for a constructor whose type has
 * num_params + fields syntactic L_PI binders (verified inside worker). */
static bool syntactic_ctor_field_uses(LeanKernel *k, const LeanDecl *cd, LeanTerm *out_uses) {
    uint32_t params = cd->num_params, count = cd->fields;
    if (params > UINT32_MAX - count) return false;
    bool project = count && lean_project_fields(k);
    LeanTerm it = cd->type;
    for (uint32_t i = 0; i < params; ++i) {
        if (tag(k, it) != L_PI) return false;
        it = project ? body_of(k, it) : lean_open(k, it, local_name(k, i + 1));
        if (!it) return false;
    }
    /* Verify the claimed width before allocating from it. */
    LeanTerm end = it;
    for (uint32_t i = 0; i < count; ++i) {
        if (tag(k, end) != L_PI) return false;
        end = body_of(k, end);
    }
    if (!end || tag(k, end) == L_PI) return false;
    LeanTerm stack[32] = {0};
    LeanTerm *uses = count <= 32 ? stack : calloc(count, sizeof(*uses));
    if (!uses) return false;
    bool ok = true;
    for (uint32_t i = 0; i < count; ++i) {
        if (project) {
            LeanTerm type = domain(k, it);
            if (!type || lean_field_image(k, type, NULL, params, params + i, uses) != type) {
                ok = false;
                break;
            }
            it = body_of(k, it);
        } else {
            LeanTerm x = local_name(k, params + i + 1);
            LeanTerm o1 = lean_open(k, it, x);
            LeanTerm o0 = lean_open(k, it, local_name(k, 0));
            if (!o1 || !o0) { ok = false; break; }
            uses[i] = small(k, o1 != o0);
            it = o1;
        }
    }
    if (project && ok) {
        ok = lean_field_image(k, it, NULL, params, params + count, uses) == it;
        if (ok) for (uint32_t i = 0; i < count; ++i) uses[i] = small(k, uses[i]);
    }
    if (ok) {
        *out_uses = lean_vector(k, uses, count);
        ok = *out_uses != 0;
    }
    if (uses != stack) free(uses);
    return ok && k->status == LEAN_ACCEPT;
}

static bool syntax_closed_and_scoped(LeanKernel *k, LeanTerm params, LeanTerm e) {
    if (!e) return false;
    if (tc_locally_closed(k->terms, e) != TC_DECIDED_ADMITTED) return false;
    LeanTerm saved_params = k->parameters;
    LeanVerdict saved_st = k->status;
    const char *saved_rs = k->reason;
    LeanLimit saved_lim = k->limit;
    k->parameters = params;
    bool ok = lean_well_scoped(k, e);
    k->parameters = saved_params;
    if (k->status != LEAN_RESOURCE) {
        k->status = saved_st;
        k->reason = saved_rs;
        k->limit = saved_lim;
    }
    return ok;
}

/* ---- CettaMamPrefixOps implementation for Shared Lean ----------------------- */

static bool lean_wave_interrupt(void *vdrv) {
    LeanWaveDriver *drv = (LeanWaveDriver *)vdrv;
    LeanKernel *master = &drv->history->kernel;
    return master->call ? cetta_deep_call_interrupted(master->call) : eval_native_interrupted();
}

static bool lean_wave_worker_init(uint32_t worker_id, void *vprefix, void **worker_out) {
    (void)worker_id;
    LeanWaveDriver *drv = (LeanWaveDriver *)vprefix;
    const LeanKernel *master = &drv->history->kernel;

    LeanWaveWorker *w = (LeanWaveWorker *)calloc(1u, sizeof(*w));
    if (!w) return false;
    w->overlay = tc_terms_new_overlay(master->terms);
    if (!w->overlay) {
        free(w);
        return false;
    }
    TcBinder *binder = tc_binder_new(w->overlay);
    if (!binder) {
        tc_terms_free(w->overlay);
        free(w);
        return false;
    }

    LeanKernel *wk = &w->kernel;
    wk->terms = w->overlay;
    wk->binder = binder;
    wk->borrowed_terms = true;
    wk->wave_worker = true;
    wk->default_work = master->default_work;
    memcpy(wk->tags, master->tags, sizeof wk->tags);
    wk->nil = master->nil;
    wk->zero = master->zero;
    wk->prop = master->prop;
    wk->anonymous = master->anonymous;
    wk->kind = master->kind;
    wk->kinds = master->kinds;
    wk->nat = master->nat;
    wk->nat_zero = master->nat_zero;
    wk->nat_succ = master->nat_succ;
    wk->boolean = master->boolean;
    wk->yes = master->yes;
    wk->no = master->no;
    wk->string = master->string;
    wk->string_of_list = master->string_of_list;
    wk->list = master->list;
    wk->cons = master->cons;
    wk->nil_ctor = master->nil_ctor;
    wk->character = master->character;
    wk->char_of_nat = master->char_of_nat;
    wk->eq = master->eq;
    memcpy(wk->quot, master->quot, sizeof wk->quot);
    wk->byte_array = master->byte_array;
    wk->byte_size = master->byte_size;
    wk->byte_get = master->byte_get;
    wk->byte = master->byte;
    wk->byte_of_nat = master->byte_of_nat;
    wk->array_of_list = master->array_of_list;
    memcpy(wk->tracked_params, master->tracked_params, sizeof wk->tracked_params);
    wk->version = master->version;
    wk->policy = master->policy;
    wk->group_products = master->group_products;
    wk->retain_equations = false;
    wk->retain_history = master->retain_history;
    wk->support_only = master->support_only;
    wk->verdict_only = master->verdict_only;
    wk->document = true;
    wk->attempt = LEAN_ATTEMPT;
    wk->parameters = wk->nil;
    wk->decl_cache = calloc(LEAN_DECL_CACHE, sizeof *wk->decl_cache);
    if (!wk->decl_cache) {
        tc_binder_free(binder);
        tc_terms_free(w->overlay);
        free(w);
        return false;
    }
    wk->decl_cache_gen = w->overlay->collections;

    *worker_out = w;
    return true;
}

static void lean_wave_worker_fini(uint32_t worker_id, void *vprefix, void *vworker) {
    (void)worker_id;
    (void)vprefix;
    LeanWaveWorker *w = (LeanWaveWorker *)vworker;
    if (!w) return;
    LeanKernel *wk = &w->kernel;
    /* Borrowed read-only views into master must never be freed by workers. */
    wk->decls = NULL;
    wk->count = 0;
    wk->names = (TcTermMemo){0};
    wk->kind = NULL;
    lean_release_scratch(wk);
    free(wk->decl_cache);
    wk->decl_cache = NULL;
    free(wk->inst_rows);
    wk->inst_rows = NULL;
    free(wk->base_inst);
    wk->base_inst = NULL;
    tc_binder_free(wk->binder);
    wk->binder = NULL;
    tc_terms_free(w->overlay);
    free(w);
}

static CettaMamPrefixEpoch lean_wave_epoch(const void *vprefix) {
    const LeanWaveDriver *drv = (const LeanWaveDriver *)vprefix;
    return drv->epoch;
}

static bool lean_wave_classify(const void *vprefix, size_t item_idx,
                               CettaMamItemDesc *out_desc,
                               CettaMamPrefixReport *out_err) {
    (void)vprefix;
    (void)item_idx;
    (void)out_err;
    /* All queued items have already passed duplicate/closedness screening and
     * sit at distinct prefix-scoped indices decl_idx = base + item_idx. */
    out_desc->kind = CETTA_MAM_ITEM_INDEPENDENT;
    out_desc->has_publish_key = false;
    out_desc->deps = NULL;
    out_desc->dep_count = 0u;
    return true;
}

static void lean_wave_check(void *vworker, const void *vro_prefix, size_t item_idx,
                            CettaMamPrefixEpoch snapshot_epoch,
                            const CettaMamPrefixCancel *cancel,
                            CettaMamPrefixFootprint *footprint,
                            void **staged_out, CettaMamPrefixReport *report_out) {
    (void)snapshot_epoch;
    (void)footprint;
    LeanWaveWorker *w = (LeanWaveWorker *)vworker;
    const LeanWaveDriver *drv = (const LeanWaveDriver *)vro_prefix;
    const LeanKernel *master = &drv->history->kernel;
    const LeanWaveItem *item = &drv->items[item_idx];
    LeanKernel *wk = &w->kernel;

    /* Reset worker overlay & scratch caches once per wave (or on OOM / soft cap).
     * Within one frozen wave, every worker visits strictly increasing item indices
     * k_1 < k_2 < ..., so wk->count grows monotonically and overlay + binder +
     * LeanPositiveHistory + LeanPausedGraphs + memo caches stay warm across all
     * items checked by this worker in the wave. */
    bool hard_reset = !w->initialized ||
        w->overlay->failed ||
        w->overlay->nodes > overlay_room(drv);
    bool wave_reset = hard_reset || w->synced_wave_id != drv->wave_id;
    if (wave_reset) {
        bool clear_decl = !w->initialized ||
            w->synced_master_collections != master->terms->collections ||
            w->synced_rollback_gen != master->rollback_gen;
        tc_terms_overlay_reset(w->overlay);
        if (hard_reset) lean_release_scratch(wk);
        else lean_reset_wave_scratch(wk, clear_decl);
        w->synced_wave_id = drv->wave_id;
        w->synced_master_collections = master->terms->collections;
        w->synced_rollback_gen = master->rollback_gen;
        w->initialized = true;
    }

    /* Borrow frozen read-only environment prefix [0 .. item->decl_idx - 1],
     * with capacity clamped to item->decl_idx + item->decl_count (exact width). */
    wk->decls = master->decls;
    wk->capacity = item->decl_idx + item->decl_count;
    wk->count = item->decl_idx;
    wk->checked = item->checked_idx;
    wk->names = master->names;
    wk->kind = master->kind;
    wk->kinds = master->kinds;
    wk->version = master->version;
    wk->rollback_gen = master->rollback_gen;
    wk->quot_seen = master->quot_seen;
    wk->skipped_literals = master->skipped_literals;
    wk->policy = master->policy;
    wk->retain_history = master->retain_history;
    wk->support_only = master->support_only;
    wk->verdict_only = master->verdict_only;

    wk->status = LEAN_ACCEPT;
    wk->reason = NULL;
    wk->conflict = 0;
    wk->limit = LEAN_NO_LIMIT;
    wk->work = 0;
    wk->proofs = 0;
    wk->remaining = item->remaining;
    wk->line = item->line;
    wk->hidden = false;
    wk->doubt = NULL;
    wk->observed = 0;
    wk->attempts = 0;
    wk->unfold_probes = 0;
    wk->attempt_truncations = 0;
    wk->attempt = LEAN_ATTEMPT;
    wk->wave_neg_footprint = NULL;
    wk->wave_cancel = cancel;
    wk->wave_aborted = false;
    wk->wave_field_level_miss = false;
    lean_set_stack_limits(wk, (uintptr_t)__builtin_frame_address(0), drv->worker_stack_bytes);

    uint64_t mem_ep = tc_memory_short_epoch();
    bool ok = false;
    bool hidden_fam = false, hidden_rest = false, mismatch = false;
    LeanLevelSer ctor_lser = {0};
    if (item->is_inductive) {
        LeanDecl local_buf[16];
        LeanTerm fl_buf[16];
        uint32_t nctors = item->ind_block.constructors;
        LeanDecl *ld = item->ind_block.size <= 16 ? local_buf : malloc(item->ind_block.size * sizeof(*ld));
        LeanTerm *fls = nctors <= 16 ? fl_buf : malloc(nctors * sizeof(*fls));
        if (ld && (!nctors || fls)) {
            memcpy(ld, item->ind_block.decls, item->ind_block.size * sizeof(*ld));
            LeanBlock lb = item->ind_block;
            lb.decls = ld;
            lean_start_value(wk, &lb.decls[0]);
            ok = lean_inductive_wave(wk, &lb, &hidden_fam, &hidden_rest, &mismatch, fls, nctors);
            if (ok && wk->count != item->decl_idx + item->decl_count) {
                ok = false; mismatch = true;
                lean_fail(wk, LEAN_REFUSE, "wave inductive cursor mismatch");
            }
            if (ok && wk->status == LEAN_ACCEPT && nctors) {
                if (!lser_encode_ctors(wk, &ctor_lser, fls, nctors)) {
                    free(ctor_lser.words); ctor_lser = (LeanLevelSer){0};
                    ok = false; mismatch = true;
                    lean_fail(wk, LEAN_REFUSE, "wave field_levels serialize");
                }
            }
        } else {
            lean_fail(wk, LEAN_RESOURCE, "wave inductive");
        }
        if (ld && ld != local_buf) free(ld);
        if (fls && fls != fl_buf) free(fls);
    } else {
        lean_start_value(wk, &item->decl);
        ok = lean_check_value_decl(wk, &item->decl);
    }

    wk->wave_cancel = NULL;

    bool interrupted = wk->wave_aborted ||
        (wk->status == LEAN_RESOURCE && wk->reason && strcmp(wk->reason, "interrupted") == 0);
    bool oom = !interrupted &&
        (tc_memory_short() || tc_memory_short_epoch() != mem_ep ||
         w->overlay->failed ||
         (wk->status == LEAN_RESOURCE && wk->limit == LEAN_NO_LIMIT));

    if (oom) {
        free(ctor_lser.words);
        w->initialized = false;
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                   (uint32_t)LEAN_RESOURCE, item->attempted,
                                                   item->line, wk->reason ? wk->reason : "memory");
        return;
    }
    if (interrupted) {
        free(ctor_lser.words);
        lean_begin(wk, wk->nil);
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_INTERRUPTED, item_idx,
                                                   (uint32_t)LEAN_RESOURCE, item->attempted,
                                                   item->line, "interrupted");
        return;
    }
    if (ok && wk->status == LEAN_ACCEPT) {
        /* Make this proved graph reusable for subsequent items claimed by this
         * worker in the same frozen wave (strictly increasing decl_idx). */
        if (!item->is_inductive) {
            wk->count = item->decl_idx + 1u;
            lean_finish_value(wk, &item->decl);
        }
        drv->staged[item_idx] = (LeanStagedResult){
            .hidden = item->is_inductive ? hidden_rest : (wk->hidden || item->decl.kind == LD_AXIOM || item->decl.kind == LD_OPAQUE),
            .hidden_fam = hidden_fam,
            .work = wk->work,
            .proofs = wk->proofs,
            .ctor_levels = ctor_lser
        };
        *staged_out = &drv->staged[item_idx];
        *report_out = cetta_mam_prefix_report_ok();
        report_out->item_index = item_idx;
        return;
    }

    free(ctor_lser.words);
    lean_begin(wk, wk->nil);
    drv->staged[item_idx].mismatch = mismatch || wk->wave_field_level_miss;
    CettaMamPrefixStatus st = (wk->status == LEAN_FAULT)
        ? CETTA_MAM_PREFIX_FAULT
        : CETTA_MAM_PREFIX_REFUSED;
    *report_out = cetta_mam_prefix_report_make(st, item_idx, (uint32_t)wk->status,
                                               item->attempted, item->line,
                                               wk->reason ? wk->reason : "refused");
}

static void lean_wave_publish(void *vprefix, size_t item_idx, void **staged_inout,
                              CettaMamPrefixReport *report_out) {
    LeanWaveDriver *drv = (LeanWaveDriver *)vprefix;
    LeanHistory *h = drv->history;
    LeanKernel *master = &h->kernel;
    const LeanWaveItem *item = &drv->items[item_idx];
    const LeanStagedResult *st = (const LeanStagedResult *)(*staged_inout);
    *staged_inout = NULL;

    if (!lean_reserve(master, (void **)&h->roots, &h->capacity, h->size + 1u, sizeof(*h->roots))) {
        drv->serial_failed_on_master = true;
        *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                   (uint32_t)LEAN_RESOURCE, item->attempted,
                                                   item->line, "roots");
        return;
    }

    LeanDecl *entry = &master->decls[item->decl_idx];
    if (item->is_inductive) {
        if (item->ind_block.constructors && !lser_apply_ctors(master, item->decl_idx + item->ind_block.families,
                                                              item->ind_block.constructors, &st->ctor_levels)) {
            drv->serial_failed_on_master = true;
            *report_out = cetta_mam_prefix_report_make(CETTA_MAM_PREFIX_NO_MEMORY, item_idx,
                                                       (uint32_t)LEAN_RESOURCE, item->attempted,
                                                       item->line, "field_levels");
            return;
        }
        for (uint32_t j = 0; j < item->ind_block.families; ++j)
            master->decls[item->decl_idx + j].hidden = st->hidden_fam;
        for (uint32_t j = item->ind_block.families; j < item->decl_count; ++j)
            master->decls[item->decl_idx + j].hidden = st->hidden;
    } else {
        entry->hidden = st->hidden;
    }
    h->roots[h->size++] = item->attempted;
    ++master->checked;
    master->work += st->work;
    master->proofs += st->proofs;
    if (drv->stats) {
        if (st->work > drv->stats->max_work) {
            drv->stats->max_work = st->work;
            drv->stats->max_work_line = item->line;
            drv->stats->max_work_name = item->attempted;
        }
        if (st->proofs > drv->stats->max_proofs) {
            drv->stats->max_proofs = st->proofs;
            drv->stats->max_proofs_line = item->line;
        }
    }
    if (h->checking) {
        if (entry->kind == LD_OPAQUE || (entry->kind == LD_THM &&
            (!master->version->reveals_theorems || !item->mentioned)))
            entry->value = 0;
    }
    if (master->graph.history) {
        master->graph.history->active = false;
        master->graph.history->reusable = false;
    }

    ++drv->epoch.content;
    *report_out = cetta_mam_prefix_report_ok();
    report_out->item_index = item_idx;
}

static void lean_wave_serial(void *vprefix, size_t item_idx, CettaMamPrefixReport *report_out) {
    /* Only invoked if cetta_mam_prefix_wave.h falls back or rechecks an unclaimed slot.
     * Roll back tentative tail from item->decl_idx onward before running serially. */
    LeanWaveDriver *drv = (LeanWaveDriver *)vprefix;
    LeanKernel *master = &drv->history->kernel;
    const LeanWaveItem *item = &drv->items[item_idx];
    size_t saved_line = master->line;
    if (master->count > item->decl_idx)
        lean_restore(master, item->decl_idx, drv->wave_base_quot);

    bool ok = item->is_inductive
        ? drv->serial_block(drv->stream_ctx, &item->ind_block,
                            item->line, item->attempted, item->remaining)
        : drv->serial_admit(drv->stream_ctx, &item->decl, item->mentioned,
                            item->line, item->attempted, item->remaining);
    if (ok) {
        master->line = saved_line;
        ++drv->epoch.content;
        *report_out = cetta_mam_prefix_report_ok();
        report_out->item_index = item_idx;
        return;
    }

    drv->serial_failed_on_master = true;
    CettaMamPrefixStatus st = CETTA_MAM_PREFIX_REFUSED;
    if (master->status == LEAN_FAULT) st = CETTA_MAM_PREFIX_FAULT;
    else if (master->status == LEAN_RESOURCE && master->limit == LEAN_NO_LIMIT) {
        st = (master->reason && strcmp(master->reason, "interrupted") == 0)
            ? CETTA_MAM_PREFIX_INTERRUPTED : CETTA_MAM_PREFIX_NO_MEMORY;
    }
    *report_out = cetta_mam_prefix_report_make(st, item_idx, (uint32_t)master->status,
                                               item->attempted, item->line,
                                               master->reason ? master->reason : "refused");
}

/* ---- Driver lifecycle & streaming interface --------------------------------- */

LeanWaveDriver *lean_wave_open(LeanHistory *history, LeanReadStats *stats,
                               uint32_t num_threads, size_t region_batch, bool explain,
                               LeanSerialAdmitFn serial_admit, LeanSerialBlockFn serial_block,
                               void *stream_ctx) {
    bool single_region = (num_threads <= 1u && region_batch >= 1u);
    if (!history || (!single_region && num_threads < 2u) || !serial_admit) return NULL;
    LeanWaveDriver *drv = (LeanWaveDriver *)calloc(1u, sizeof(*drv));
    if (!drv) return NULL;

    size_t max_wave = single_region ? region_batch : LEAN_WAVE_MAX_BATCH;
    if (max_wave < 1u) max_wave = 1u;
    if (max_wave > LEAN_REGION_MAX_BATCH) max_wave = LEAN_REGION_MAX_BATCH;
    drv->items = (LeanWaveItem *)calloc(max_wave, sizeof(*drv->items));
    drv->staged = (LeanStagedResult *)calloc(max_wave, sizeof(*drv->staged));
    if (!drv->items || !drv->staged) {
        free(drv->items);
        free(drv->staged);
        free(drv);
        return NULL;
    }

    size_t stack_bytes = cetta_deep_call_stack();
    if (!stack_bytes) stack_bytes = 8u * 1024u * 1024u;
    drv->history = history;
    drv->stats = stats;
    drv->serial_admit = serial_admit;
    drv->serial_block = serial_block;
    drv->stream_ctx = stream_ctx;
    drv->num_threads = single_region ? 1u : num_threads;
    drv->single_region = single_region;
    drv->max_wave = max_wave;
    drv->worker_stack_bytes = stack_bytes;
    drv->explain = explain;
    return drv;
}

void lean_wave_close(LeanWaveDriver *drv) {
    if (!drv) return;
    /* Defensive: never leave unchecked tentative declarations in master->decls. */
    if (drv->count > 0u && drv->history) {
        LeanKernel *master = &drv->history->kernel;
        if (master->count > drv->wave_base_count)
            lean_restore(master, drv->wave_base_count, drv->wave_base_quot);
        free_wave_items(drv, drv->count);
        drv->count = 0u;
    }
    if (drv->single_worker) {
        lean_wave_worker_fini(0u, drv, drv->single_worker);
        drv->single_worker = NULL;
    }
    if (drv->session) cetta_mam_prefix_session_destroy(drv->session);
    free(drv->items);
    free(drv->staged);
    free(drv);
}

size_t lean_wave_pending(const LeanWaveDriver *drv) {
    return drv ? drv->count : 0u;
}

static bool ensure_session(LeanWaveDriver *drv) {
    if (drv->session) return true;
    CettaMamPrefixOps ops;
    memset(&ops, 0, sizeof(ops));
    ops.worker_init = lean_wave_worker_init;
    ops.worker_fini = lean_wave_worker_fini;
    ops.epoch_fn = lean_wave_epoch;
    ops.classify_fn = lean_wave_classify;
    ops.append_only_immutable_bindings = true;
    ops.check_fn = lean_wave_check;
    ops.publish_fn = lean_wave_publish;
    ops.serial_fn = lean_wave_serial;

    CettaMamPrefixConfig cfg;
    memset(&cfg, 0, sizeof(cfg));
    cfg.num_threads = drv->num_threads;
    cfg.max_wave = drv->max_wave;
    cfg.worker_stack_bytes = drv->worker_stack_bytes;
    cfg.commit_mode = CETTA_MAM_COMMIT_PREFIX;
    cfg.allow_serial_fallback = true;
    cfg.interrupt_fn = lean_wave_interrupt;
    cfg.interrupt_ctx = drv;

    CettaMamPrefixReport err = cetta_mam_prefix_report_ok();
    drv->session = cetta_mam_prefix_session_create(drv, &ops, &cfg, &err);
    return drv->session != NULL;
}

static bool flush_serially(LeanWaveDriver *drv, size_t n, size_t saved_line,
                           LeanTerm *attempted_out) {
    LeanHistory *h = drv->history;
    LeanKernel *master = &h->kernel;
    lean_restore(master, drv->wave_base_count, drv->wave_base_quot);
    for (size_t i = 0u; i < n; ++i) {
        const LeanWaveItem *it = &drv->items[i];
        bool ok = it->is_inductive
            ? drv->serial_block(drv->stream_ctx, &it->ind_block,
                                it->line, it->attempted, it->remaining)
            : drv->serial_admit(drv->stream_ctx, &it->decl, it->mentioned,
                                it->line, it->attempted, it->remaining);
        if (!ok) {
            master->line = it->line;
            if (attempted_out) *attempted_out = it->attempted;
            free_wave_items(drv, n);
            return false;
        }
        ++drv->epoch.content;
    }
    free_wave_items(drv, n);
    master->line = saved_line;
    if (h->per_declaration) master->remaining = h->budget;
    return true;
}

/* Single-worker synchronous TcTerms overlay region-drop execution: zero threads,
 * zero mutexes, zero escaping overlay references. Keeps LeanPositiveHistory,
 * LeanPausedGraphs, TcBinder, and memo caches warm across all n items in the
 * batch, then drops all temporary overlay nodes in O(1) via tc_terms_overlay_reset
 * before the next batch parses into master->terms. */
static bool flush_single_region(LeanWaveDriver *drv, size_t n, size_t saved_line,
                                LeanTerm *attempted_out) {
    LeanHistory *h = drv->history;
    LeanKernel *master = &h->kernel;
    if (!drv->single_worker) {
        void *wptr = NULL;
        if (!lean_wave_worker_init(0u, drv, &wptr))
            return flush_serially(drv, n, saved_line, attempted_out);
        drv->single_worker = (LeanWaveWorker *)wptr;
    }

    LeanWaveWorker *w = drv->single_worker;
    LeanKernel *wk = &w->kernel;
    struct timespec t0 = {0}, t1 = {0};
    if (drv->stats) clock_gettime(CLOCK_MONOTONIC, &t0);

    bool hard_reset = !w->initialized || w->overlay->failed ||
                      w->overlay->nodes > LEAN_WAVE_OVERLAY_SOFT_CAP;
    bool clear_decl = !w->initialized ||
                      w->synced_master_collections != master->terms->collections ||
                      w->synced_rollback_gen != master->rollback_gen;
    tc_terms_overlay_reset(w->overlay);
    if (hard_reset) lean_release_scratch(wk);
    else lean_reset_wave_scratch(wk, clear_decl);
    w->synced_master_collections = master->terms->collections;
    w->synced_rollback_gen = master->rollback_gen;
    w->initialized = true;

    wk->decls = master->decls;
    wk->names = master->names;
    wk->kind = master->kind;
    wk->kinds = master->kinds;
    wk->version = master->version;
    wk->rollback_gen = master->rollback_gen;
    wk->quot_seen = master->quot_seen;
    wk->skipped_literals = master->skipped_literals;
    wk->policy = master->policy;
    wk->retain_history = master->retain_history;
    wk->support_only = master->support_only;
    wk->verdict_only = master->verdict_only;
    wk->wave_neg_footprint = NULL;
    wk->wave_cancel = NULL;
    wk->stack_anchor = master->stack_anchor;
    wk->stack_budget = master->stack_budget;
    wk->stack_hard = master->stack_hard;

    size_t fail_idx = n;
    bool fail_oom = false;
    bool fail_int = false;
    bool fail_roots = false;
    bool fail_mismatch = false;

    for (size_t i = 0u; i < n; ++i) {
        const LeanWaveItem *item = &drv->items[i];
        if (lean_wave_interrupt(drv)) {
            fail_idx = i;
            fail_int = true;
            break;
        }
        if (w->overlay->nodes > LEAN_WAVE_OVERLAY_SOFT_CAP) {
            if (drv->stats) {
                drv->stats->region_nodes_dropped += w->overlay->nodes;
                if (w->overlay->nodes > drv->stats->region_peak_nodes)
                    drv->stats->region_peak_nodes = w->overlay->nodes;
                ++drv->stats->region_resets;
            }
            tc_terms_overlay_reset(w->overlay);
            lean_release_scratch(wk);
        }

        wk->capacity = item->decl_idx + item->decl_count;
        wk->count = item->decl_idx;
        wk->checked = item->checked_idx;
        wk->status = LEAN_ACCEPT;
        wk->reason = NULL;
        wk->conflict = 0;
        wk->limit = LEAN_NO_LIMIT;
        wk->work = 0;
        wk->proofs = 0;
        wk->remaining = item->remaining;
        wk->line = item->line;
        wk->hidden = false;
        wk->doubt = NULL;
        wk->observed = 0;
        wk->attempts = 0;
        wk->unfold_probes = 0;
        wk->attempt_truncations = 0;
        wk->attempt = LEAN_ATTEMPT;
        wk->wave_aborted = false;
        wk->wave_field_level_miss = false;

        uint64_t mem_ep = tc_memory_short_epoch();
        bool ok = false, hidden_fam = false, hidden_rest = false, mismatch = false;
        LeanLevelSer ctor_lser = {0};
        if (item->is_inductive) {
            LeanDecl local_buf[16];
            LeanTerm fl_buf[16];
            uint32_t nctors = item->ind_block.constructors;
            LeanDecl *ld = item->ind_block.size <= 16 ? local_buf : malloc(item->ind_block.size * sizeof(*ld));
            LeanTerm *fls = nctors <= 16 ? fl_buf : malloc(nctors * sizeof(*fls));
            if (ld && (!nctors || fls)) {
                memcpy(ld, item->ind_block.decls, item->ind_block.size * sizeof(*ld));
                LeanBlock lb = item->ind_block; lb.decls = ld;
                lean_start_value(wk, &lb.decls[0]);
                ok = lean_inductive_wave(wk, &lb, &hidden_fam, &hidden_rest, &mismatch, fls, nctors);
                if (ok && wk->count != item->decl_idx + item->decl_count) {
                    ok = false; mismatch = true;
                }
                if (ok && wk->status == LEAN_ACCEPT && nctors) {
                    if (!lser_encode_ctors(wk, &ctor_lser, fls, nctors)) {
                        free(ctor_lser.words); ctor_lser = (LeanLevelSer){0};
                        ok = false; mismatch = true; lean_fail(wk, LEAN_REFUSE, "region field_levels");
                    }
                }
            } else lean_fail(wk, LEAN_RESOURCE, "region inductive");
            if (ld && ld != local_buf) free(ld);
            if (fls && fls != fl_buf) free(fls);
        } else {
            lean_start_value(wk, &item->decl);
            ok = lean_check_value_decl(wk, &item->decl);
        }

        bool interrupted = wk->wave_aborted ||
            (wk->status == LEAN_RESOURCE && wk->reason && strcmp(wk->reason, "interrupted") == 0);
        bool oom = !interrupted &&
            (tc_memory_short() || tc_memory_short_epoch() != mem_ep ||
             w->overlay->failed ||
             (wk->status == LEAN_RESOURCE && wk->limit == LEAN_NO_LIMIT));

        if (oom || interrupted || !ok || wk->status != LEAN_ACCEPT) {
            free(ctor_lser.words);
            fail_idx = i;
            fail_mismatch = mismatch || wk->wave_field_level_miss;
            fail_oom = oom;
            fail_int = interrupted;
            break;
        }

        /* Accepted: stage result without mutating master->terms or master->decls
         * while w->overlay is live (same frozen-prefix invariant as parallel mode). */
        if (!item->is_inductive) {
            wk->count = item->decl_idx + 1u;
            lean_finish_value(wk, &item->decl);
        }
        drv->staged[i] = (LeanStagedResult){
            .hidden = item->is_inductive ? hidden_rest : (wk->hidden || item->decl.kind == LD_AXIOM || item->decl.kind == LD_OPAQUE),
            .hidden_fam = hidden_fam,
            .mismatch = false,
            .work = wk->work,
            .proofs = wk->proofs,
            .ctor_levels = ctor_lser
        };
    }

    /* Immediately drop all scratch terms created in the overlay in O(1) BEFORE
     * committing staged field_levels or roots into master->terms / master->decls. */
    size_t dropped_nodes = w->overlay->nodes;
    bool need_hard = fail_oom || w->overlay->failed || dropped_nodes > LEAN_WAVE_OVERLAY_SOFT_CAP;
    tc_terms_overlay_reset(w->overlay);
    if (need_hard) lean_release_scratch(wk);
    else lean_reset_wave_scratch(wk, false);
    if (fail_oom) w->initialized = false;

    /* Commit validated prefix [0 .. fail_idx - 1] cleanly into master. */
    for (size_t i = 0u; i < fail_idx; ++i) {
        const LeanWaveItem *item = &drv->items[i];
        LeanStagedResult *st = &drv->staged[i];
        if (!lean_reserve(master, (void **)&h->roots, &h->capacity, h->size + 1u, sizeof(*h->roots))) {
            fail_idx = i;
            fail_roots = true;
            fail_mismatch = false;
            fail_oom = false;
            fail_int = false;
            break;
        }
        LeanDecl *entry = &master->decls[item->decl_idx];
        if (item->is_inductive) {
            if (item->ind_block.constructors &&
                !lser_apply_ctors(master, item->decl_idx + item->ind_block.families,
                                  item->ind_block.constructors, &st->ctor_levels)) {
                fail_idx = i;
                fail_roots = true;
                fail_mismatch = false;
                fail_oom = false;
                fail_int = false;
                break;
            }
            for (uint32_t j = 0; j < item->ind_block.families; ++j)
                master->decls[item->decl_idx + j].hidden = st->hidden_fam;
            for (uint32_t j = item->ind_block.families; j < item->decl_count; ++j)
                master->decls[item->decl_idx + j].hidden = st->hidden;
        } else {
            entry->hidden = st->hidden;
        }
        h->roots[h->size++] = item->attempted;
        ++master->checked;
        master->work += st->work;
        master->proofs += st->proofs;
        if (drv->stats) {
            if (st->work > drv->stats->max_work) {
                drv->stats->max_work = st->work;
                drv->stats->max_work_line = item->line;
                drv->stats->max_work_name = item->attempted;
            }
            if (st->proofs > drv->stats->max_proofs) {
                drv->stats->max_proofs = st->proofs;
                drv->stats->max_proofs_line = item->line;
            }
        }
        if (h->checking) {
            if (entry->kind == LD_OPAQUE || (entry->kind == LD_THM &&
                (!master->version->reveals_theorems || !item->mentioned)))
                entry->value = 0;
        }
        if (master->graph.history) {
            master->graph.history->active = false;
            master->graph.history->reusable = false;
        }
        ++drv->epoch.content;
    }

    if (drv->stats) {
        clock_gettime(CLOCK_MONOTONIC, &t1);
        ++drv->stats->region_batches;
        drv->stats->region_items += fail_idx;
        ++drv->stats->region_resets;
        drv->stats->region_nodes_dropped += dropped_nodes;
        if (dropped_nodes > drv->stats->region_peak_nodes)
            drv->stats->region_peak_nodes = dropped_nodes;
        int64_t du = (int64_t)(t1.tv_sec - t0.tv_sec) * INT64_C(1000000) +
                     (int64_t)(t1.tv_nsec - t0.tv_nsec) / INT64_C(1000);
        if (du > 0) drv->stats->region_wall_us += (uint64_t)du;
    }

    if (fail_idx == n) {
        free_wave_items(drv, n);
        master->line = saved_line;
        if (h->per_declaration) master->remaining = h->budget;
        return true;
    }

    const LeanWaveItem *failed = &drv->items[fail_idx];
    if (attempted_out) *attempted_out = failed->attempted;
    if (master->count > failed->decl_idx)
        lean_restore(master, failed->decl_idx, drv->wave_base_quot);

    if (fail_roots) {
        master->line = failed->line;
        free_wave_items(drv, n);
        return false;
    }
    if (fail_int) {
        master->line = failed->line;
        free_wave_items(drv, n);
        lean_fail(master, LEAN_RESOURCE, "interrupted");
        return false;
    }
    if (fail_oom) {
        master->line = failed->line;
        free_wave_items(drv, n);
        lean_fail(master, LEAN_RESOURCE, "memory");
        return false;
    }

    /* Replay the single earliest failing declaration on master for exact
     * diagnostics and --explain comparison_heads. */
    bool r_ok = failed->is_inductive
        ? drv->serial_block(drv->stream_ctx, &failed->ind_block,
                            failed->line, failed->attempted, failed->remaining)
        : drv->serial_admit(drv->stream_ctx, &failed->decl, failed->mentioned,
                            failed->line, failed->attempted, failed->remaining);
    if (r_ok && master->status == LEAN_ACCEPT && fail_mismatch) {
        ++drv->epoch.content;
        for (size_t i = fail_idx + 1u; i < n; ++i) {
            const LeanWaveItem *it = &drv->items[i];
            bool sok = it->is_inductive
                ? drv->serial_block(drv->stream_ctx, &it->ind_block,
                                    it->line, it->attempted, it->remaining)
                : drv->serial_admit(drv->stream_ctx, &it->decl, it->mentioned,
                                    it->line, it->attempted, it->remaining);
            if (!sok) {
                master->line = it->line;
                if (attempted_out) *attempted_out = it->attempted;
                free_wave_items(drv, n);
                return false;
            }
            ++drv->epoch.content;
        }
        free_wave_items(drv, n);
        master->line = saved_line;
        if (h->per_declaration) master->remaining = h->budget;
        return true;
    }
    master->line = failed->line;
    free_wave_items(drv, n);
    if (master->status == LEAN_ACCEPT)
        lean_fail(master, LEAN_FAULT, "region replay mismatch");
    return false;
}

/* Count the team that was actually available to a wave. A session
 * can run on the caller alone when a worker stack was unavailable. */
static void record_wave(LeanReadStats *stats, size_t items, size_t workers, bool fallback) {
    if (workers > stats->wave_workers) stats->wave_workers = workers;
    if (fallback) ++stats->waves_fallback;
    if (workers > 1u) {
        ++stats->waves_par;
        stats->items_par += items;
    } else {
        ++stats->waves_serial;
        stats->items_serial += items;
    }
}

bool lean_wave_flush(LeanWaveDriver *drv, LeanTerm *attempted_out) {
    if (!drv || !drv->count) return true;
    size_t n = drv->count;
    drv->count = 0u;

    LeanHistory *h = drv->history;
    LeanKernel *master = &h->kernel;
    size_t saved_line = master->line;

    if (drv->single_region)
        return flush_single_region(drv, n, saved_line, attempted_out);

    /* Tiny waves run directly on master (keeps master's positive history warm
     * and avoids worker wakeup/overlay sync overhead for 1..3 items). */
    if (n < LEAN_WAVE_PAR_MIN || !ensure_session(drv)) {
        if (drv->stats) record_wave(drv->stats, n, 1u, n >= LEAN_WAVE_PAR_MIN);
        return flush_serially(drv, n, saved_line, attempted_out);
    }

    ++drv->wave_id;
    drv->serial_failed_on_master = false;
    struct timespec t0 = {0}, t1 = {0};
    if (drv->stats) clock_gettime(CLOCK_MONOTONIC, &t0);
    CettaMamPrefixStats wstats;
    CettaMamPrefixReport rep = cetta_mam_prefix_session_run(drv->session, n, &wstats);
    if (drv->stats) {
        clock_gettime(CLOCK_MONOTONIC, &t1);
        record_wave(drv->stats, n, wstats.actual_threads, wstats.used_serial_fallback);
        int64_t du = (int64_t)(t1.tv_sec - t0.tv_sec) * INT64_C(1000000) +
                     (int64_t)(t1.tv_nsec - t0.tv_nsec) / INT64_C(1000);
        if (wstats.actual_threads > 1u && du > 0) drv->stats->wave_wall_us += (uint64_t)du;
    }
    if (rep.status == CETTA_MAM_PREFIX_OK) {
        free_wave_items(drv, n);
        master->line = saved_line;
        if (h->per_declaration) master->remaining = h->budget;
        return true;
    }

    size_t fail_idx = rep.item_index < n ? rep.item_index : 0u;
    const LeanWaveItem *failed = &drv->items[fail_idx];
    if (attempted_out) *attempted_out = failed->attempted;

    /* Roll back all tentative declarations from the earliest failing index onward. */
    if (master->count > failed->decl_idx)
        lean_restore(master, failed->decl_idx, drv->wave_base_quot);

    if (drv->serial_failed_on_master) {
        master->line = failed->line;
        free_wave_items(drv, n);
        return false;
    }

    if (rep.status == CETTA_MAM_PREFIX_INTERRUPTED) {
        master->line = failed->line;
        free_wave_items(drv, n);
        lean_fail(master, LEAN_RESOURCE, "interrupted");
        return false;
    }
    if (rep.status == CETTA_MAM_PREFIX_NO_MEMORY) {
        master->line = failed->line;
        free_wave_items(drv, n);
        lean_fail(master, LEAN_RESOURCE, "memory");
        return false;
    }

    bool r_ok = failed->is_inductive
        ? drv->serial_block(drv->stream_ctx, &failed->ind_block,
                            failed->line, failed->attempted, failed->remaining)
        : drv->serial_admit(drv->stream_ctx, &failed->decl, failed->mentioned,
                            failed->line, failed->attempted, failed->remaining);
    if (r_ok && master->status == LEAN_ACCEPT && drv->staged[fail_idx].mismatch) {
        ++drv->epoch.content;
        for (size_t i = fail_idx + 1u; i < n; ++i) {
            const LeanWaveItem *it = &drv->items[i];
            bool sok = it->is_inductive
                ? drv->serial_block(drv->stream_ctx, &it->ind_block,
                                    it->line, it->attempted, it->remaining)
                : drv->serial_admit(drv->stream_ctx, &it->decl, it->mentioned,
                                    it->line, it->attempted, it->remaining);
            if (!sok) {
                master->line = it->line;
                if (attempted_out) *attempted_out = it->attempted;
                free_wave_items(drv, n);
                return false;
            }
            ++drv->epoch.content;
        }
        free_wave_items(drv, n);
        master->line = saved_line;
        if (h->per_declaration) master->remaining = h->budget;
        return true;
    }
    master->line = failed->line;
    free_wave_items(drv, n);
    if (master->status == LEAN_ACCEPT) {
        lean_fail(master, LEAN_FAULT, "parallel replay mismatch");
    }
    return false;
}

bool lean_wave_try_queue(LeanWaveDriver *drv, const LeanDecl *decl, bool mentioned,
                         size_t line, LeanTerm attempted, uint64_t remaining,
                         LeanTerm *attempted_out, bool *out_ok) {
    *out_ok = true;
    if (!drv || !decl) return false;
    LeanHistory *h = drv->history;
    LeanKernel *master = &h->kernel;

    bool kind_ok = (decl->kind == LD_THM || decl->kind == LD_OPAQUE ||
                    decl->kind == LD_AXIOM ||
                    (decl->kind == LD_DEF && !lean_may_recognize_def(master, decl)));
    if (!kind_ok || master->doubt) {
        if (drv->stats) ++drv->stats->wave_barriers;
        if (drv->count > 0u && !lean_wave_flush(drv, attempted_out)) {
            *out_ok = false;
            return true;
        }
        return false;
    }

    /* Screen duplicates, reserved quotient names, and closedness of any terms
     * visible to later items in the wave (type for all kinds; value for defs
     * and Lean-3 transparent theorems). Workers still check full closedness of
     * every declaration's value in parallel inside lean_check_value_decl. */
    bool check_value_now = decl->kind == LD_DEF ||
                           (decl->kind == LD_THM && master->version->reveals_theorems);
    bool pre_ok = !lean_find(master, decl->name) &&
                  !lean_quotient_name(master, decl->name) &&
                  syntax_closed_and_scoped(master, decl->params, decl->type) &&
                  (!check_value_now ||
                   syntax_closed_and_scoped(master, decl->params, decl->value));
    if (!pre_ok || master->status != LEAN_ACCEPT) {
        if (master->status == LEAN_RESOURCE) {
            /* Preserve OOM after rolling back any open tentative wave. */
            if (drv->count > 0u) {
                lean_restore(master, drv->wave_base_count, drv->wave_base_quot);
                drv->count = 0u;
            }
            *out_ok = false;
            return true;
        }
        if (drv->count > 0u && !lean_wave_flush(drv, attempted_out)) {
            *out_ok = false;
            return true;
        }
        return false;
    }

    if (drv->count == 0u) {
        drv->wave_base_count = master->count;
        drv->wave_base_checked = master->checked;
        drv->wave_base_quot = master->quot_seen;
    }

    size_t decl_idx = master->count;
    master->hidden = true;
    if (!lean_install(master, decl)) {
        if (drv->count > 0u) {
            lean_restore(master, drv->wave_base_count, drv->wave_base_quot);
            drv->count = 0u;
        }
        *out_ok = false;
        return true;
    }

    size_t s_idx = drv->count++;
    drv->items[s_idx] = (LeanWaveItem){
        .decl = master->decls[decl_idx],
        .decl_idx = decl_idx,
        .decl_count = 1u,
        .checked_idx = drv->wave_base_checked + s_idx,
        .is_inductive = false,
        .mentioned = mentioned,
        .line = line,
        .attempted = attempted,
        .remaining = remaining
    };

    /* Flush when wave hits batch cap or term store reaches collection threshold
     * with a healthy batch size (bounding peak memory cleanly). */
    if (drv->count >= drv->max_wave ||
        (drv->count >= 128u && tc_terms_live(master->terms) >= h->collect_at)) {
        *out_ok = lean_wave_flush(drv, attempted_out);
    }
    return true;
}

bool lean_wave_try_queue_inductive(LeanWaveDriver *drv, const LeanBlock *block,
                                   size_t line, LeanTerm attempted, uint64_t remaining,
                                   LeanTerm *attempted_out, bool *out_ok) {
    *out_ok = true;
    if (!drv || !block || !block->decls || !block->size) return false;
    LeanHistory *h = drv->history;
    LeanKernel *master = &h->kernel;
    bool eligible = !master->doubt && !master->retain_equations && !master->trace &&
                    master->version->declares_features &&
                    block->families >= 1u && block->recursors == block->families &&
                    block->families <= block->size &&
                    block->constructors <= block->size - block->families &&
                    block->recursors == block->size - block->families - block->constructors &&
                    block->decls[0].kind == LD_FAMILY &&
                    width(master, block->decls[0].members) == block->families;
    if (eligible) {
        uint32_t cnt_fam = 0, cnt_ctor = 0, cnt_rec = 0;
        for (uint32_t i = 0; i < block->size && eligible; ++i) {
            const LeanDecl *d = &block->decls[i];
            if (d->kind == LD_FAMILY) ++cnt_fam;
            else if (d->kind == LD_CTOR) ++cnt_ctor;
            else if (d->kind == LD_REC) ++cnt_rec;
            else { eligible = false; break; }
            if (!d->name || lean_find(master, d->name) || lean_quotient_name(master, d->name)) {
                eligible = false; break;
            }
            if (is_builtin_ind_name(master, d->name)) {
                eligible = false; break;
            }
            if (d->kind == LD_FAMILY && d->nested != 0) {
                eligible = false; break;
            }
            for (uint32_t j = 0; j < i && eligible; ++j)
                if (block->decls[j].name == d->name) eligible = false;
            if (eligible && !syntax_closed_and_scoped(master, d->params, d->type))
                eligible = false;
            for (uint32_t r = 0; r < d->rule_count && eligible; ++r)
                if (!syntax_closed_and_scoped(master, d->params, d->rules[r].value))
                    eligible = false;
        }
        if (eligible && (cnt_fam != block->families || cnt_ctor != block->constructors ||
                         cnt_rec != block->recursors))
            eligible = false;
    }
    LeanDecl *ordered = NULL;
    CettaMamOrder order = {0};
    bool order_started = false;
    uint32_t ocount = 0;
    if (eligible && master->status == LEAN_ACCEPT) {
        ordered = (LeanDecl *)calloc(block->size, sizeof(*ordered));
        if (!ordered || !cetta_mam_order_begin(&order, block->size))
            eligible = false;
        else
            order_started = true;
    }
    LeanTerm shared_level = 0;
    if (eligible && ordered && order_started) {
        LeanTerm members = block->decls[0].members;
        LeanTerm fam_params = block->decls[0].params;
        uint32_t fam_num_params = block->decls[0].num_params;
        /* Families in members order */
        for (uint32_t i = 0; i < block->families && eligible; ++i) {
            LeanTerm fname = part(master, members, i);
            uint32_t found = block->size;
            for (uint32_t k = 0; k < block->size; ++k) {
                if (block->decls[k].kind == LD_FAMILY && block->decls[k].name == fname) {
                    found = k; break;
                }
            }
            if (found >= block->size || !cetta_mam_order_take(&order, found)) {
                eligible = false; break;
            }
            const LeanDecl *fd = &block->decls[found];
            LeanTerm lv = 0;
            if (fd->members != members || fd->params != fam_params || fd->num_params != fam_num_params) {
                eligible = false; break;
            }
            if (!syntactic_family_level(master, fd, &lv)) { eligible = false; break; }
            if (i == 0) shared_level = lv;
            else if (lv != shared_level) { eligible = false; break; }
            ordered[ocount] = *fd;
            ordered[ocount].level = lv;
            ++ocount;
        }
        /* Constructors in per-family ctors order */
        uint32_t total_ctors = 0;
        for (uint32_t i = 0; i < block->families && eligible; ++i) {
            LeanTerm ctors = ordered[i].ctors;
            uint32_t nc = width(master, ctors);
            if (nc > block->constructors - total_ctors) { eligible = false; break; }
            total_ctors += nc;
            for (uint32_t j = 0; j < nc && eligible; ++j) {
                LeanTerm cname = part(master, ctors, j);
                uint32_t found = block->size;
                for (uint32_t k = 0; k < block->size; ++k) {
                    if (block->decls[k].kind == LD_CTOR && block->decls[k].name == cname) {
                        found = k; break;
                    }
                }
                if (found >= block->size || ocount >= block->size ||
                    !cetta_mam_order_take(&order, found)) {
                    eligible = false; break;
                }
                const LeanDecl *cd = &block->decls[found];
                if (cd->family != ordered[i].name || cd->ordinal != j ||
                    cd->params != fam_params || cd->num_params != fam_num_params) {
                    eligible = false; break;
                }
                ordered[ocount++] = *cd;
            }
        }
        if (eligible && total_ctors != block->constructors) eligible = false;
        /* Recursors in members order */
        for (uint32_t i = 0; i < block->families && eligible; ++i) {
            LeanTerm fname = ordered[i].name;
            LeanTerm rname = lean_suffix(master, fname, "rec");
            if (!rname) { eligible = false; break; }
            uint32_t found = block->size;
            for (uint32_t k = 0; k < block->size; ++k) {
                if (block->decls[k].kind == LD_REC && block->decls[k].name == rname) {
                    found = k; break;
                }
            }
            if (found >= block->size || ocount >= block->size ||
                !cetta_mam_order_take(&order, found)) {
                eligible = false; break;
            }
            const LeanDecl *rd = &block->decls[found];
            if (rd->members != members || rd->num_params != fam_num_params ||
                rd->indices != ordered[i].indices || rd->motives != block->families ||
                rd->minors != block->constructors) {
                eligible = false; break;
            }
            ordered[ocount] = *rd;
            ordered[ocount].family = fname;
            ++ocount;
        }
        /* Confirm complete permutation via shared cetta_mam_order_finish */
        bool complete = cetta_mam_order_finish(&order);
        order_started = false;
        if (eligible && (!complete || ocount != block->size)) eligible = false;
        /* Compute syntactic field_uses only after complete permutation succeeds */
        for (uint32_t c = 0; c < block->constructors && eligible; ++c) {
            LeanDecl *cd = &ordered[block->families + c];
            LeanTerm fuses = 0;
            if (!syntactic_ctor_field_uses(master, cd, &fuses)) {
                eligible = false; break;
            }
            cd->field_uses = fuses;
            cd->field_levels = cd->fields == 0 ? master->nil : 0;
        }
    }
    if (order_started) (void)cetta_mam_order_finish(&order);
    if (!eligible || master->status != LEAN_ACCEPT || master->terms->failed) {
        free(ordered);
        if (master->status == LEAN_RESOURCE || master->terms->failed) {
            if (drv->count > 0u) {
                lean_restore(master, drv->wave_base_count, drv->wave_base_quot);
                free_wave_items(drv, drv->count);
                drv->count = 0u;
            }
            *out_ok = false;
            return true;
        }
        if (drv->stats) ++drv->stats->wave_barriers;
        if (drv->count > 0u && !lean_wave_flush(drv, attempted_out)) {
            *out_ok = false;
            return true;
        }
        return false;
    }
    LeanDecl *saved = (LeanDecl *)calloc(block->size, sizeof(*saved));
    bool copy_ok = saved != NULL;
    for (uint32_t i = 0; copy_ok && i < block->size; ++i) {
        saved[i] = block->decls[i];
        if (saved[i].rule_count) {
            size_t nb = saved[i].rule_count * sizeof(*saved[i].rules);
            saved[i].rules = (LeanEquation *)malloc(nb);
            if (!saved[i].rules) copy_ok = false;
            else memcpy(saved[i].rules, block->decls[i].rules, nb);
        } else saved[i].rules = NULL;
    }
    if (!copy_ok) {
        if (saved) {
            for (uint32_t i = 0; i < block->size; ++i) free(saved[i].rules);
            free(saved);
        }
        free(ordered);
        if (drv->count > 0u && !lean_wave_flush(drv, attempted_out)) {
            *out_ok = false;
            return true;
        }
        return false;
    }
    if (drv->count == 0u) {
        drv->wave_base_count = master->count;
        drv->wave_base_checked = master->checked;
        drv->wave_base_quot = master->quot_seen;
    }
    size_t decl_idx = master->count;
    for (uint32_t i = 0; i < ocount; ++i) {
        master->hidden = true;
        if (!lean_install(master, &ordered[i])) {
            for (uint32_t j = 0; j < block->size; ++j) free(saved[j].rules);
            free(saved);
            free(ordered);
            lean_restore(master, drv->wave_base_count, drv->wave_base_quot);
            free_wave_items(drv, drv->count);
            drv->count = 0u;
            *out_ok = false;
            return true;
        }
    }
    free(ordered);
    LeanBlock saved_blk = *block;
    saved_blk.decls = saved;
    size_t idx = drv->count++;
    drv->items[idx] = (LeanWaveItem){
        .decl = master->decls[decl_idx],
        .ind_block = saved_blk,
        .decl_idx = decl_idx,
        .decl_count = ocount,
        .checked_idx = drv->wave_base_checked + idx,
        .is_inductive = true,
        .mentioned = false,
        .line = line,
        .attempted = attempted,
        .remaining = remaining
    };
    if (drv->count >= drv->max_wave ||
        (drv->count >= 128u && tc_terms_live(master->terms) >= h->collect_at)) {
        *out_ok = lean_wave_flush(drv, attempted_out);
    }
    return true;
}
