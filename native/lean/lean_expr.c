/* Operations on shared Lean syntax. All movement under term binders goes
 * through CeTTa's scoped substitution. Universe substitution only changes
 * level parameters, so it commutes with opening a body. */
#include "lean_kernel.h"
#include "native/tcalc/tcalc_records.h"
#include "native/mam/cetta_mam_prefix_wave.h"
#include "deep_call.h"
#include "eval.h"
#include "runtime_names.h"
#include <string.h>

/* A compiler may append the build revision to the release. Match the
 * entire version. In particular 4.37.10 is not a spelling of 4.37.1. */
static bool build_of(const char *release, const char *tag) {
    size_t n = strlen(tag);
    if (strncmp(release, tag, n)) return false;
    release += n;
    if (!*release) return true;
    const char suffix[] = ", commit ";
    if (strncmp(release, suffix, sizeof suffix - 1)) return false;
    release += sizeof suffix - 1;
    return strlen(release) == 40 && strspn(release, "0123456789abcdefABCDEF") == 40;
}

const LeanVersion *lean_export_version(const char *format, const char *release) {
    static const LeanVersion historical = {
        .format="3.1.0", .reveals_theorems=true, .evaluates_proof_major=true,
        .record_elimination=LEAN_RECORD_DATA_OR_LARGE
    };
    static const LeanVersion intermediate = {
        .format="3.1.0", .reveals_theorems=true, .record_elimination=LEAN_RECORD_LARGE
    };
    static const LeanVersion declared = {
        .format="3.2.0", .declares_features=true, .quotient_is_data=true, .has_byte_arrays=true,
        .record_elimination=LEAN_RECORD_DECLARED, .extended_eta=true
    };
    if (!format) return NULL;
    if (!strcmp(format, declared.format)) return &declared;
    if (strcmp(format, historical.format)) return NULL;
    /* Old writers can omit the compiler or supply a free-form label.
     * Format 3.2 and complete feature records settle the new language
     * independently of who wrote the document. */
    if (release && !strncmp(release, "4.37.", 5))
        return build_of(release, "4.37.0-rc1") || build_of(release, "4.37.0") ||
               build_of(release, "4.37.1") ? &intermediate : NULL;
    if (release && !strncmp(release, "4.38.", 5))
        return build_of(release, "4.38.0-rc1") || build_of(release, "4.38.0-rc2") ||
               build_of(release, "4.38.0") ? &declared : NULL;
    return &historical;
}

const LeanVersion *lean_version(const char *format) {
    return lean_export_version(format, NULL);
}

/* A term that found no room is not a wrong one. Once memory is short, nothing is refused as wrong any more. */
bool lean_fail(LeanKernel *k, LeanVerdict status, const char *reason) {
    if (k->status == LEAN_ACCEPT) {
        if (status == LEAN_REFUSE && tc_memory_short()) {
            status = LEAN_RESOURCE;
            reason = "memory";
        }
        k->status = status;
        k->reason = reason;
    }
    return false;
}

bool lean_give_up(LeanKernel *k, LeanLimit limit, const char *reason) {
    if (k->status == LEAN_ACCEPT) k->limit = limit;
    return lean_fail(k, LEAN_RESOURCE, reason);
}

void lean_set_stack_limits(LeanKernel *k, uintptr_t anchor, size_t total_bytes) {
    if (!total_bytes) {
        CettaEvalCStackBoundary stack;
        eval_c_stack_boundary_capture(&stack);
        k->stack_anchor = stack.anchor;
        total_bytes = stack.budget_bytes;
        size_t hop_margin = total_bytes >> 3;
        if (hop_margin < 262144u) hop_margin = 262144u;
        k->stack_hard = total_bytes;
        k->stack_budget = total_bytes > hop_margin ? total_bytes - hop_margin : total_bytes / 2u;
        return;
    }
    k->stack_anchor = anchor;
    size_t hard_margin = total_bytes >> 4;
    if (hard_margin < 262144u) hard_margin = 262144u;
    size_t soft_margin = total_bytes >> 3;
    if (soft_margin < 524288u) soft_margin = 524288u;
    k->stack_hard = total_bytes > hard_margin ? total_bytes - hard_margin : total_bytes / 2u;
    k->stack_budget = total_bytes > soft_margin ? total_bytes - soft_margin : k->stack_hard / 2u;
}

typedef struct {
    LeanKernel *k;
    void (*fn)(void *);
    void *arg;
    CettaNameContext names;
    CettaDeepCall *outer_call;
    const void *wave_cancel;
} LeanStackHop;

static bool lean_hop_poll(void *ctx) {
    const LeanStackHop *h = (const LeanStackHop *)ctx;
    if (h->wave_cancel && cetta_mam_prefix_cancelled((const CettaMamPrefixCancel *)h->wave_cancel))
        return true;
    return h->outer_call ? cetta_deep_call_interrupted(h->outer_call) : eval_native_interrupted();
}

static void lean_hop_run(CettaDeepCall *call) {
    LeanStackHop *h = (LeanStackHop *)call->context;
    LeanKernel *k = h->k;
    CettaNameContext prev_names = cetta_name_context_current();
    cetta_name_context_install(&h->names);
    uintptr_t prev_anchor = k->stack_anchor;
    size_t prev_budget = k->stack_budget;
    size_t prev_hard = k->stack_hard;
    CettaDeepCall *prev_call = k->call;
    k->call = call;
    lean_set_stack_limits(k, (uintptr_t)__builtin_frame_address(0), cetta_deep_call_stack());
    h->fn(h->arg);
    k->call = prev_call;
    k->stack_anchor = prev_anchor;
    k->stack_budget = prev_budget;
    k->stack_hard = prev_hard;
    cetta_name_context_install(&prev_names);
}

bool lean_stack_hop(LeanKernel *k, void (*fn)(void *), void *arg) {
    LeanStackHop hop = {
        k, fn, arg, cetta_name_context_current(), k->call, k->wave_cancel
    };
    CettaDeepCall call = {.run = lean_hop_run, .context = &hop};
    if (!cetta_deep_call_chain_ex(&call, lean_hop_poll, &hop)) {
        lean_give_up(k, LEAN_TOO_LARGE, "memory");
        return false;
    }
    return true;
}

bool lean_tick_slow(LeanKernel *k, uintptr_t here, bool ticked) {
    if (k->status != LEAN_ACCEPT) return false;
    size_t depth = here < k->stack_anchor ? k->stack_anchor - here : here - k->stack_anchor;
    if (k->stack_hard && depth > k->stack_hard) return lean_give_up(k, LEAN_TOO_LARGE, "memory");
    if (ticked) {
        if (!(k->work & 4095u)) {
            if (__builtin_expect(k->wave_cancel != NULL, 0) && lean_wave_cancelled(k)) {
                k->wave_aborted = true;
                return lean_fail(k, LEAN_RESOURCE, "interrupted");
            }
            if (k->call ? cetta_deep_call_interrupted(k->call) : eval_native_interrupted())
                return lean_fail(k, LEAN_RESOURCE, "interrupted");
        }
        return true;
    }
    return lean_give_up(k, LEAN_SPENT, "work");
}

bool lean_reserve(LeanKernel *k, void **data, size_t *cap, size_t size, size_t bytes) {
    if (size <= *cap) {
        *data = tc_moved(*data, size, *cap, bytes);
        return true;
    }
    size_t n = *cap ? *cap * 2 : 16;
    if (n < size) n = size;
    if (n > UINT32_MAX || n > SIZE_MAX / bytes)
        return lean_fail(k, LEAN_RESOURCE, "table size");
    void *p = realloc(*data, n * bytes);
    if (!p) return lean_fail(k, LEAN_RESOURCE, "allocation");
    *cap = n;
    *data = p;
    return true;
}

bool lean_put_grow(LeanKernel *k, TcTermMemo *map, uint64_t key, uint32_t value) {
    return tc_memo_put(map, key, value) || lean_fail(k, LEAN_RESOURCE, "memo table");
}

LeanTerm lean_suffix(LeanKernel *k, LeanTerm base, const char *s) {
    return LEAN_NODE(k, L_NAME, base, tc_string(k->terms, s, strlen(s)));
}

LeanTerm lean_name(LeanKernel *k, const char *s) {
    LeanTerm name = k->anonymous;
    while (*s) {
        size_t n = strcspn(s, ".");
        name = LEAN_NODE(k, L_NAME, name, tc_string(k->terms, s, n));
        s += n;
        if (*s) ++s;
    }
    return name;
}

bool lean_init(LeanKernel *k, const CettaLeanCliOpts *opts) {
    return lean_init_shared(k, opts, NULL);
}

bool lean_init_shared(LeanKernel *k, const CettaLeanCliOpts *opts, TcTerms *terms) {
    static const char *const labels[L_TAGS] = {
        [L_SORT]="lean:sort", [L_CONST]="lean:const", [L_APP]="lean:app",
        [L_LAM]="lean:lam", [L_PI]="lean:pi", [L_LET]="lean:let",
        [L_PROJ]="lean:proj", [L_NAT]="lean:natVal", [L_STRING]="lean:strVal",
        [L_BYTES]="lean:byteArrayVal",
        [L_ZERO]="lean:zero", [L_SUCC]="lean:succ", [L_MAX]="lean:max",
        [L_IMAX]="lean:imax", [L_PARAM]="lean:param", [L_NAME]="lean:str",
        [L_NUMBER]="lean:num", [L_SCOPE]="lean:context"
    };
    *k = (LeanKernel){.policy = opts->profile,
        .remaining = opts->max_steps, .attempt = LEAN_ATTEMPT,
        .default_work = opts->per_declaration && opts->max_steps == CETTA_LEAN_DECLARATION_WORK};
    lean_set_stack_limits(k, 0, 0);
    k->version = lean_version("3.1.0");
    tc_memory_reserve();
    k->borrowed_terms = terms != NULL;
    k->terms = terms ? terms : tc_terms_new();
    if (k->terms && !terms) (void)tc_terms_enable_inline_small(k->terms);
    if (!k->terms || !(k->binder = tc_binder_new(k->terms)))
        return lean_fail(k, LEAN_RESOURCE, "term store");
    for (unsigned i = 1; i < L_TAGS; ++i) {
        k->tags[i] = i == L_VAR ? tc_binding(k->terms, TC_BINDER_INDEX)
                                : tc_string(k->terms, labels[i], strlen(labels[i]));
        if (!k->tags[i]) return lean_fail(k, LEAN_RESOURCE, "syntax");
    }
    k->kinds = tc_terms_extent(k->terms);
    /* A fresh pool normally gives the syntax labels their enumeration
     * numbers. A shared pool may already own labels in another order.
     * Check the complete correspondence before using it. */
    bool direct = true;
    for (unsigned i = 1; i < L_TAGS; ++i)
        if (k->tags[i] != i) { direct = false; break; }
    if (!direct) {
        k->kind = calloc(k->kinds, sizeof *k->kind);
        if (!k->kind) return lean_fail(k, LEAN_RESOURCE, "syntax");
        for (unsigned i = 1; i < L_TAGS; ++i) k->kind[k->tags[i]] = (LeanTag)i;
    }
    k->anonymous = tc_symbol(k->terms, "lean:anonymous", 14);
    {
        static const char *const common_u[6] = {"u_1", "u_2", "u_3", "u", "v", "u_4"};
        for (unsigned i = 0; i < 6; ++i) k->tracked_params[i] = lean_name(k, common_u[i]);
        tc_terms_track_param_head(k->terms, k->tags[L_PARAM], k->tracked_params, 6);
    }
    k->nil = lean_vector(k, NULL, 0);
    k->zero = LEAN_TUPLE(k, k->tags[L_ZERO]);
    k->prop = sort(k, k->zero);
    k->nat = lean_name(k, "Nat");
    k->nat_zero = lean_name(k, "Nat.zero");
    k->nat_succ = lean_name(k, "Nat.succ");
    k->boolean = lean_name(k, "Bool");
    k->yes = lean_name(k, "Bool.true");
    k->no = lean_name(k, "Bool.false");
    k->string = lean_name(k, "String");
    k->string_of_list = lean_name(k, "String.ofList");
    k->character = lean_name(k, "Char");
    k->char_of_nat = lean_name(k, "Char.ofNat");
    k->list = lean_name(k, "List");
    k->cons = lean_name(k, "List.cons");
    k->nil_ctor = lean_name(k, "List.nil");
    k->byte_array = lean_name(k, "ByteArray");
    k->byte_size = lean_name(k, "ByteArray.size");
    k->byte_get = lean_name(k, "ByteArray.getAsNat!");
    k->byte = lean_name(k, "UInt8");
    k->byte_of_nat = lean_name(k, "UInt8.ofNat");
    k->array_of_list = lean_name(k, "Array.mk");
    k->eq = lean_name(k, "Eq");
    k->quot[0] = lean_name(k, "Quot");
    k->quot[1] = lean_name(k, "Quot.mk");
    k->quot[2] = lean_name(k, "Quot.lift");
    k->quot[3] = lean_name(k, "Quot.ind");
    k->parameters = k->nil;
    k->param_mask_for = 0;
    return k->status == LEAN_ACCEPT;
}

/* A large proof can be followed by thousands of small declarations. */
static inline bool table_underused(size_t used, size_t capacity) {
    return capacity > 64 && used < capacity / 8;
}

static void clear(TcTermMemo *memo) {
    if (table_underused(memo->used, memo->capacity)) {
        free(memo->slots);
        *memo = (TcTermMemo){0};
        return;
    }
    if (memo->used) memset(memo->slots, 0, sizeof(*memo->slots) * memo->capacity);
    memo->used = 0;
}

static void clear_triple(TcTripleMemo *memo) {
    if (table_underused(memo->used, memo->capacity)) {
        free(memo->slots);
        *memo = (TcTripleMemo){0};
        return;
    }
    if (memo->used) memset(memo->slots, 0, sizeof(*memo->slots) * memo->capacity);
    memo->used = 0;
}

/* Each graph belongs to exactly one universe parameter vector. An
 * inactive graph owns its arrays and IDs, but contributes no roots to
 * a collection. It can return only across a continuous run of ordinary
 * successful admissions in the same immutable prefix. */
enum { PAUSED_GRAPHS = 16, HISTORY_LIMIT = 4194304 };
struct LeanPausedGraphs {
    const LeanKernel *owner;
    unsigned next;
    bool valid[PAUSED_GRAPHS];
    LeanGraph row[PAUSED_GRAPHS];
};

static void release_paused(LeanKernel *k) {
    struct LeanPausedGraphs *p = k->paused;
    if (p && p->owner == k) {
        for (unsigned i = 0; i < PAUSED_GRAPHS; ++i) lean_graph_free(&p->row[i]);
        free(p);
    }
    k->paused = NULL;
}

static void reset_graph(LeanKernel *k, LeanTerm parameters) {
    lean_end_evaluation(k);
    k->parameters = parameters;
    /* Each universe vector can keep its own graph. Once a compact
     * graph is discarded, retire excess row storage on the same
     * low-use condition as its memo tables. A paused graph that can
     * still be resumed never reaches this point. */
    LeanGraph *g = &k->graph;
    if (g->support_only && !g->replay && g->history && g->history->owner == k &&
        table_underused(g->size, g->capacity)) {
        free(g->nodes);
        g->nodes = NULL;
        g->capacity = 0;
    }
    k->graph.size = k->graph.input_count = 0;
    k->graph.support_only = false;
    k->graph.place_admitted = false;
    k->graph.reads.count = k->graph.reads.used = 0;
    k->graph.formation = k->graph.witness = 0;
    if (k->graph.history) {
        free(k->graph.history->scopes.slots);
        k->graph.history->scopes = (CettaMamSpines){0};
        k->graph.history->active = false;
        k->graph.history->reusable = false;
        k->graph.history->before = 0;
    }
    if (!++k->graph.stamp) {
        free(k->graph.history);
        k->graph.history = NULL;
        ++k->graph.stamp;
    }
    clear(&k->graph.inferred);
    clear_triple(&k->graph.compared);
    clear_triple(&k->graph.blocked);
    clear_triple(&k->graph.unfinished);
    clear(&k->graph.weak);
    k->hidden = false;
    clear(&k->graph.head);
    clear(&k->graph.reusable);
    clear(&k->graph.unshifted);
    clear(&k->graph.place_closed);
}

void lean_reset_graph(LeanKernel *k, LeanTerm parameters) {
    reset_graph(k, parameters);
}

void lean_begin(LeanKernel *k, LeanTerm parameters) {
    struct LeanPausedGraphs *p = k->paused;
    if (p && p->owner == k) memset(p->valid, 0, sizeof p->valid);
    reset_graph(k, parameters);
}

/* A normal declaration may keep an earlier, successfully issued proof
 * graph under the very same parameter vector. An explicit work limit,
 * a receipt or a change to the observer starts a new graph. */
static bool can_follow(const LeanKernel *k, const LeanDecl *next) {
    return k->retain_history && k->document && k->group_products &&
        !k->retain_equations && !k->trace &&
        !k->graph.replay && !k->status && !k->doubt && !k->skipped_literals &&
        (next->kind == LD_DEF || next->kind == LD_THM || next->kind == LD_AXIOM || next->kind == LD_OPAQUE);
}

/* The reader may discard the payload of a checked theorem. Its type,
 * visibility and universe vector must agree. The body of a definition
 * remains available and immutable. */
static bool same_member(const LeanPositiveHistory *h, const LeanDecl *d) {
    return h->name == d->name && h->member_kind == d->kind && h->statement == d->type &&
        h->hidden == d->hidden && h->parameters == d->params &&
        (h->value == d->value || ((d->kind == LD_THM || d->kind == LD_OPAQUE) && !d->value));
}

static bool admissible_prefix(const LeanKernel *k, const LeanGraph *g, LeanTerm params) {
    const LeanPositiveHistory *h = g->history;
    return h && h->reusable && h->owner == k && h->terms == k->terms &&
        g->support_only == (k->support_only && !k->checking_equations) &&
        h->collection == k->terms->collections && h->version == k->version &&
        h->policy == k->policy && h->parameters == params &&
        h->declarations && h->declarations <= k->count && h->checked &&
        h->checked <= k->checked &&
        same_member(h, &k->decls[h->declarations-1]) &&
        (((g->witness || h->member_kind == LD_AXIOM) && g->formation) ||
         (k->verdict_only && g->place_admitted)) && g->size <= HISTORY_LIMIT &&
        g->input_count <= HISTORY_LIMIT && !g->replay;
}

/* Entry requires an admissible current prefix. If the vector is back,
 * check its saved declaration and the length of the intervening
 * history too. On a miss recycle a whole row. No graph points into
 * another, and a borrowed view never owns a paused graph. */
static bool change_parameters(LeanKernel *k, LeanTerm params, bool *retain) {
    LeanGraph *g = &k->graph;
    if (g->capacity > HISTORY_LIMIT || g->input_room > HISTORY_LIMIT) return false;
    struct LeanPausedGraphs *p = k->paused;
    if (!p) {
        p = calloc(1, sizeof *p);
        if (!p) return false;
        p->owner = k;
        k->paused = p;
    }
    if (p->owner != k) return false;
    bool found = false;
    unsigned slot = p->next;
    for (unsigned i = 0; i < PAUSED_GRAPHS; ++i) {
        if (!p->valid[i]) { slot = i; continue; }
        const LeanPositiveHistory *h = p->row[i].history;
        if (h->parameters == params) { slot = i; found = true; break; }
    }
    LeanGraph *saved = &p->row[slot];
    if (found && (!admissible_prefix(k, saved, params) ||
                  saved->history->declarations == k->count)) return false;
    if (!saved->history) {
        saved->history = calloc(1, sizeof *saved->history);
        if (!saved->history) return false;
    }
    lean_end_evaluation(k);
    LeanGraph swap = *saved;
    *saved = *g;
    *g = swap;
    p->valid[slot] = true;
    p->next = (slot+1) % PAUSED_GRAPHS;
    k->parameters = params;
    *retain = found;
    return true;
}

void lean_start_value(LeanKernel *k, const LeanDecl *next) {
    LeanGraph *g = &k->graph;
    bool eligible = can_follow(k, next);
    if (!g->history && eligible) g->history = calloc(1, sizeof *g->history);
    LeanPositiveHistory *h = g->history;
    bool current = eligible && admissible_prefix(k, g, k->parameters) &&
        (k->wave_worker ? (h->declarations <= k->count && h->checked <= k->checked)
                        : (h->declarations == k->count && h->checked == k->checked));
    bool retain = current && k->parameters == next->params;
    bool switched = current && !retain && change_parameters(k, next->params, &retain);
    if (!retain && !switched && eligible && k->paused && k->paused->owner == k) {
        /* Try resuming a paused graph for next->params even after an inductive block! */
        struct LeanPausedGraphs *p = k->paused;
        for (unsigned i = 0; i < PAUSED_GRAPHS; ++i) {
            if (!p->valid[i]) continue;
            LeanGraph *saved = &p->row[i];
            if (saved->history && saved->history->parameters == next->params &&
                admissible_prefix(k, saved, next->params)) {
                lean_end_evaluation(k);
                LeanGraph swap = *saved;
                *saved = *g;
                *g = swap;
                p->valid[i] = false;
                k->parameters = next->params;
                retain = true;
                break;
            }
        }
    }
    if (!retain && switched) reset_graph(k, next->params);
    else if (!retain && next->kind == LD_FAMILY && !k->status && !k->doubt && !k->skipped_literals &&
             k->retain_history && k->document && k->group_products &&
             !k->retain_equations && !k->trace && !k->graph.replay) {
        /* Save the current reusable graph into paused before checking the inductive block. */
        if (admissible_prefix(k, g, k->parameters)) {
            bool dummy = false;
            change_parameters(k, next->params, &dummy);
        }
        reset_graph(k, next->params);
    } else if (!retain) lean_begin(k, next->params);
    else {
        lean_end_evaluation(k);
        g->formation = g->witness = 0;
        g->place_admitted = false;
        clear_triple(&g->blocked);
        clear_triple(&g->unfinished);
        if (g->weak_dirty) { clear(&g->weak); g->weak_dirty = false; }
        k->hidden = false;
    }
    h = g->history;
    if (h && eligible) {
        /* Inductive admission and replay inspect individual premises.
         * Only a graph of ordinary declarations can erase their links. */
        g->support_only = k->support_only && !k->checking_equations;
        h->active = true;
        h->reusable = false;
        h->owner = k;
        h->terms = k->terms;
        h->version = k->version;
        h->policy = k->policy;
        h->parameters = next->params;
        h->collection = k->terms->collections;
        h->before = g->size;
        h->work_before = k->work;
    }
}

void lean_finish_value(LeanKernel *k, const LeanDecl *current) {
    LeanPositiveHistory *h = k->graph.history;
    if (h && h->active && can_follow(k, current) && k->count) {
        h->reusable = true;
        h->declarations = k->count;
        h->checked = k->checked + 1;
        h->name = k->decls[k->count-1].name;
        h->member_kind = k->decls[k->count-1].kind;
        h->hidden = k->decls[k->count-1].hidden;
        h->statement = k->decls[k->count-1].type;
        h->value = k->decls[k->count-1].value;
    }
    if (h) h->active = false;
}

void lean_graph_free(LeanGraph *g) {
    free(g->nodes);
    if (g->history) free(g->history->scopes.slots);
    free(g->history);
    free(g->inputs);
    free(g->inferred.slots);
    free(g->compared.slots);
    free(g->blocked.slots);
    free(g->unfinished.slots);
    free(g->weak.slots);
    free(g->head.slots);
    free(g->reusable.slots);
    free(g->unshifted.slots);
    free(g->place_closed.slots);
    free(g->reads.masks);
    free(g->reads.indices);
    *g = (LeanGraph){0};
}

static void clear_decl_cache(LeanKernel *k) {
    if (k->decl_cache) memset(k->decl_cache, 0, LEAN_DECL_CACHE * sizeof *k->decl_cache);
    k->decl_cache_gen = k->terms ? k->terms->collections : 0;
}

static void clear_wave_memo(TcTermMemo *memo) {
    if (!memo->slots) return;
    if (memo->capacity > 65536u) {
        free(memo->slots);
        *memo = (TcTermMemo){0};
        return;
    }
    if (memo->used) {
        memset(memo->slots, 0, sizeof(*memo->slots) * memo->capacity);
        memo->used = 0;
    }
}

/* Lightweight wave-boundary reset for worker kernels: clears overlay-dependent
 * scratch tables and resets graph/paused validity in place without freeing or
 * reallocating arenas (avoiding cross-thread allocator/munmap contention).
 * Base-only caches (k->valid, k->base_inst, place_state->base_closed) persist
 * across waves whenever master neither collected nor rolled back. */
void lean_reset_wave_scratch(LeanKernel *k, bool clear_decl) {
    if (clear_decl) {
        clear_decl_cache(k);
        clear_wave_memo(&k->valid);
        lean_place_invalidate_base(k);
        if (k->base_inst) {
            if (!++k->base_inst_gen) {
                memset(k->base_inst, 0, LEAN_BASE_INST_CACHE * sizeof *k->base_inst);
                ++k->base_inst_gen;
            }
        }
    } else if (k->decl_cache && k->terms) {
        k->decl_cache_gen = k->terms->collections;
        if (k->valid.used > 65536u) clear_wave_memo(&k->valid);
    }
    TcTermMemo *tables[] = {&k->levels, &k->instances, &k->head_cache, &k->positions,
                            &k->extents};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) clear_wave_memo(tables[i]);
    if (k->inst_rows) memset(k->inst_rows, 0, LEAN_INST_ROWS * sizeof *k->inst_rows);
    lean_values_forget(k, clear_decl);
    lean_begin(k, k->nil);
    k->param_mask_for = 0;
}

void lean_release_scratch(LeanKernel *k) {
    if (k->decl_cache) clear_decl_cache(k);
    if (k->inst_rows) memset(k->inst_rows, 0, LEAN_INST_ROWS * sizeof *k->inst_rows);
    if (k->base_inst) {
        if (!++k->base_inst_gen) {
            memset(k->base_inst, 0, LEAN_BASE_INST_CACHE * sizeof *k->base_inst);
            ++k->base_inst_gen;
        }
    }
    lean_end_evaluation(k);
    lean_place_free(k);
    lean_values_forget(k, true);
    TcTermMemo *tables[] = {&k->levels, &k->instances, &k->valid, &k->head_cache, &k->positions,
                            &k->extents};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) {
        free(tables[i]->slots);
        *tables[i] = (TcTermMemo){0};
    }
    release_paused(k);
    lean_graph_free(&k->graph);
    k->parameters = k->nil;
    k->param_mask_for = 0;
}

void lean_destroy(LeanKernel *k) {
    for (size_t i = 0; i < k->count; ++i) free(k->decls[i].rules);
    free(k->decls);
    free(k->kind);
    free(k->names.slots);
    free(k->decl_cache); k->decl_cache = NULL;
    free(k->inst_rows); k->inst_rows = NULL;
    free(k->base_inst); k->base_inst = NULL;
    lean_release_scratch(k);
    lean_values_free(k);
    tc_binder_free(k->binder);
    if (k->terms && !k->borrowed_terms) tc_terms_free(k->terms);
}

static uint64_t compute_prop_args(LeanKernel *k, LeanTerm type) {
    if (!type) return 0;
    uint64_t mask = 0;
    LeanTerm doms[64];
    LeanTerm ty = type;
    for (uint32_t i = 0; i < 64 && tag(k, ty) == L_PI; ++i) {
        LeanTerm dom = domain(k, ty);
        doms[i] = dom;
        uint32_t inner = 0;
        for (unsigned hops = 0; hops < 8; ++hops) {
            while (tag(k, dom) == L_PI) {
                dom = body_of(k, dom);
                ++inner;
            }
            uint32_t ac = 0;
            LeanTerm h = lean_spine(k, dom, &ac);
            LeanTag op = tag(k, h);
            if (op == L_CONST) {
                const LeanDecl *dd = lean_find(k, first(k, h));
                if (!dd) break;
                if (dd->kind == LD_FAMILY && dd->level == k->zero &&
                    ac == dd->num_params + dd->indices) {
                    mask |= UINT64_C(1) << i;
                    break;
                }
                /* Any declaration whose declared type is Π^{ac} -> Prop yields
                 * a Prop at every well-typed instantiation (Sort 0 is invariant
                 * under universe and term substitution, and imax(u, 0) = 0). */
                {
                    LeanTerm pty = dd->type;
                    bool ok = true;
                    for (uint32_t j = 0; j < ac; ++j) {
                        if (tag(k, pty) != L_PI) { ok = false; break; }
                        pty = body_of(k, pty);
                    }
                    if (ok && tag(k, pty) == L_SORT && first(k, pty) == k->zero) {
                        mask |= UINT64_C(1) << i;
                        break;
                    }
                }
                /* Unwrap pure identity wrappers (e.g. autoParam, optParam, outParam):
                 * a definition whose body is λ x_0 ... x_{m-1}. x_k returning argument k. */
                if (dd->kind == LD_DEF && dd->value && ac > 0) {
                    LeanTerm b = dd->value;
                    uint32_t lams = 0;
                    while (lams < ac && tag(k, b) == L_LAM) {
                        b = body_of(k, b);
                        ++lams;
                    }
                    if (lams == ac && tag(k, b) == L_VAR) {
                        uint32_t ix = index_of(k, first(k, b));
                        if (ix < lams) {
                            /* Argument position from right (0 = outermost arg, lams-1 = first). */
                            LeanTerm cur = dom;
                            for (uint32_t step = 0; step < ix; ++step) cur = first(k, cur);
                            dom = second(k, cur);
                            continue;
                        }
                    }
                }
                break;
            } else if (op == L_VAR) {
                uint32_t ix = index_of(k, first(k, h));
                if (ix >= inner && ix - inner < i) {
                    LeanTerm pty = doms[i - 1u - (ix - inner)];
                    bool ok = true;
                    for (uint32_t j = 0; j < ac; ++j) {
                        if (tag(k, pty) != L_PI) { ok = false; break; }
                        pty = body_of(k, pty);
                    }
                    if (ok && tag(k, pty) == L_SORT && first(k, pty) == k->zero)
                        mask |= UINT64_C(1) << i;
                }
                break;
            } else break;
        }
        ty = body_of(k, ty);
    }
    return mask;
}

static bool install_data_result(LeanKernel *k, LeanTerm type, uint32_t *pi_arity_out) {
    if (!type) { *pi_arity_out = 0; return false; }
    LeanTerm end = type;
    uint32_t count = 0;
    while (tag(k, end) == L_PI) {
        end = body_of(k, end);
        ++count;
    }
    *pi_arity_out = count;
    if (tag(k, end) == L_SORT) return true;
    uint32_t arguments = 0;
    LeanTerm head = lean_spine(k, end, &arguments);
    if (tag(k, head) == L_VAR) {
        uint32_t slot = index_of(k, first(k, head));
        if (slot >= count) return false;
        for (uint32_t j = count - 1u - slot; j; --j) type = body_of(k, type);
        type = domain(k, type);
    } else if (tag(k, head) == L_CONST) {
        const LeanDecl *d = lean_find(k, first(k, head));
        if (!d) return false;
        if (lean_data_family(k, d)) return true;
        type = d->type;
    } else return false;
    for (uint32_t j = 0; j < arguments; ++j) {
        if (tag(k, type) != L_PI) return false;
        type = body_of(k, type);
    }
    return tag(k, type) == L_SORT && tag(k, first(k, type)) == L_SUCC;
}

bool lean_install(LeanKernel *k, const LeanDecl *decl) {
    if (!decl->name || lean_find(k, decl->name)) return lean_fail(k, LEAN_REFUSE, "duplicate declaration");
    lean_end_evaluation(k);
    if (!lean_reserve(k, (void **)&k->decls, &k->capacity, k->count + 1, sizeof(*decl)))
        return false;
    LeanDecl copy = *decl;
    copy.stored = NULL;
    copy.hidden = k->hidden || copy.kind == LD_AXIOM || copy.kind == LD_OPAQUE;
    copy.prop_args = compute_prop_args(k, copy.type);
    copy.visible_data = install_data_result(k, copy.type, &copy.pi_arity);
    copy.lam_arity = 0;
    copy.lam_body = 0;
    copy.body_head = 0;
    if (copy.kind == LD_DEF && copy.value) {
        LeanTerm b = copy.value;
        uint32_t la = 0;
        while (tag(k, b) == L_LAM && la < 255u) {
            b = body_of(k, b);
            ++la;
        }
        copy.lam_arity = la;
        copy.lam_body = b;
        uint32_t ac = 0;
        LeanTerm bh = lean_spine(k, b, &ac);
        if (tag(k, bh) == L_CONST) copy.body_head = first(k, bh);
    }
    if (copy.rule_count) {
        size_t bytes = copy.rule_count * sizeof(*copy.rules);
        copy.rules = malloc(bytes);
        if (!copy.rules) return lean_fail(k, LEAN_RESOURCE, "equations");
        memcpy(copy.rules, decl->rules, bytes);
    }
    k->decls[k->count++] = copy;
    if (!k->decl_cache && k->count >= 64) {
        k->decl_cache = calloc(LEAN_DECL_CACHE, sizeof *k->decl_cache);
        k->decl_cache_gen = k->terms->collections;
    } else if (k->decl_cache && k->decl_cache_gen != k->terms->collections) {
        clear_decl_cache(k);
    }
    if (k->decl_cache) {
        unsigned slot = (copy.name ^ (copy.name >> 5)) & (LEAN_DECL_CACHE - 1u);
        k->decl_cache[slot].name = copy.name;
        k->decl_cache[slot].index = (uint32_t)k->count;
    }
    return lean_put(k, &k->names, copy.name, (uint32_t)k->count);
}

/* A context edge is a read of the parent only. The destination
 * decides whether this request sees a declaration or a local definition. */
static uint64_t context_edge(const void *view, uint32_t g, uint32_t *parent) {
    const LeanKernel *k = view;
    const TcTerms *terms = k->terms;
    if (!g || g == k->nil || g >= tc_total_nodes(terms)) return 0;
    const TcNode *node = tc_node_fast(terms, g);
    if (node->kind != TC_EXPRESSION || (node->ground & TC_NODE_NUMBER) ||
        (node->length != 3 && node->length != 4) ||
        tc_expression_label(node->value) != k->tags[L_SCOPE]) return 0;
    *parent = (node->head & TC_INLINE_FLAG) ? node->start & ~TC_INLINE_HEAD_SYM :
              tc_owner(terms, g)->item[node->start + 1];
    return *parent ? 1 : 0;
}

/* Index a long run while its owning graph has a pinned immutable
 * prefix. A full table may certify just part of the requested path.
 * Only those edges disappear from the ordinary walk. */
static LeanTerm context_skip(LeanKernel *k, LeanTerm g, uint32_t *distance) {
    LeanPositiveHistory *h = k->graph.history;
    if (!h || !h->active || h->owner != k || h->terms != k->terms ||
        h->collection != k->terms->collections || h->parameters != k->parameters ||
        h->version != k->version || h->policy != k->policy || k->graph.replay ||
        k->checking_equations || k->trace || k->terms->measure || k->terms->failed) return g;
    CettaMamSpines *m = &h->scopes;
    if (!m->slots) {
        /* Keep the table independent of an unchecked input index. */
        m->count = 1024;
        cetta_mam_spine_reserve(m);
        if (!m->slots) return g;
    }
    CettaMamRun run = cetta_mam_run(m, k, context_edge, 1, g);
    uint32_t n = run.depth < *distance ? run.depth : *distance;
    if (n) {
        *distance -= n;
        return cetta_mam_descend(m, run, n);
    }
    if (m->used >= m->capacity - m->capacity / 4) {
        memset(m->slots, 0, m->capacity * sizeof *m->slots);
        m->used = 0;
    }
    return g;
}

LeanTerm lean_lookup(LeanKernel *k, LeanTerm ctx, uint32_t i, bool value) {
    const TcTerms *t = k->terms;
    const size_t extent = tc_total_nodes(t);
    const LeanTerm nil = k->nil;
    uint32_t n = i;
    if (__builtin_expect(i >= 64, 0)) ctx = context_skip(k, ctx, &n);
    while (n && ctx != nil) {
        if (__builtin_expect(!ctx || ctx >= extent, 0)) return 0;
        const TcNode *node = tc_node_fast(t, ctx);
        if (__builtin_expect(node->kind != TC_EXPRESSION || node->length < 2 ||
                             (node->ground & TC_NODE_NUMBER), 0)) {
            ctx = first(k, ctx);
        } else if (node->head & TC_INLINE_FLAG) {
            ctx = node->start & ~TC_INLINE_HEAD_SYM;
        } else {
            ctx = tc_owner(t, ctx)->item[node->start + 1];
        }
        --n;
    }
    if (!ctx || ctx == nil || ctx >= extent) return 0;
    const TcNode *node = tc_node_fast(t, ctx);
    LeanTerm item;
    if (__builtin_expect(node->kind == TC_EXPRESSION && !(node->ground & TC_NODE_NUMBER), 1)) {
        uint32_t idx = value ? 3u : 2u;
        if (node->head & TC_INLINE_FLAG)
            item = (!value && node->length > 2) ? (node->head & ~TC_INLINE_FLAG) : 0;
        else
            item = idx < node->length ? tc_owner(t, ctx)->item[node->start + idx] : 0;
    } else {
        item = value ? third(k, ctx) : second(k, ctx);
    }
    return item ? lift(k, item, i + 1) : 0;
}

LeanTerm lean_apply(LeanKernel *k, LeanTerm f, const LeanTerm *xs, uint32_t n) {
    for (uint32_t i = 0; f && i < n; ++i) f = app(k, f, xs[i]);
    return f;
}



LeanTerm lean_arg(const LeanKernel *k, LeanTerm a, uint32_t n) {
    LeanTerm call = k->tags[L_APP];
    for (;;) {
        TcChildren c = tc_children(k->terms, a);
        if (tc_child(c, 0) != call) return 0;
        if (!n) return tc_child(c, 2);
        --n;
        a = tc_child(c, 1);
    }
}

/* Ordinary level substitution preserves syntax. When the kernel builds
 * a nested declaration it also simplifies changed maxima. Distinguish
 * these operations in the key even at identical parameter vectors. */
typedef struct {
    LeanTerm params, levels, key;
    uint8_t changed_mask;
    bool rebuild;
    uint32_t walk;
    uint32_t count;             /* of the parameters below, 0 if there are too many for them */
    LeanTerm name[16], value[16];
    TcTermMemo overflow;
} LevelSubstitution;

static inline uint8_t param_bit_of(const LeanKernel *k, LeanTerm name) {
    for (unsigned m = 0; m < 6; ++m)
        if (k->tracked_params[m] == name) return (uint8_t)(2u << m);
    return 0;
}

static inline uint8_t substitution_changed_mask(const LeanKernel *k, LeanTerm params, LeanTerm levels) {
    uint8_t mask = TC_NODE_PARAM_MASK;
    uint32_t n = width(k, params);
    for (uint32_t i = 0; i < n; ++i) {
        LeanTerm p = part(k, params, i);
        LeanTerm l = part(k, levels, i);
        if (tag(k, l) == L_PARAM && first(k, l) == p) mask &= (uint8_t)~param_bit_of(k, p);
    }
    return mask;
}

static LeanTerm instantiate(LeanKernel *k, LeanTerm t, LevelSubstitution *map);

typedef struct {
    LeanKernel *k;
    LeanTerm t;
    LevelSubstitution *map;
    LeanTerm out;
} InstantiateHop;

static void instantiate_hop_run(void *ctx) {
    InstantiateHop *a = (InstantiateHop *)ctx;
    a->out = instantiate(a->k, a->t, a->map);
}

static inline __attribute__((always_inline)) bool mentions(const LeanKernel *k, LeanTerm t, uint8_t mask) {
    return (tc_node_fast(k->terms, t)->binding & mask) != 0;
}

/* The items of a node with those among them replaced that mention a changed parameter. */
static inline __attribute__((always_inline)) LeanTerm instantiate_items(LeanKernel *k, LeanTerm t, LeanTerm *items,
                                                                       uint32_t count, LevelSubstitution *map) {
    bool changed = false;
    for (uint32_t i = 0; i < count; ++i) {
        LeanTerm item = items[i];
        if (!mentions(k, item, map->changed_mask)) continue;
        LeanTerm x = instantiate(k, item, map);
        if (!x) return 0;
        changed |= x != item;
        items[i] = x;
    }
    if (!changed) return t;
    if (__builtin_expect(map->rebuild, 0) && count == 3 &&
        (items[0] == k->tags[L_MAX] || items[0] == k->tags[L_IMAX]))
        return lean_rebuild_max(k, items[0] == k->tags[L_MAX] ? L_MAX : L_IMAX, items[1], items[2]);
    return lean_vector(k, items, count);
}

/* A node that has its items in the pool of items. */
static __attribute__((noinline)) LeanTerm instantiate_wide(LeanKernel *k, LeanTerm t, LevelSubstitution *map) {
    TcChildren children = tc_children(k->terms, t);
    LeanTerm local[8], *items = children.count <= 8 ? local : malloc(children.count * sizeof *items);
    if (!items) { lean_fail(k, LEAN_RESOURCE, "level substitution"); return 0; }
    for (uint32_t i = 0; i < children.count; ++i) items[i] = tc_child(children, i);
    LeanTerm out = instantiate_items(k, t, items, children.count, map);
    if (items != local) free(items);
    return out;
}

static inline LeanTerm level_of(const LeanKernel *k, LeanTerm name, const LevelSubstitution *map) {
    for (uint32_t i = 0; i < map->count; ++i)
        if (map->name[i] == name) return map->value[i];
    uint32_t n = map->count ? 0 : width(k, map->params);
    for (uint32_t i = 0; i < n; ++i)
        if (part(k, map->params, i) == name) return part(k, map->levels, i);
    return 0;
}

/* T mentions a parameter that the map changes. */
static LeanTerm instantiate(LeanKernel *k, LeanTerm t, LevelSubstitution *map) {
    if (lean_stack_low(k)) {
        InstantiateHop hop = {k, t, map, 0};
        return lean_stack_hop(k, instantiate_hop_run, &hop) ? hop.out : 0;
    }
    const TcNode *node = tc_node_fast(k->terms, t);
    bool narrow = (node->head & TC_INLINE_FLAG) != 0;
    LeanTerm items[3];
    uint32_t count = node->length;
    if (narrow) {
        items[0] = tc_expression_label(node->value);
        items[1] = node->start & ~TC_INLINE_HEAD_SYM;
        items[2] = node->head & ~TC_INLINE_FLAG;
        if (count == 2 && items[0] == k->tags[L_PARAM]) return level_of(k, items[1], map);
    }
    /* An earlier walk with the same map gives the same term. A row that this walk
     * has written stays, and what would replace it goes to the overflow. */
    uint64_t mix = t * UINT64_C(0x9e3779b97f4a7c15) ^ map->key * UINT64_C(0xbf58476d1ce4e5b9);
    unsigned slot = (unsigned)(mix >> 32) & (LEAN_INST_ROWS - 1u);
    if (k->inst_rows[slot].term == t && k->inst_rows[slot].key == map->key) return k->inst_rows[slot].out;
    if (k->inst_rows[slot].walk == map->walk && __builtin_expect(map->overflow.used != 0, 0)) {
        LeanTerm old = tc_memo_get(&map->overflow, t);
        if (old) return old;
    }
    if (!lean_tick(k)) return 0;
    LeanTerm out = narrow ? instantiate_items(k, t, items, count, map) : instantiate_wide(k, t, map);
    if (!out) return 0;
    if (k->inst_rows[slot].walk != map->walk) {
        k->inst_rows[slot].term = t;
        k->inst_rows[slot].key = map->key;
        k->inst_rows[slot].walk = map->walk;
        k->inst_rows[slot].out = out;
    } else tc_memo_put(&map->overflow, t, out);
    return out;
}

static LeanTerm instantiate_root(LeanKernel *k, LeanTerm t, LeanTerm params, LeanTerm levels,
                                 LeanTerm key, uint8_t cmask, bool rebuild) {
    uint64_t gkey = lean_key(key, t);
    LeanTerm old = tc_memo_get(&k->instances, gkey);
    if (old) return old;
    if (!k->inst_rows) k->inst_rows = calloc(LEAN_INST_ROWS, sizeof *k->inst_rows);
    if (!k->inst_rows) { lean_fail(k, LEAN_RESOURCE, "level substitution"); return 0; }
    if (!++k->inst_walk) {
        memset(k->inst_rows, 0, LEAN_INST_ROWS * sizeof *k->inst_rows);
        ++k->inst_walk;
    }
    LevelSubstitution map;
    map.params = params; map.levels = levels; map.key = key;
    map.changed_mask = cmask; map.rebuild = rebuild; map.walk = k->inst_walk;
    map.overflow = (TcTermMemo){0};
    uint32_t count = width(k, params);
    map.count = count <= sizeof map.name / sizeof *map.name ? count : 0;
    for (uint32_t i = 0; i < map.count; ++i) {
        map.name[i] = part(k, params, i);
        map.value[i] = part(k, levels, i);
    }
    LeanTerm out = instantiate(k, t, &map);
    free(map.overflow.slots);
    if (out) lean_put(k, &k->instances, gkey, out);
    return out;
}

LeanTerm lean_instantiate(LeanKernel *k, LeanTerm t, LeanTerm params, LeanTerm levels) {
    if (width(k, params) != width(k, levels)) return 0;
    uint8_t tmask = tc_node_param_mask_fast(k->terms, t);
    if (params == k->nil || !tmask) return t;
    bool base_inputs = k->wave_worker && t < k->terms->base_nodes &&
                       params < k->terms->base_nodes && levels < k->terms->base_nodes;
    uint32_t bslot = 0u;
    if (base_inputs) {
        uint64_t bh = ((uint64_t)t * UINT64_C(0x9e3779b97f4a7c15)) ^
                      ((uint64_t)params * UINT64_C(0xbf58476d1ce4e5b9)) ^
                      ((uint64_t)levels * UINT64_C(0x94d049bb133111eb));
        bslot = (uint32_t)((bh ^ (bh >> 32)) & (LEAN_BASE_INST_CACHE - 1u));
        if (k->base_inst && k->base_inst[bslot].gen == k->base_inst_gen &&
            k->base_inst[bslot].t == t && k->base_inst[bslot].params == params &&
            k->base_inst[bslot].levels == levels)
            return k->base_inst[bslot].out;
    }
    LeanPositiveHistory *h = k->graph.history;
    LeanLevelKey *cached = NULL;
    if (h && h->active && h->owner == k && h->terms == k->terms &&
        h->collection == k->terms->collections && !k->graph.replay) {
        uint32_t index = params ^ (levels * 0x9e3779b9u);
        cached = h->maps + (index & (LEAN_LEVEL_KEYS - 1));
    }
    LeanTerm key;
    uint8_t cmask;
    if (cached && cached->stamp == k->graph.stamp &&
        cached->params == params && cached->levels == levels) {
        key = cached->key;
        cmask = cached->changed_mask;
    } else {
        cmask = substitution_changed_mask(k, params, levels);
        if (!(tmask & cmask)) return t;
        key = LEAN_TUPLE(k, params, levels);
        if (cached && key) *cached = (LeanLevelKey){k->graph.stamp, params, levels, key, cmask};
    }
    if (!(tmask & cmask)) return t;
    LeanTerm out = key ? instantiate_root(k, t, params, levels, key, cmask, false) : 0;
    if (out && base_inputs && out < k->terms->base_nodes) {
        if (!k->base_inst) {
            k->base_inst = calloc(LEAN_BASE_INST_CACHE, sizeof *k->base_inst);
            if (k->base_inst) k->base_inst_gen = 1u;
        }
        if (k->base_inst) {
            k->base_inst[bslot].t = t;
            k->base_inst[bslot].params = params;
            k->base_inst[bslot].levels = levels;
            k->base_inst[bslot].out = out;
            k->base_inst[bslot].gen = k->base_inst_gen;
        }
    }
    return out;
}

LeanTerm lean_container_type(LeanKernel *k, const LeanDecl *decl, LeanTerm levels) {
    if (width(k, decl->params) != width(k, levels)) return 0;
    uint8_t tmask = tc_node_param_mask_fast(k->terms, decl->type);
    if (decl->params == k->nil || !tmask) return decl->type;
    uint8_t cmask = substitution_changed_mask(k, decl->params, levels);
    if (!(tmask & cmask)) return decl->type;
    LeanTerm key = LEAN_TUPLE(k, decl->params, levels, k->tags[L_MAX]);
    return key ? instantiate_root(k, decl->type, decl->params, levels, key, cmask, true) : 0;
}

static inline uint8_t allowed_param_mask(LeanKernel *k) {
    if (k->param_mask_for == k->parameters) return k->param_allowed_mask;
    uint8_t mask = 0;
    uint32_t n = width(k, k->parameters);
    for (uint32_t i = 0; i < n; ++i) mask |= param_bit_of(k, part(k, k->parameters, i));
    k->param_mask_for = k->parameters;
    k->param_allowed_mask = mask;
    return mask;
}

typedef struct {
    LeanKernel *k;
    LeanTerm t;
    bool out;
} WellScopedHop;

static void well_scoped_hop_run(void *ctx) {
    WellScopedHop *a = (WellScopedHop *)ctx;
    a->out = lean_well_scoped(a->k, a->t);
}

bool lean_well_scoped(LeanKernel *k, LeanTerm t) {
    if (!t) return false;
    if (lean_stack_low(k)) {
        WellScopedHop hop = {k, t, false};
        return lean_stack_hop(k, well_scoped_hop_run, &hop) && hop.out;
    }
    uint8_t tmask = tc_node_param_mask_fast(k->terms, t);
    if (!tmask || !(tmask & (uint8_t)~allowed_param_mask(k))) return true;
    if (!width(k, t)) return true;
    uint64_t key = lean_key(k->parameters, t);
    if (tc_memo_get(&k->valid, key)) return true;
    if (!lean_tick(k)) return false;
    LeanTag op = tag(k, t);
    if (op == L_PARAM) {
        bool declared = false;
        for (uint32_t i = 0; i < width(k, k->parameters); i++)
            declared |= part(k, k->parameters, i) == first(k, t);
        if (!declared) return lean_fail(k, LEAN_REFUSE, "unbound universe parameter");
    } else if (op != L_NAME && op != L_NUMBER) {
        TcChildren children = tc_children(k->terms, t);
        for (uint32_t i = op != L_NONE; i < children.count; ++i)
            if (!lean_well_scoped(k, tc_child(children, i))) return false;
    }
    if (!k->wave_worker || (k->parameters < k->terms->base_nodes && t < k->terms->base_nodes))
        return lean_put(k, &k->valid, key, t);
    return true;
}
