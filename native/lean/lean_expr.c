/* Operations on shared Lean syntax. All movement under term binders goes
 * through CeTTa's scoped substitution. Universe substitution only changes
 * level parameters, so it commutes with opening a body. */
#include "lean_kernel.h"
#include "eval.h"
#include <string.h>

const LeanVersion *lean_version(const char *format) {
    static const LeanVersion versions[] = {
        {.format="3.1.0", .evaluates_proofs=true},  /* Lean 4.29 to 4.37 */
        {.format="3.2.0", .declares_features=true, .quotient_is_data=true, .has_byte_arrays=true, .extended_eta=true}  /* 4.38 */
    };
    for (size_t i = 0; format && i < sizeof versions / sizeof *versions; ++i)
        if (!strcmp(format, versions[i].format)) return versions+i;
    return NULL;
}

bool lean_fail(LeanKernel *k, LeanVerdict status, const char *reason) {
    if (k->status == LEAN_ACCEPT) {
        k->status = status;
        k->reason = reason;
    }
    return false;
}

bool lean_give_up(LeanKernel *k, LeanLimit limit, const char *reason) {
    if (k->status == LEAN_ACCEPT) k->limit = limit;
    return lean_fail(k, LEAN_RESOURCE, reason);
}

bool lean_tick(LeanKernel *k) {
    if (k->status != LEAN_ACCEPT) return false;
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    size_t depth = here < k->stack_anchor ? k->stack_anchor - here : here - k->stack_anchor;
    if (depth > k->stack_budget) return lean_give_up(k, LEAN_TOO_LARGE, "stack");
    if (!k->remaining) return lean_give_up(k, LEAN_SPENT, "work");
    --k->remaining;
    if (!(++k->work & 4095u) && eval_native_interrupted())
        return lean_fail(k, LEAN_RESOURCE, "interrupted");
    return true;
}

bool lean_reserve(LeanKernel *k, void **data, size_t *cap, size_t size, size_t bytes) {
    if (size <= *cap) return true;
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

bool lean_put(LeanKernel *k, TcTermMemo *map, uint64_t key, uint32_t value) {
    tc_memo_put(map, key, value);
    return (value && tc_memo_get(map, key) == value) || lean_fail(k, LEAN_RESOURCE, "memo table");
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

bool lean_init(LeanKernel *k, const CettaLeanCliOpts *opts, CettaProofEngine engine) {
    return lean_init_shared(k, opts, engine, NULL);
}

bool lean_init_shared(LeanKernel *k, const CettaLeanCliOpts *opts, CettaProofEngine engine,
                      TcTerms *terms) {
    static const char *const labels[L_TAGS] = {
        [L_SORT]="lean:sort", [L_CONST]="lean:const", [L_APP]="lean:app",
        [L_LAM]="lean:lam", [L_PI]="lean:pi", [L_LET]="lean:let",
        [L_PROJ]="lean:proj", [L_NAT]="lean:natVal", [L_STRING]="lean:strVal",
        [L_BYTES]="lean:byteArrayVal",
        [L_ZERO]="lean:zero", [L_SUCC]="lean:succ", [L_MAX]="lean:max",
        [L_IMAX]="lean:imax", [L_PARAM]="lean:param", [L_NAME]="lean:str",
        [L_NUMBER]="lean:num", [L_SCOPE]="lean:context"
    };
    CettaEvalCStackBoundary stack;
    eval_c_stack_boundary_capture(&stack);
    *k = (LeanKernel){.engine = engine, .policy = opts->profile,
        .remaining = opts->max_steps, .attempt = LEAN_ATTEMPT,
        .stack_anchor = stack.anchor, .stack_budget = stack.budget_bytes};
    k->version = lean_version("3.1.0");
    k->borrowed_terms = terms != NULL;
    k->terms = terms ? terms : tc_terms_new();
    if (!k->terms || !(k->binder = tc_binder_new(k->terms)))
        return lean_fail(k, LEAN_RESOURCE, "term store");
    for (unsigned i = 1; i < L_TAGS; ++i) {
        k->tags[i] = i == L_VAR ? tc_binding(k->terms, TC_BINDER_INDEX)
                                : tc_string(k->terms, labels[i], strlen(labels[i]));
        if (!k->tags[i]) return lean_fail(k, LEAN_RESOURCE, "syntax");
    }
    k->kinds = tc_terms_extent(k->terms);
    k->kind = calloc(k->kinds, sizeof(*k->kind));
    if (!k->kind) return lean_fail(k, LEAN_RESOURCE, "syntax");
    for (unsigned i = 1; i < L_TAGS; ++i) k->kind[k->tags[i]] = (LeanTag)i;
    k->anonymous = tc_symbol(k->terms, "lean:anonymous", 14);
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
    if (!cetta_proof_program_open(&k->program, CETTA_CHECK_KERNEL_LEAN, engine, &lean_inference))
        return lean_fail(k, LEAN_FAULT, "inference program");
    return k->status == LEAN_ACCEPT;
}

static void clear(TcTermMemo *memo) {
    /* A large proof can be followed by thousands of small declarations.
     * Stop paying for the large table once use falls below its size. */
    if (memo->capacity > 64 && memo->used < memo->capacity / 8) {
        free(memo->slots);
        *memo = (TcTermMemo){0};
        return;
    }
    if (memo->used) memset(memo->slots, 0, sizeof(*memo->slots) * memo->capacity);
    memo->used = 0;
}

void lean_begin(LeanKernel *k, LeanTerm parameters) {
    lean_end_evaluation(k);
    k->parameters = parameters;
    k->graph.size = k->graph.input_count = 0;
    k->graph.reads.count = k->graph.reads.used = 0;
    k->graph.formation = k->graph.witness = 0;
    clear(&k->graph.inferred);
    clear(&k->graph.compared);
    clear(&k->graph.blocked);
    clear(&k->graph.unfinished);
    clear(&k->graph.weak);
    clear(&k->graph.origin);
    clear(&k->graph.constants);
    k->hidden = false;
    clear(&k->graph.head);
    clear(&k->graph.reusable);
}

void lean_graph_free(LeanGraph *g) {
    free(g->nodes);
    free(g->inputs);
    free(g->inferred.slots);
    free(g->compared.slots);
    free(g->blocked.slots);
    free(g->unfinished.slots);
    free(g->weak.slots);
    free(g->origin.slots);
    free(g->constants.slots);
    free(g->head.slots);
    free(g->reusable.slots);
    free(g->reads.masks);
    free(g->reads.indices);
    *g = (LeanGraph){0};
}

void lean_release_scratch(LeanKernel *k) {
    lean_end_evaluation(k);
    TcTermMemo *tables[] = {&k->levels, &k->instances, &k->valid, &k->head_cache, &k->positions};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) {
        free(tables[i]->slots);
        *tables[i] = (TcTermMemo){0};
    }
    lean_graph_free(&k->graph);
    k->parameters = k->nil;
}

void lean_destroy(LeanKernel *k) {
    for (size_t i = 0; i < k->count; ++i) free(k->decls[i].rules);
    free(k->decls);
    free(k->kind);
    free(k->names.slots);
    lean_release_scratch(k);
    cetta_proof_program_close(&k->program);
    tc_binder_free(k->binder);
    if (k->terms && !k->borrowed_terms) tc_terms_free(k->terms);
}

bool lean_install(LeanKernel *k, const LeanDecl *decl) {
    if (!decl->name || decl->name == k->anonymous || lean_find(k, decl->name))
        return lean_fail(k, LEAN_REFUSE, "duplicate or anonymous declaration");
    lean_end_evaluation(k);
    if (!lean_reserve(k, (void **)&k->decls, &k->capacity, k->count + 1, sizeof(*decl)))
        return false;
    LeanDecl copy = *decl;
    copy.hidden = k->hidden || copy.kind == LD_AXIOM || copy.kind == LD_OPAQUE;
    if (copy.rule_count) {
        size_t bytes = copy.rule_count * sizeof(*copy.rules);
        copy.rules = malloc(bytes);
        if (!copy.rules) return lean_fail(k, LEAN_RESOURCE, "equations");
        memcpy(copy.rules, decl->rules, bytes);
    }
    k->decls[k->count++] = copy;
    return lean_put(k, &k->names, copy.name, (uint32_t)k->count);
}

LeanTerm lean_lookup(LeanKernel *k, LeanTerm ctx, uint32_t i, bool value) {
    uint32_t n = i;
    while (n && ctx != k->nil) {
        ctx = first(k, ctx);
        --n;
    }
    if (!ctx || ctx == k->nil) return 0;
    LeanTerm item = value ? third(k, ctx) : second(k, ctx);
    return item ? lift(k, item, i + 1) : 0;
}

LeanTerm lean_apply(LeanKernel *k, LeanTerm f, const LeanTerm *xs, uint32_t n) {
    for (uint32_t i = 0; f && i < n; ++i) f = app(k, f, xs[i]);
    return f;
}

LeanTerm lean_spine(LeanKernel *k, LeanTerm a, uint32_t *argc) {
    *argc = 0;
    while (tag(k, a) == L_APP) {
        ++*argc;
        a = first(k, a);
    }
    return a;
}

LeanTerm lean_arg(const LeanKernel *k, LeanTerm a, uint32_t n) {
    while (n && tag(k, a) == L_APP) {
        a = first(k, a);
        --n;
    }
    return tag(k, a) == L_APP ? second(k, a) : 0;
}

/* Ordinary level substitution preserves syntax. When the kernel builds
 * a nested declaration it also simplifies changed maxima. Distinguish
 * these operations in the key even at identical parameter vectors. */
typedef struct {
    LeanTerm params, levels, key;
    bool rebuild;
} LevelSubstitution;

static LeanTerm instantiate(LeanKernel *k, LeanTerm t, const LevelSubstitution *map) {
    if (!width(k, t)) return t;
    uint64_t key = lean_key(map->key, t);
    LeanTerm old = tc_memo_get(&k->instances, key);
    if (old) return old;
    if (!lean_tick(k)) return 0;
    LeanTerm out = t;
    LeanTag op = tag(k, t);
    if (op == L_PARAM) {
        LeanTerm params = map->params;
        uint32_t i = 0;
        while (i < width(k, params) && part(k, params, i) != first(k, t)) ++i;
        out = part(k, map->levels, i);
        if (!out) return 0;
    } else if (op != L_VAR && op != L_NAME && op != L_NUMBER && op != L_ZERO &&
               op != L_NAT && op != L_STRING && op != L_BYTES) {
        uint32_t n = width(k, t);
        LeanTerm local[8];
        LeanTerm *args = n <= 8 ? local : malloc(n * sizeof(*args));
        if (!args) { lean_fail(k, LEAN_RESOURCE, "level substitution"); return 0; }
        bool changed = false;
        for (uint32_t i = 0; i < n; ++i) {
            LeanTerm arg = part(k, t, i);
            args[i] = instantiate(k, arg, map);
            if (!args[i]) { out = 0; break; }
            changed |= args[i] != arg;
        }
        if (out && changed) {
            if (map->rebuild && (op == L_MAX || op == L_IMAX))
                out = lean_rebuild_max(k, op, args[1], args[2]);
            else out = lean_vector(k, args, n);
        }
        if (args != local) free(args);
    }
    if (out) lean_put(k, &k->instances, key, out);
    return out;
}

LeanTerm lean_instantiate(LeanKernel *k, LeanTerm t, LeanTerm params, LeanTerm levels) {
    if (width(k, params) != width(k, levels)) return 0;
    if (params == k->nil) return t;
    LevelSubstitution map = {params, levels, LEAN_TUPLE(k, params, levels), false};
    return map.key ? instantiate(k, t, &map) : 0;
}

LeanTerm lean_container_type(LeanKernel *k, const LeanDecl *decl, LeanTerm levels) {
    if (width(k, decl->params) != width(k, levels)) return 0;
    if (decl->params == k->nil) return decl->type;
    LevelSubstitution map = {decl->params, levels, LEAN_TUPLE(k, decl->params, levels, k->tags[L_MAX]), true};
    return map.key ? instantiate(k, decl->type, &map) : 0;
}

bool lean_well_scoped(LeanKernel *k, LeanTerm t) {
    if (!t) return false;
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
        for (uint32_t i = 0; i < width(k, t); ++i)
            if (!lean_well_scoped(k, part(k, t, i))) return false;
    }
    return lean_put(k, &k->valid, key, t);
}
