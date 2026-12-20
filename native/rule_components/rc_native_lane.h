/* rc_native_lane.h - The native lane of a compiled machine host: lowered code (the C a language's
 * lowering writes, compiled with the system's C compiler and loaded) run with the machine host
 * compiled from the language's authored runtime.
 *
 * What the lane asks of the host and reads of its terms is the language's native interface's
 * declaration (its NativeAbi.metta), which tools/native_abi_v1.metta writes into the runtime part
 * that includes this header: the host's functions by role (NH_H_*, nh_host_name), its terms by role
 * (NH_T_*, nh_term_name, nh_term_arity), the heap's representations (NH_REP_*) and references
 * (NH_REFERENCE_*), the value word's singletons and the forms read as each (NH_SINGLETON_FORMS),
 * the constructors the operations' forms name (NH_CTOR_DECLS), the operators' names by their codes,
 * the runtime's fault, the lowering, the cache and the settings; then, after this header, each
 * operation the declaration realizes by a form of the host's (an operation of the core evaluated
 * with its operands as constants, a target given a value, a host function asked) and the table of
 * all of them.  This header is the lane's own part:
 *   - values: the value word as the host's terms and the heap's atoms;
 *   - frames: lowered functions' activations, C records whose locals go to the heap only when the
 *     host reads them there, which the host sees as its frames (native:frames) and through which it
 *     runs a lowered function (native:run);
 *   - the host's answers finished: a value, an exception, a call of a code (run by its lowered
 *     function when there is one, else by the host), a question about the frames, a warning;
 *   - plans, the fast paths of operations the host computes (a plan language of its own, below),
 *     checked by a guard on the operand and the versions of the heap's containers they depend on,
 *     seen once while the heap's watch epoch holds;
 *   - the fast paths the heap's declared representations allow (a dict's entry, a list's item,
 *     the loops' own iterators over a range or a list, displays);
 *   - the heap's collection at lowered code's safepoints, from the lane's roots and the host's;
 *   - the loader: a module's code lowered, compiled once per content (by the SHA-256 of the
 *     interface and the text) and loaded, its functions registered, its entry run.
 * The lane's own singletons of the value word, which every interface declares: NONE (an operation's
 * answer of no value, the frame of no code's parts), TRUE and FALSE (truths), UNBOUND (a slot never
 * written) and EXHAUSTED (an iterator's end).
 * Included inside the host's instance translation unit, after the compiled host, rc_cetta_bridge.h,
 * rc_metta_ops.h, rc_metta_effects.h and the heap's operations (mutstore_metta_ops.h).
 * Label: trusted (the plans' actions are the heap's operations; every condition is the plan's). */
#ifndef RC_NATIVE_LANE_H
#define RC_NATIVE_LANE_H

#include <dirent.h>
#include <dlfcn.h>
#include <limits.h>
#include <spawn.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "native/compiled_pipeline.h"
#include "src/library_fs.h"
#include "src/string_ops.h"
#include "src/native_sha256.h"

extern char **environ;

/* a lowered function, registered by its code */
typedef struct NhFnEntry {
    Atom *code_atom;
    NativeFn fn;
    Atom *const *consts;
    Atom *const *spans;
    uint8_t fast_call;
    uint32_t key;               /* nh_code_key of its code */
    struct NhFnEntry *next;     /* the next entry of its key's bucket */
} NhFnEntry;

enum { NH_NSINGLETONS = 16 };

/* a module that runs on the machine until its machine cost passes its compile cost (nh_tier_*) */
enum { NH_TIER_MACHINE, NH_TIER_DUE, NH_TIER_COMPILING, NH_TIER_DONE };
typedef struct NhTier {
    char *entry;                /* its compiled-modules cache entry */
    Atom *code;                 /* its code, read from its entry when it is lowered (an exec'd text's,
                                   given at its note: its entry keeps none until it is lowered) */
    bool text;                  /* an exec'd text's: found by its codes (nh_text_tier), its file none */
    char *path; size_t path_len;/* its file, as its codes name it (c:src PATH LINE) */
    uint64_t spent;             /* its machine cost in the runs before (ENTRY.cost), instructions */
    uint64_t calls;             /* its functions' calls on the machine in this run (its body one) */
    uint64_t cost;              /* its expected compile cost, instructions */
    int state;
    pid_t pid;                  /* COMPILING: the compiler's process; 0 when another run's compiles it */
    char *so_path;              /* COMPILING: the object, bound to the tables below when it is there */
    char *c_path, *so_tmp, *root;   /* DUE: its C, written, compiled at the run's end */
    Atom **consts, **spans; size_t n_spans;
} NhTier;

/* a code of an exec'd text that is tiered: its key (nh_text_key), its tier's index, its atom */
typedef struct NhTextCode { uint32_t key; uint32_t tier; Atom *code; struct NhTextCode *next; } NhTextCode;
enum { NH_TEXT_KEYS = 256 };

/* the native lane's state for one run */
struct NativeVM {
    CettaMutStore *st;          /* the heap the host keeps (&py-store) */
    Arena *A;                   /* its arena: the atoms lowered code holds */
    NativeFrame *native_top;    /* the innermost frame of lowered code */
    RcPtrMap fns;               /* code atom -> NhFnEntry */
    NhFnEntry **by_key;         /* the entries by nh_code_key, chained; n_keys buckets (a power of 2) */
    size_t n_keys;
    NhFnEntry **entries; size_t n_entries, cap_entries;
    void **dl; size_t n_dl, cap_dl;
    Atom ***tables; size_t n_tables, cap_tables;
    NativeWord singleton_word[NH_NSINGLETONS];  /* the singletons, and the atom each is written as */
    Atom *singleton_atom[NH_NSINGLETONS];
    uint32_t n_singletons;
    Atom *small_ints[1152];     /* -128 .. 1023 */
    struct NhPlan *plans;       /* every plan made, freed with the run */
    struct NhIter *iters;       /* the for loops' own iterators, a stack, (LOOP-ITERATOR K) */
    uint32_t n_iters, cap_iters;
    uint32_t host_depth;        /* calls of the compiled host in progress below */
    Atom *last_ns;              /* the namespace last read as a dict, and its dict's id */
    uint64_t last_ns_id;
    uint32_t epoch;             /* the heap's collections so far (a collection reuses ids) */
    size_t gc_threshold;
    NhFnEntry *fn_block;        /* the block the next function entry is made in */
    size_t fn_block_used;
    uint32_t bound;             /* the modules bound so far: a code found to have no lowered function
                                   is looked for again after another is bound */
    bool image_pending;         /* the prelude's image keeps tables not bound yet (nh_fn_to_run) */
    uint32_t image_calls;       /* the calls of codes with no lowered function run on the machine so far */
    uint32_t image_token;       /* the image's lazy root, taken (mutstore_root_take_lazy_sym) */
    RcPtrMap span_src;          /* a span table made on demand -> the object's positions (nh_span) */
    NhTier *tiers; size_t n_tiers, cap_tiers;   /* the modules on the machine, tiered (nh_tier_*) */
    NhTier *tier_last;          /* the tier (or none) of the file the last call named, its bytes */
    char tier_last_buf[256];
    size_t tier_last_len;
    bool tier_last_ok;
    uint32_t tier_ticks, compiling;
    Atom *cell_head;            /* the head of a cell, (CELL ID) */
    struct NhTextCode **text_codes; /* the codes of the exec'd texts tiered, by their keys (NH_TEXT_KEYS) */
    size_t n_text_codes;
    int64_t tick_last_id;       /* the callee a tick last counted, while the epoch is tick_last_epoch: */
    uint32_t tick_last_epoch, tick_last_tier;   /* its tier's index plus one, or 0 */
    Atom **pins; uint32_t n_pins, cap_pins;    /* what a with being run keeps (its manager, or its bound
                                                  __exit__), roots of the heap's collection */
    Atom *empty_tuple;          /* the empty tuple, a call's *args when it passes none */
    uint64_t builtins_id, prelude_id;   /* the builtins' namespace and the prelude's globals (the
                                           heap's roots builtins and prelude), 0 until there */
};
enum { NH_FN_BLOCK = 256 };

/* A for loop's own iterator: the lowering proves which temporaries only a for loop iterates and
 * asks for_iter and for_next for them, so the iterator of a range (a counter) or of a list (a
 * cursor over its items as they are at each step) lives here instead of in the heap, on a stack
 * whose part above a frame's beginning (its iters_mark) goes when the frame ends (a loop left by
 * break or an exception), and whose top goes when its loop is done. */
typedef struct NhIter {
    uint8_t kind;               /* 0 done, 1 a counter from A by S while before B, 2 a cursor at A of the vector VEC */
    int64_t a, b, s;
    uint64_t vec;
    Atom *atom;                 /* (LOOP-ITERATOR K) */
} NhIter;

static NativeVM *nh_vm;
/* the runtime's table, the declaration's operations (defined after this header) */
static const NativeRuntime nh_rt;

/* a call of the compiled host from lowered code's side (the heap is not collected while one runs:
 * its terms in progress are not among the collector's roots) */
static inline T *nh_call(int judgment, T **args) {
    NativeVM *vm = nh_vm;
    if (vm) vm->host_depth++;
    T *r = rc_call(judgment, args);
    if (vm) vm->host_depth--;
    return r;
}

/* a code's key: its name's, qualified name's and source position's hashes (a code of the core,
 * (c:code NAME QUALNAME ARGS NSLOTS CELLS FREES FLAGS BODY SOURCE)), which few codes share and which
 * cost little to hash */
static uint32_t nh_code_key(const Atom *code) {
    if (!code || code->kind != ATOM_EXPR || code->expr.len != 10u) return 0u;
    uint32_t h = atom_hash(code->expr.elems[1]);
    h = h * 0x9e3779b1u ^ atom_hash(code->expr.elems[2]);
    return h * 0x85ebca6bu ^ atom_hash(code->expr.elems[9]);
}
/* the lowered function of a code object: the heap keeps its own copy of a function's code, equal
 * to the module's, and a call may be given a copy made for it, so a code is found by its structure
 * among the entries of its key, each copy remembered by its address; a code found to have none is
 * remembered with the count of modules bound then (an odd word, no entry's address), and looked
 * for again once another is bound */
static NhFnEntry *nh_fn_of(NativeVM *vm, const Atom *code) {
    if (!code) return NULL;
    NhFnEntry *e = (NhFnEntry *)rc_ptr_get(&vm->fns, code);
    uintptr_t none = ((uintptr_t)vm->bound << 1) | 1u;
    if (e && ((uintptr_t)e & 1u) == 0u) return e;
    if (e && (uintptr_t)e == none) return NULL;
    e = NULL;
    if (vm->by_key) {
        uint32_t k = nh_code_key(code);
        for (NhFnEntry *c = vm->by_key[k & (vm->n_keys - 1u)]; c && !e; c = c->next)
            if (c->key == k && atom_eq(c->code_atom, (Atom *)code)) e = c;
    }
    rc_ptr_put(&vm->fns, code, e ? (void *)e : (void *)none);
    return e;
}
/* the lowered function that runs CODE.  Binding the prelude's object to its image's tables is an
 * optimization that must pay for itself: it costs about NH_BIND_COST instructions (the tables read,
 * the object loaded, its functions registered), and each call of the prelude it moves off the
 * machine saves at least the machine's cost of a call, NH_MACHINE_CALL (a two-line function's).  So
 * the calls of codes that have no function run on the machine, as they did, until they have spent
 * the binding's cost, then the object is bound.  Every such call counts, whoever makes it: lowered
 * code's own (nh_finish) and the host's for it (native:run: the __next__ of a for, a special
 * method, a callback) */
enum { NH_BIND_COST = 700000, NH_MACHINE_CALL = 24000, NH_BIND_AFTER = NH_BIND_COST / NH_MACHINE_CALL + 1 };
static bool nh_bind_image_now(NativeVM *vm);
static NhFnEntry *nh_fn_to_run(NativeVM *vm, const Atom *code) {
    NhFnEntry *e = nh_fn_of(vm, code);
    if (e || !vm->image_pending || ++vm->image_calls < NH_BIND_AFTER || !nh_bind_image_now(vm))
        return e;
    return nh_fn_of(vm, code);
}

/* ---- the host's vocabulary, found by name ---- */

static int nh_host[NH_HOSTS], nh_term[NH_TERMS], nh_ctor[NH_CTORS > 0 ? NH_CTORS : 1];
static int nh_bop[sizeof native_binary_names / sizeof native_binary_names[0]],
    nh_cmp[sizeof native_compare_names / sizeof native_compare_names[0]],
    nh_uop[sizeof native_unary_names / sizeof native_unary_names[0]];

/* the singletons' forms (NH_SINGLETON_FORMS): an expression of one symbol (its constructor), a
 * boolean, a symbol (by its id) */
enum { NH_FORM_EXPRESSION, NH_FORM_BOOL, NH_FORM_SYMBOL };
typedef struct { uint64_t code; int form; const char *name; int written; } NhSingletonForm;
static const NhSingletonForm nh_forms[] = {NH_SINGLETON_FORMS};
enum { NH_NFORMS = sizeof nh_forms / sizeof nh_forms[0] };
static NativeWord nh_form_word[NH_NFORMS];
static int nh_form_ctor[NH_NFORMS];
static SymbolId nh_form_sym[NH_NFORMS];

/* the plan language (below) and the representations, as symbols */
static SymbolId nh_s_plan, nh_s_plan_none, nh_s_guard_field, nh_s_guard_is, nh_s_guard_form, nh_s_act_own,
    nh_s_act_method, nh_s_act_put_own, nh_s_act_unbound, nh_s_act_call, nh_s_act_construct, nh_s_act_no_init,
    nh_s_act_getter, nh_s_act_slot, nh_s_act_put_slot, nh_s_act_with, nh_s_act_builtin, nh_s_act_host_call, nh_s_py_true,
    nh_s_b_len, nh_s_b_isinstance, nh_s_b_cetta_isinstance, nh_s_rep_bytes, nh_s_rep_object, nh_s_rep_object_class,
    nh_s_fb_value, nh_s_dict, nh_s_rep_dict, nh_s_rep_list, nh_s_rep_host_only, nh_s_rep_range, nh_s_rep_iter,
    nh_s_rep_tuple, nh_s_rep_cell;

static bool nh_ctor_of(int *slot, const char *name, uint32_t arity) {
    if ((*slot = rc_bridge_lookup(symbol_intern_cstr(g_symbols, name), arity, 1u)) < 0) {
        fprintf(stderr, NH_FAULT_TYPE ": the compiled host has no constructor %s/%u\n", name, arity);
        return false;
    }
    return true;
}

static bool nh_init_names(void) {
    for (int i = 0; i < NH_HOSTS; i++)
        if ((nh_host[i] = rc_bridge_judgment_of(nh_host_name[i])) < 0) {
            fprintf(stderr, NH_FAULT_TYPE ": the compiled host has no function %s\n", nh_host_name[i]);
            return false;
        }
    for (int i = 0; i < NH_TERMS; i++)
        if (!nh_ctor_of(&nh_term[i], nh_term_name[i], nh_term_arity[i])) return false;
    static const struct { const char *name; uint32_t arity; } decls[] = {NH_CTOR_DECLS};
    for (size_t i = 0; i < sizeof decls / sizeof decls[0]; i++)
        if (!nh_ctor_of(&nh_ctor[i], decls[i].name, decls[i].arity)) return false;
    for (size_t i = 0; i < sizeof nh_bop / sizeof nh_bop[0]; i++)
        if (!nh_ctor_of(&nh_bop[i], native_binary_names[i], 0u)) return false;
    for (size_t i = 0; i < sizeof nh_cmp / sizeof nh_cmp[0]; i++)
        if (!nh_ctor_of(&nh_cmp[i], native_compare_names[i], 0u)) return false;
    for (size_t i = 0; i < sizeof nh_uop / sizeof nh_uop[0]; i++)
        if (!nh_ctor_of(&nh_uop[i], native_unary_names[i], 0u)) return false;
    for (int i = 0; i < NH_NFORMS; i++) {
        nh_form_word[i] = NH_SINGLETON_WORD(nh_forms[i].code);
        nh_form_ctor[i] = -1;
        nh_form_sym[i] = SYMBOL_ID_NONE;
        if (nh_forms[i].form == NH_FORM_EXPRESSION && !nh_ctor_of(&nh_form_ctor[i], nh_forms[i].name, 0u)) return false;
        if (nh_forms[i].form == NH_FORM_SYMBOL) nh_form_sym[i] = symbol_intern_cstr(g_symbols, nh_forms[i].name);
    }
    nh_s_plan = symbol_intern_cstr(g_symbols, "plan");
    nh_s_plan_none = symbol_intern_cstr(g_symbols, "plan:none");
    nh_s_guard_field = symbol_intern_cstr(g_symbols, "guard:field");
    nh_s_guard_is = symbol_intern_cstr(g_symbols, "guard:is");
    nh_s_guard_form = symbol_intern_cstr(g_symbols, "guard:form");
    nh_s_act_own = symbol_intern_cstr(g_symbols, "act:own");
    nh_s_act_method = symbol_intern_cstr(g_symbols, "act:method");
    nh_s_act_put_own = symbol_intern_cstr(g_symbols, "act:put-own");
    nh_s_act_unbound = symbol_intern_cstr(g_symbols, "act:unbound");
    nh_s_act_call = symbol_intern_cstr(g_symbols, "act:call");
    nh_s_act_construct = symbol_intern_cstr(g_symbols, "act:construct");
    nh_s_act_no_init = symbol_intern_cstr(g_symbols, "act:no-init");
    nh_s_act_getter = symbol_intern_cstr(g_symbols, "act:getter");
    nh_s_act_slot = symbol_intern_cstr(g_symbols, "act:slot");
    nh_s_act_put_slot = symbol_intern_cstr(g_symbols, "act:put-slot");
    nh_s_act_with = symbol_intern_cstr(g_symbols, "act:with");
    nh_s_act_builtin = symbol_intern_cstr(g_symbols, "act:builtin");
    nh_s_act_host_call = symbol_intern_cstr(g_symbols, "act:host-call");
    nh_s_b_len = symbol_intern_cstr(g_symbols, "len");
    nh_s_b_isinstance = symbol_intern_cstr(g_symbols, "isinstance");
    nh_s_b_cetta_isinstance = symbol_intern_cstr(g_symbols, "_cetta_isinstance");
    nh_s_rep_bytes = symbol_intern_cstr(g_symbols, NH_REP_BYTES);
    nh_s_rep_object = symbol_intern_cstr(g_symbols, NH_REP_OBJECT);
    nh_s_rep_object_class = symbol_intern_cstr(g_symbols, NH_REP_OBJECT_CLASS);
    nh_s_py_true = symbol_intern_cstr(g_symbols, "py:True");
    nh_s_fb_value = symbol_intern_cstr(g_symbols, "fb:value");
    nh_s_dict = symbol_intern_cstr(g_symbols, "dict");
    nh_s_rep_dict = symbol_intern_cstr(g_symbols, NH_REP_DICT);
    nh_s_rep_list = symbol_intern_cstr(g_symbols, NH_REP_LIST);
    nh_s_rep_host_only = symbol_intern_cstr(g_symbols, NH_REP_HOST_ONLY);
    nh_s_rep_range = symbol_intern_cstr(g_symbols, NH_REP_RANGE);
    nh_s_rep_iter = symbol_intern_cstr(g_symbols, NH_REP_LOOP_ITERATOR);
    nh_s_rep_tuple = symbol_intern_cstr(g_symbols, NH_REP_TUPLE);
    nh_s_rep_cell = symbol_intern_cstr(g_symbols, NH_REP_CELL);
    return true;
}
/* the names resolved once: every block that answers with the lane's terms asks this first, the
 * machine's run (no lane) too */
static bool nh_lane_named;
static bool nh_named(void) {
    if (!nh_lane_named) {
        if (!nh_init_names()) return false;
        nh_lane_named = true;
    }
    return true;
}

static inline T *nh_nul(int c) { return RC_NUL_symbolic(c); }
static inline bool nh_is(const T *t, int c) { return RC_IS_HEAP(t) && t->tag == (uint16_t)c; }
static inline bool nh_is_term(const T *t, int role) { return nh_is(t, nh_term[role]); }

/* ---- values: the value word, the host's terms, the heap's atoms ---- */

static Atom *nh_atom_of_nv(NativeVM *vm, NativeWord v);

/* the word's value as a term of the host: a singleton as it is written */
static T *nh_t(NativeVM *vm, NativeWord v) {
    if (nw_is_int(v)) return rc_bridge_mk_int(nw_to_i64(v));
    if (!nw_is_atom(v)) {
        for (int i = 0; i < NH_NFORMS; i++) {
            if (nh_form_word[i] != v || !nh_forms[i].written) continue;
            if (nh_forms[i].form == NH_FORM_EXPRESSION) return nh_nul(nh_form_ctor[i]);
            if (nh_forms[i].form == NH_FORM_BOOL) return rc_bridge_mk_bool(nh_forms[i].name[0] == 't');
        }
    }
    (void)vm;
    return rc_metta_lift(nw_atom_ptr(v));
}
/* a term of the host as the word */
static NativeWord nh_nv(NativeVM *vm, T *t) {
    int64_t i;
    bool b;
    if (rc_atoms_int_of(t, (uint16_t)rc_bridge_c_int, &i) && nw_fits_i64(i)) return nw_from_i64(i);
    if (rc_atoms_bool_of(t, &b)) {
        for (int k = 0; k < NH_NFORMS; k++)
            if (nh_forms[k].form == NH_FORM_BOOL && (nh_forms[k].name[0] == 't') == b) return nh_form_word[k];
    }
    if (RC_IS_HEAP(t) && t->n == 0u && !(t->flags & RC_FLAG_BYTES)) {
        for (int k = 0; k < NH_NFORMS; k++)
            if (nh_forms[k].form == NH_FORM_EXPRESSION && t->tag == (uint16_t)nh_form_ctor[k]) return nh_form_word[k];
    }
    return nw_from_atom_ptr(rc_metta_lower(vm->A, t));
}
/* an atom of the heap as the word (a slot's content, a constant of the module) */
static inline NativeWord nh_nv_of_atom(NativeVM *vm, Atom *a) {
    if (!a) return NW_UNBOUND;   /* a slot never written */
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_INT && nw_fits_i64(a->ground.ival))
        return nw_from_i64(a->ground.ival);
    for (uint32_t k = 0; k < vm->n_singletons; k++)
        if (a == vm->singleton_atom[k]) return vm->singleton_word[k];
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_BOOL) {
        for (int k = 0; k < NH_NFORMS; k++)
            if (nh_forms[k].form == NH_FORM_BOOL && (nh_forms[k].name[0] == 't') == a->ground.bval) return nh_form_word[k];
    }
    if (a->kind == ATOM_SYMBOL) {
        for (int k = 0; k < NH_NFORMS; k++)
            if (nh_forms[k].form == NH_FORM_SYMBOL && atom_symbol_current_id(a) == nh_form_sym[k]) return nh_form_word[k];
    }
    if (a->kind == ATOM_EXPR && a->expr.len == 1u && a->expr.elems[0]->kind == ATOM_SYMBOL)
        return nh_nv(vm, rc_metta_lift(a));
    return nw_from_atom_ptr(a);
}
static Atom *nh_atom_of_nv(NativeVM *vm, NativeWord v) {
    if (nw_is_int(v)) {
        int64_t n = nw_to_i64(v);
        if (n >= -128 && n < 1024) {
            Atom **slot = &vm->small_ints[n + 128];
            if (!*slot) *slot = atom_int(vm->A, n);
            return *slot;
        }
        return atom_int(vm->A, n);
    }
    if (nw_is_atom(v)) return nw_atom_ptr(v);
    for (uint32_t k = 0; k < vm->n_singletons; k++)
        if (vm->singleton_word[k] == v) return vm->singleton_atom[k];
    return rc_metta_lower(vm->A, nh_t(vm, v));
}
/* the singletons' atoms, each as it is written, made once */
static void nh_vm_singletons(NativeVM *vm) {
    vm->n_singletons = 0;
    for (int k = 0; k < NH_NFORMS && vm->n_singletons < NH_NSINGLETONS; k++) {
        if (!nh_forms[k].written) continue;
        vm->singleton_word[vm->n_singletons] = nh_form_word[k];
        vm->singleton_atom[vm->n_singletons++] = rc_metta_lower(vm->A, nh_t(vm, nh_form_word[k]));
    }
}
static inline T *nh_const(NativeVM *vm, NativeWord v) { return rc_mk1((uint16_t)nh_term[NH_T_CONST], nh_t(vm, v)); }
/* (CONS (CONST V0) .. (NIL)) */
static T *nh_const_list(NativeVM *vm, const NativeWord *items, int n) {
    T *l = nh_nul(nh_term[NH_T_NIL]);
    for (int i = n; i-- > 0;) l = rc_mk2((uint16_t)nh_term[NH_T_CONS], nh_const(vm, items[i]), l);
    return l;
}

/* ---- frames ---- */

/* a frame of lowered code begins and ends: the iterators its loops made go with it */
static void nh_frame_push(NativeVM *vm, NativeFrame *nf) {
    nf->prev = vm->native_top;
    vm->native_top = nf;
    nf->iters_mark = vm->n_iters;
}
static void nh_frame_pop(NativeVM *vm, NativeFrame *nf) {
    vm->native_top = nf->prev;
    vm->n_iters = nf->iters_mark;
}

/* the frame's locals in the heap (made once; lowered code writes them through afterwards) */
static uint64_t nh_frame_materialize(NativeVM *vm, NativeFrame *nf) {
    if (nf->locals_id != 0u) return nf->locals_id;
    uint64_t lid = 0;
    if (!mutstore_vec_filled(vm->st, (size_t)nf->nslots, nh_atom_of_nv(vm, NW_UNBOUND), &lid)) abort();
    if (nf->locals_nv)
        for (uint32_t i = 0; i < nf->nslots; i++)
            if (nf->locals_nv[i] != NW_UNBOUND)
                (void)mutstore_vec_set(vm->st, lid, (size_t)i, nh_atom_of_nv(vm, nf->locals_nv[i]));
    nf->locals_id = lid;
    return lid;
}
static void nh_frame_sync_from_vec(NativeVM *vm, NativeFrame *nf) {
    if (!nf->locals_nv || nf->locals_id == 0u) return;
    for (uint32_t i = 0; i < nf->nslots; i++) {
        Atom *v = NULL;
        nf->locals_nv[i] = mutstore_vec_get(vm->st, nf->locals_id, (size_t)i, &v) ? nh_nv_of_atom(vm, v) : NW_UNBOUND;
    }
}
/* (FRAME LOCALS GLOBALS NAMESPACE CODE); LOCALS 0 when the operation reads none of them */
static T *nh_frame(NativeVM *vm, NativeFrame *nf, bool locals) {
    uint64_t lid = locals ? nh_frame_materialize(vm, nf) : nf->locals_id;
    return rc_mk4((uint16_t)nh_term[NH_T_FRAME], rc_bridge_mk_int((int64_t)lid), rc_metta_lift(nf->g),
                  rc_metta_lift(nf->ns), rc_metta_lift(nf->code_atom));
}
/* the operation's frame NF, the innermost when NF is NULL, or a frame of no code when there is none */
static T *nh_frame_of(NativeVM *vm, NativeFrame *nf, bool locals) {
    NativeFrame *f = nf ? nf : vm->native_top;
    if (f) return nh_frame(vm, f, locals);
    T *none = nh_t(vm, NW_NONE);
    return rc_mk4((uint16_t)nh_term[NH_T_FRAME], rc_bridge_mk_int(0), none, none, none);
}
/* the span a frame stands at: its table's entry, made from the object's positions the first time it
 * is read when the table is made on demand (nh_bind_object) */
static Atom *nh_span_at(NativeVM *vm, Atom *const *spans, int32_t k) {
    Atom *a = spans[k];
    if (a) return a;
    const long long *pos = (const long long *)rc_ptr_get(&vm->span_src, spans);
    if (!pos) return NULL;
    Atom *el[5] = {atom_symbol(vm->A, "c:span"), atom_int(vm->A, pos[4 * k]), atom_int(vm->A, pos[4 * k + 1]),
                   atom_int(vm->A, pos[4 * k + 2]), atom_int(vm->A, pos[4 * k + 3])};
    a = atom_expr(vm->A, el, 5u);
    ((Atom **)spans)[k] = a;
    return a;
}
static T *nh_span(NativeFrame *nf) {
    Atom *a = (nf->cur_span >= 0 && nf->spans && nh_vm) ? nh_span_at(nh_vm, nf->spans, nf->cur_span) : NULL;
    return a ? rc_metta_lift(a) : nh_nul(nh_term[NH_T_NO_SPAN]);
}
/* where the frame stands: its line's mark, below it the frames of lowered code after it */
static T *nh_k(NativeFrame *nf, int64_t below) {
    return rc_mk2((uint16_t)nh_term[NH_T_WHERE], nh_span(nf),
                  rc_mk1((uint16_t)nh_term[NH_T_NATIVE], rc_bridge_mk_int(below)));
}
/* the depth of a frame of lowered code (0 the innermost) */
static int64_t nh_depth(NativeVM *vm, NativeFrame *nf) {
    int64_t d = 0;
    for (NativeFrame *f = vm->native_top; f && f != nf; f = f->prev) d++;
    return d;
}
static T *nh_where(NativeVM *vm, NativeFrame *nf) {
    NativeFrame *f = nf ? nf : vm->native_top;
    return nh_k(f, nh_depth(vm, f) + 1);
}

/* native:frames D: the frames of lowered code from depth D, innermost first, as (FRAME-ENTRY FRAME SPAN) */
static T *rc_host_native_frames_1(T *dv) {
    NativeVM *vm = nh_vm;
    int64_t d = 0;
    if (!vm || !rc_atoms_int_of(dv, (uint16_t)rc_bridge_c_int, &d) || d < 0) return rc_bridge_empty_expr();
    NativeFrame *f = vm->native_top;
    for (int64_t i = 0; f && i < d; i++) f = f->prev;
    size_t n = 0;
    for (NativeFrame *g = f; g; g = g->prev) n++;
    T **items = (T **)malloc((n ? n : 1u) * sizeof *items);
    if (!items) abort();
    size_t i = 0;
    for (NativeFrame *g = f; g; g = g->prev)
        items[i++] = rc_mk2((uint16_t)nh_term[NH_T_FRAME_ENTRY], nh_frame(vm, g, true), nh_span(g));
    T *r = rc_metta_expression(NULL, items, (uint32_t)n);
    free(items);
    return r;
}

/* native:run FRAME: the call FRAME was made for, run by the lowered function of its code:
 * (VALUE V) or (ERROR E); (NO-CODE) when its code was not lowered */
static NativeRet nh_run_native(NativeVM *vm, NhFnEntry *ent, T *frame);
static T *rc_host_native_run_1(T *frame) {
    if (!nh_named()) return NULL;
    NativeVM *vm = nh_vm;
    if (!vm || !nh_is_term(frame, NH_T_FRAME)) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    NhFnEntry *ent = nh_fn_to_run(vm, rc_metta_lower(vm->A, frame->k[3]));
    if (!ent) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    NativeRet r = nh_run_native(vm, ent, frame);
    if (native_is_ok(r)) return rc_mk1((uint16_t)nh_term[NH_T_VALUE], nh_t(vm, r.nv));
    return rc_mk1((uint16_t)nh_term[NH_T_ERROR], rc_metta_lift(r.outcome.term));
}

/* ---- the host's answers, finished ---- */

/* the runtime's fault (NH_FAULT_TYPE) with MSG, as the host makes its own exceptions */
static NativeRet nh_sys_err(NativeVM *vm, const char *msg) {
    T *args[2] = {rc_bridge_mk_cstr(NH_FAULT_TYPE), rc_bridge_mk_cstr(msg)};
    T *r = nh_host[NH_H_EXC] >= 0 ? nh_call(nh_host[NH_H_EXC], args) : NULL;
    if (r && r != RC_STOPPED) return native_err(rc_metta_lower(vm->A, r));
    fprintf(stderr, NH_FAULT_TYPE ": %s\n", msg);
    exit(70);
}

/* an answer of the host (VALUE V), (ERROR E), (CALL CODE FRAME), (WANT-FRAME D),
 * (WARN CATEGORY MESSAGE V), finished in the frame NF (NULL: the innermost) */
static NativeRet nh_finish(NativeVM *vm, NativeFrame *nf, T *r) {
    for (;;) {
        if (!r || r == RC_STOPPED || !RC_IS_HEAP(r)) return nh_sys_err(vm, "a call from lowered code had no value");
        if (nh_is_term(r, NH_T_VALUE)) return native_ok(nh_nv(vm, r->k[0]));
        if (nh_is_term(r, NH_T_ERROR)) return native_err(rc_metta_lower(vm->A, r->k[0]));
        if (nh_is_term(r, NH_T_CALL)) {
            T *code = r->k[0], *frame = r->k[1];
            Atom *ca = rc_metta_lower(vm->A, code);
            NhFnEntry *ent = nh_fn_to_run(vm, ca);
            if (ent) return nh_run_native(vm, ent, frame);
            if (!nh_is_term(code, NH_T_CODE)) return nh_sys_err(vm, "a call of no code");
            T *a[2] = {code->k[NH_CODE_BODY], frame};
            r = nh_call(nh_host[NH_H_RUN_TO_VALUE], a);
            continue;
        }
        NativeFrame *f = nf ? nf : vm->native_top;
        if (nh_is_term(r, NH_T_WANT_FRAME)) {
            if (!f) return nh_sys_err(vm, "no frame of lowered code");
            T *a[3] = {r->k[0], nh_frame(vm, f, true), nh_k(f, nh_depth(vm, f) + 1)};
            r = nh_call(nh_host[NH_H_FRAME_AT], a);
            continue;
        }
        if (nh_is_term(r, NH_T_WARN)) {
            T *v = r->k[2];
            if (f) {
                T *a[4] = {r->k[0], r->k[1], nh_frame(vm, f, true), nh_k(f, nh_depth(vm, f) + 1)};
                T *w = nh_call(nh_host[NH_H_WARN_AT], a);
                if (w && w != RC_STOPPED && nh_is_term(w, NH_T_ERROR)) { r = w; continue; }
            }
            r = v;   /* the operation's own answer, after its warning */
            continue;
        }
        return nh_sys_err(vm, "unexpected runtime result in lowered code");
    }
}

/* the host's ROLE asked on ARGS, its answer finished */
static NativeRet nh_ask(NativeVM *vm, NativeFrame *nf, int role, T **args) {
    return nh_finish(vm, nf, nh_call(nh_host[role], args));
}
#define NH_BEGIN RcRegion nh_rg_ = rc_region_begin()
#define NH_END(x) do { NativeRet nh_out_ = (x); (void)rc_region_end(&nh_rg_, NULL); return nh_out_; } while (0)

/* a core operation OP evaluated in the frame NF (the innermost when NULL) */
static NativeRet nh_eval_in(NativeVM *vm, NativeFrame *nf, T *op, bool locals) {
    T *a[2] = {op, nh_frame_of(vm, nf, locals)};
    return nh_ask(vm, nf, NH_H_EVAL, a);
}
/* a core atom read in the frame NF */
static NativeRet nh_atom_in(NativeVM *vm, NativeFrame *nf, T *atom, bool locals) {
    T *a[2] = {atom, nh_frame_of(vm, nf, locals)};
    return nh_ask(vm, nf, NH_H_ATOM, a);
}
/* a store's or a delete's answer: the frame (done), (VIA OPERATION FRAME) (the operation a store to
 * a namespace that is not exactly a dict is, evaluated), or an answer */
static NativeRet nh_stored(NativeVM *vm, NativeFrame *nf, T *r) {
    if (nh_is_term(r, NH_T_FRAME)) return native_ok(NW_NONE);
    if (nh_is_term(r, NH_T_VIA)) {
        T *b[2] = {r->k[0], r->k[1]};
        NativeRet out = nh_ask(vm, nf, NH_H_EVAL, b);
        return native_is_ok(out) ? native_ok(NW_NONE) : out;
    }
    return nh_finish(vm, nf, r);
}
/* the target TARGET given the value V in the frame NF */
static NativeRet nh_store_in(NativeVM *vm, NativeFrame *nf, T *target, T *v, bool locals) {
    T *a[3] = {target, v, nh_frame_of(vm, nf, locals)};
    return nh_stored(vm, nf, nh_call(nh_host[NH_H_STORE], a));
}
/* the target TARGET deleted in the frame NF */
static NativeRet nh_delete_in(NativeVM *vm, NativeFrame *nf, T *target, bool locals) {
    T *a[2] = {target, nh_frame_of(vm, nf, locals)};
    return nh_stored(vm, nf, nh_call(nh_host[NH_H_DELETE], a));
}
/* a truth: (TRUE), (FALSE), or an answer */
static NativeRet nh_truth_ask(NativeVM *vm, NativeFrame *nf, int role, T **args) {
    T *r = nh_call(nh_host[role], args);
    if (nh_is_term(r, NH_T_TRUE)) return native_ok(NW_TRUE);
    if (nh_is_term(r, NH_T_FALSE)) return native_ok(NW_FALSE);
    return nh_finish(vm, nf, r);
}
/* the exception the host answers, DFLT when it answers none */
static Atom *nh_exception_ask(NativeVM *vm, int role, T **args, Atom *dflt) {
    T *r = nh_call(nh_host[role], args);
    return (r && r != RC_STOPPED) ? rc_metta_lower(vm->A, r) : dflt;
}
/* a context manager entered: (VALUE (ENTERED EXIT V)), its exit in *EXIT_OUT, or an answer */
static NativeRet nh_enter_ask(NativeVM *vm, NativeFrame *nf, int role, T **args, Atom **exit_out) {
    T *r = nh_call(nh_host[role], args);
    if (nh_is_term(r, NH_T_VALUE) && nh_is_term(r->k[0], NH_T_ENTERED)) {
        *exit_out = rc_metta_lower(vm->A, r->k[0]->k[0]);
        return native_ok(nh_nv(vm, r->k[0]->k[1]));
    }
    return nh_finish(vm, nf, r);
}
/* and left: when EXC (the exception it was left with, or NULL) is suppressed, a true answer */
static NativeRet nh_leave_ask(NativeVM *vm, NativeFrame *nf, int role, T **args, Atom *exc, bool *suppress_out) {
    *suppress_out = false;
    NativeRet out = nh_ask(vm, nf, role, args);
    if (native_is_ok(out)) {
        *suppress_out = exc && out.nv == NW_TRUE;
        out = native_ok(*suppress_out ? NW_TRUE : NW_FALSE);
    }
    return out;
}

/* a lowered function called with the frame the call made (its locals in the heap) */
static NativeRet nh_run_native(NativeVM *vm, NhFnEntry *ent, T *frame) {
    int64_t lid = 0;
    if (!nh_is_term(frame, NH_T_FRAME) || !rc_atoms_int_of(frame->k[0], (uint16_t)rc_bridge_c_int, &lid))
        return nh_sys_err(vm, "a call's frame is no frame");
    Atom *g = rc_metta_lower(vm->A, frame->k[1]);
    Atom *ns = rc_metta_lower(vm->A, frame->k[2]);
    return ent->fn(vm, &nh_rt, ent->consts, ent->spans, g, ns, ent->code_atom, 0, NULL, NULL, (uint64_t)lid);
}

/* ---- plans: what an operation does without the host ----
 * The host makes a plan for an operation's operands (its plan-getattr, -setattr, -method, -call:
 * (plan GUARD DEPS ACTION) or (plan:none)); the operation keeps it in its inline cache and does its
 * action itself while the guard holds of its operands and the heap's containers DEPS keep the
 * versions they had.  The plan language:
 *   GUARD (guard:field HEAD FIELD KEY): the operand is (HEAD ID), its record's FIELD is KEY;
 *         (guard:is X): the operand is X;
 *         (guard:form): the operand has the form of the one the plan was made for (nh_shape);
 *   DEPS  the ids of the heap's keyed containers whose versions keep the plan valid;
 *   ACTION (act:own FIELD DHEAD NAME FALLBACK): the entry NAME of the dict (DHEAD ID) the record
 *         keeps in FIELD, else FALLBACK's value (fb:value V);
 *         (act:method FIELD DHEAD NAME F): that entry, else F called with the operand first;
 *         (act:put-own FIELD DHEAD NAME): the entry NAME of that dict given the value;
 *         (act:unbound F): F called with the operand first;
 *         (act:getter CALL): a property's getter, the call CALL (act:call ...), with the operand;
 *         (act:slot FIELD), (act:put-slot FIELD): the record's FIELD read (absent: the host's) or set;
 *         (act:with ENTER EXIT EXIT-CALL): a context manager entered by the call ENTER with it, and
 *         left by the function EXIT, called by EXIT-CALL with it first (with_enter, with_leave);
 *         (act:builtin NAME): the builtin function NAME (nh_builtin_call) on the operands it reads,
 *         else as (act:host-call): the callee called by the host on the values (its role call),
 *         the caller's frame not put in the heap;
 *         (act:call CODE TOTAL DEFAULTS GLOBALS CLOSURE): the lowered function of CODE called with
 *         its arguments, the defaults after them (those past TOTAL its *args tuple, when its code
 *         has one), and CLOSURE's cells for its free names;
 *         (act:construct OHEAD ((FIELD V) ...) DICT INIT): a new record (OHEAD ID) of those
 *         fields, its dict (dict FIELD DHEAD) a new keyed container, then INIT, a call
 *         (act:call ...) with it first or (act:no-init); its answer other than NONE the host's
 *         init-result-error;
 *         anything else: no action (the host does the operation).
 * A plan of no guard (plan:none) is kept against the operand's form. */

enum { NH_ACT_NONE, NH_ACT_OWN, NH_ACT_METHOD, NH_ACT_PUT_OWN, NH_ACT_UNBOUND, NH_ACT_CALL, NH_ACT_CONSTRUCT,
       NH_ACT_GETTER, NH_ACT_SLOT, NH_ACT_PUT_SLOT, NH_ACT_WITH, NH_ACT_BUILTIN, NH_ACT_HOST_CALL };
enum { NH_B_LEN, NH_B_ISINSTANCE };
enum { NH_ISI_CACHE = 8 };
enum { NH_G_FIELD, NH_G_IS, NH_G_SHAPE };

typedef struct NhPlan NhPlan;
struct NhPlan {
    NhPlan *all_next;
    uint32_t gen;                 /* the heap's collections when it was made (ids are reused after one) */
    uint8_t act, guard;
    bool fb_value, has_dict;
    SymbolId g_head, g_field;     /* (guard:field HEAD FIELD KEY) */
    Atom *key;                    /* the field's value, or the operand itself (guard:is) */
    uint64_t shape;               /* (plan:none), (guard:form): the operands' form */
    uint32_t ndeps;
    uint64_t *dep_id, *dep_ver;
    uint64_t watch_seen;          /* the heap's watch epoch when its DEPS were last seen at their versions */
    MutReadCache gcache;          /* the guard's field, by the receivers' shape */
    MutReadCache dcache;          /* own, method, put-own: the record's dict field, by its shape */
    SymbolId field, dhead;        /* own, method, put-own: the dict (DHEAD ID) the record keeps in FIELD */
    Atom *value;                  /* own: its fallback; method, unbound: the class's function */
    NhFnEntry *fn;                /* call: the lowered function, its arity, its defaults, its globals, */
    uint32_t total, ndflt;        /* and its closure's cells (NULL when it has none); whether it */
    bool star;                    /* takes *args; the count of arguments it is called with as they are */
    int32_t direct_n;             /* (TOTAL, -1 when it takes *args) */
    Atom **dflts;
    Atom *g;
    Atom *const *frees;
    SymbolId ohead, dfield, ddhead; /* construct: the instance (OHEAD ID), its dict (DDHEAD ID) in DFIELD */
    uint32_t nfields;
    SymbolId *fsym;
    Atom **fval;
    MutAddCache *fcache;          /* construct: each field's write, and the dict's after them */
    Atom *ohead_atom, *ddhead_atom;
    NhPlan *init;                 /* construct: its INIT's call, or NULL; getter: the getter's call;
                                     with: __enter__'s call */
    NhPlan *leave;                /* with: __exit__'s call (VALUE the function) */
    SymbolId slot;                /* slot, put-slot: the record's field */
    uint8_t builtin;              /* builtin: which (NH_B_*); isinstance's answers for a form and a type */
    uint8_t n_isi;
    struct { uint64_t shape; Atom *t; bool yes; } isi[NH_ISI_CACHE];
};

static inline bool nh_head_is(const Atom *a, SymbolId head, uint32_t len) {
    return a && a->kind == ATOM_EXPR && a->expr.len == len && a->expr.elems[0]->kind == ATOM_SYMBOL &&
           atom_symbol_current_id(a->expr.elems[0]) == head;
}
static inline bool nh_int_of(const Atom *a, int64_t *v) {
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_INT) return false;
    *v = a->ground.ival;
    return true;
}
static inline bool nh_sym_of(const Atom *a, SymbolId *s) {
    if (!a || a->kind != ATOM_SYMBOL) return false;
    *s = atom_symbol_current_id(a);
    return true;
}
/* (HEAD ID), ID a heap object */
static inline bool nh_ref(const Atom *a, SymbolId head, uint64_t *id) {
    int64_t v;
    if (!nh_head_is(a, head, 2u) || !nh_int_of(a->expr.elems[1], &v) || v < 0) return false;
    *id = (uint64_t)v;
    return true;
}
static inline bool nh_nv_ref(NativeWord v, SymbolId head, uint64_t *id) {
    return nw_is_atom(v) && nh_ref(nw_atom_ptr(v), head, id);
}
/* a value only the host reads: (... (HOST-ONLY ID)) */
static inline bool nh_host_only(const Atom *v) {
    return v && v->kind == ATOM_EXPR && v->expr.len == 2u && nh_head_is(v->expr.elems[1], nh_s_rep_host_only, 2u);
}
/* an operand's form, for the plans no operand of that form has */
static uint64_t nh_shape(NativeWord v) {
    if (!nw_is_atom(v)) return nw_is_int(v) ? 1u : (uint64_t)v;
    Atom *a = nw_atom_ptr(v);
    if (a->kind == ATOM_EXPR && a->expr.len > 0u && a->expr.elems[0]->kind == ATOM_SYMBOL)
        return ((uint64_t)atom_symbol_current_id(a->expr.elems[0]) << 8) | 2u;
    if (a->kind == ATOM_GROUNDED) return ((uint64_t)a->ground.gkind << 8) | 3u;
    return 4u;
}
static inline bool nh_same(const Atom *a, const Atom *b) { return a == b || (a && b && atom_eq((Atom *)a, (Atom *)b)); }

/* whether plan P holds of operand V: its guard, then its dependencies, seen once while the heap's
 * watch epoch holds (each dependency is watched: a write to one moves the epoch, and only then are
 * their versions read again).  In line at its four calls (an attribute's, a method's, a call's plan):
 * left to the compiler, whether it is depends on the size of the unit this header is compiled in (a
 * compiled host's), and a call costs class_10k 0.4M instructions */
static inline __attribute__((always_inline)) bool nh_plan_holds(NativeVM *vm, NhPlan *p, NativeWord v) {
    if (!p || p->gen != vm->epoch) return false;
    if (p->guard == NH_G_SHAPE) {
        if (p->shape != nh_shape(v)) return false;
        if (!p->ndeps) return true;
    } else if (p->guard == NH_G_IS) {
        if (!nw_is_atom(v) || !nh_same(nw_atom_ptr(v), p->key)) return false;
    } else {
        uint64_t id;
        Atom *k = NULL;
        if (!nh_nv_ref(v, p->g_head, &id) || !mutstore_rec_get_sym_cached(vm->st, id, p->g_field, &p->gcache, &k) ||
            !nh_same(k, p->key))
            return false;
    }
    uint64_t e = mutstore_watch_epoch(vm->st);
    if (p->watch_seen == e) return true;
    for (uint32_t i = 0; i < p->ndeps; i++)
        if (mutstore_keyed_version(vm->st, p->dep_id[i]) != p->dep_ver[i]) return false;
    p->watch_seen = e;
    return true;
}

static NhPlan *nh_plan_new(NativeVM *vm) {
    NhPlan *p = (NhPlan *)calloc(1u, sizeof *p);
    if (!p) abort();
    p->all_next = vm->plans;
    vm->plans = p;
    p->gen = vm->epoch;
    return p;
}
static void nh_plans_free(NativeVM *vm) {
    for (NhPlan *p = vm->plans, *n; p; p = n) {
        n = p->all_next;
        free(p->dep_id); free(p->dep_ver); free(p->dflts); free(p->fsym); free(p->fval); free(p->fcache);
        free(p);
    }
    vm->plans = NULL;
}
/* the length of a list (LCons X REST) ... (LNil); -1 when it is none */
static int64_t nh_lcons_len(const Atom *l) {
    int64_t n = 0;
    for (; l && l->kind == ATOM_EXPR && l->expr.len == 3u; l = l->expr.elems[2]) n++;
    return l && l->kind == ATOM_EXPR && l->expr.len == 1u ? n : -1;
}
/* (act:call CODE TOTAL DEFAULTS GLOBALS CLOSURE) into P; false when CODE has no lowered function to
 * call so, or CLOSURE is not one cell for each of its free names (a code of the core, (c:code NAME
 * QUALNAME ARGS NSLOTS CELLS FREES ...), ARGS (c:args NPO NP NK STAR DSTAR NAMES)) */
static bool nh_plan_call_of(NativeVM *vm, NhPlan *p, const Atom *a) {
    int64_t total;
    if (!nh_head_is(a, nh_s_act_call, 6u) || !nh_int_of(a->expr.elems[2], &total) || total < 0 || total > 15)
        return false;
    const Atom *code = a->expr.elems[1], *clo = a->expr.elems[5];
    if (code->kind != ATOM_EXPR || code->expr.len != 10u || clo->kind != ATOM_EXPR ||
        nh_lcons_len(code->expr.elems[6]) != (int64_t)clo->expr.len)
        return false;
    NhFnEntry *ent = nh_fn_of(vm, code);
    const Atom *ds = a->expr.elems[3], *args = code->expr.elems[3];
    if (!ent || !ent->fast_call || ds->kind != ATOM_EXPR || ds->expr.len > (uint32_t)total ||
        args->kind != ATOM_EXPR || args->expr.len != 7u)
        return false;
    p->star = args->expr.elems[4]->kind == ATOM_SYMBOL ? atom_symbol_current_id(args->expr.elems[4]) == nh_s_py_true
                                                        : nh_head_is(args->expr.elems[4], nh_s_py_true, 1u);
    p->direct_n = p->star ? -1 : (int32_t)total;
    p->act = NH_ACT_CALL;
    p->fn = ent;
    p->total = (uint32_t)total;
    p->ndflt = ds->expr.len;
    p->dflts = (Atom **)malloc((p->ndflt ? p->ndflt : 1u) * sizeof *p->dflts);
    if (!p->dflts) abort();
    for (uint32_t i = 0; i < p->ndflt; i++) p->dflts[i] = ds->expr.elems[i];
    p->g = a->expr.elems[4];
    p->frees = clo->expr.len ? (Atom *const *)clo->expr.elems : NULL;
    return true;
}
static inline bool nh_plan_takes(const NhPlan *p, int n);
/* the plan the host makes for the operation's operands (ROLE on A0, A1), for operand V */
static NhPlan *nh_plan_make(NativeVM *vm, int role, T *a0, T *a1, NativeWord v) {
    RcRegion rg = rc_region_begin();
    T *args[2] = {a0, a1};
    T *r = nh_call(nh_host[role], args);
    Atom *pa = (r && r != RC_STOPPED) ? rc_metta_lower(vm->A, r) : NULL;
    (void)rc_region_end(&rg, NULL);
    NhPlan *p = nh_plan_new(vm);
    if (!pa || nh_head_is(pa, nh_s_plan_none, 1u) || !nh_head_is(pa, nh_s_plan, 4u)) {
        p->guard = NH_G_SHAPE;
        p->shape = nh_shape(v);
        return p;
    }
    const Atom *g = pa->expr.elems[1], *deps = pa->expr.elems[2], *a = pa->expr.elems[3];
    if (nh_head_is(g, nh_s_guard_field, 4u) && nh_sym_of(g->expr.elems[1], &p->g_head) &&
        nh_sym_of(g->expr.elems[2], &p->g_field)) {
        p->guard = NH_G_FIELD;
        p->key = g->expr.elems[3];
    } else if (nh_head_is(g, nh_s_guard_is, 2u)) {
        p->guard = NH_G_IS;
        p->key = g->expr.elems[1];
    } else if (nh_head_is(g, nh_s_guard_form, 1u)) {
        p->guard = NH_G_SHAPE;
        p->shape = nh_shape(v);
    } else {
        p->guard = NH_G_SHAPE;
        p->shape = nh_shape(v);
        return p;
    }
    if (deps->kind == ATOM_EXPR && deps->expr.len) {
        p->dep_id = (uint64_t *)malloc(deps->expr.len * sizeof *p->dep_id);
        p->dep_ver = (uint64_t *)malloc(deps->expr.len * sizeof *p->dep_ver);
        if (!p->dep_id || !p->dep_ver) abort();
        for (uint32_t i = 0; i < deps->expr.len; i++) {
            int64_t id;
            if (!nh_int_of(deps->expr.elems[i], &id) || id < 0) continue;
            mutstore_watch(vm->st, (uint64_t)id);
            p->dep_id[p->ndeps] = (uint64_t)id;
            p->dep_ver[p->ndeps++] = mutstore_keyed_version(vm->st, (uint64_t)id);
        }
    }
    p->watch_seen = mutstore_watch_epoch(vm->st);
    if (nh_head_is(a, nh_s_act_own, 5u) && nh_sym_of(a->expr.elems[1], &p->field) && nh_sym_of(a->expr.elems[2], &p->dhead)) {
        p->act = NH_ACT_OWN;
        const Atom *fb = a->expr.elems[4];
        if (nh_head_is(fb, nh_s_fb_value, 2u)) { p->fb_value = true; p->value = fb->expr.elems[1]; }
    } else if (nh_head_is(a, nh_s_act_method, 5u) && nh_sym_of(a->expr.elems[1], &p->field) &&
               nh_sym_of(a->expr.elems[2], &p->dhead)) {
        p->act = NH_ACT_METHOD;
        p->value = a->expr.elems[4];
    } else if (nh_head_is(a, nh_s_act_put_own, 4u) && nh_sym_of(a->expr.elems[1], &p->field) &&
               nh_sym_of(a->expr.elems[2], &p->dhead)) {
        p->act = NH_ACT_PUT_OWN;
    } else if (nh_head_is(a, nh_s_act_unbound, 2u)) {
        p->act = NH_ACT_UNBOUND;
        p->value = a->expr.elems[1];
    } else if (nh_head_is(a, nh_s_act_call, 6u)) {
        (void)nh_plan_call_of(vm, p, a);
    } else if (nh_head_is(a, nh_s_act_getter, 2u)) {
        NhPlan *cp = nh_plan_new(vm);
        if (nh_plan_call_of(vm, cp, a->expr.elems[1]) && nh_plan_takes(cp, 1)) { p->init = cp; p->act = NH_ACT_GETTER; }
    } else if (nh_head_is(a, nh_s_act_builtin, 2u) && a->expr.elems[1]->kind == ATOM_SYMBOL) {
        SymbolId b = atom_symbol_current_id(a->expr.elems[1]);
        if (b == nh_s_b_len) { p->builtin = NH_B_LEN; p->act = NH_ACT_BUILTIN; }
        else if (b == nh_s_b_isinstance || b == nh_s_b_cetta_isinstance) { p->builtin = NH_B_ISINSTANCE; p->act = NH_ACT_BUILTIN; }
    } else if (nh_head_is(a, nh_s_act_host_call, 1u)) {
        p->act = NH_ACT_HOST_CALL;
    } else if (nh_head_is(a, nh_s_act_slot, 2u) && nh_sym_of(a->expr.elems[1], &p->slot)) {
        p->act = NH_ACT_SLOT;
    } else if (nh_head_is(a, nh_s_act_put_slot, 2u) && nh_sym_of(a->expr.elems[1], &p->slot)) {
        p->act = NH_ACT_PUT_SLOT;
    } else if (nh_head_is(a, nh_s_act_with, 4u)) {
        NhPlan *ep = nh_plan_new(vm), *xp = nh_plan_new(vm);
        if (nh_plan_call_of(vm, ep, a->expr.elems[1]) && nh_plan_takes(ep, 1) &&
            nh_plan_call_of(vm, xp, a->expr.elems[3]) && nh_plan_takes(xp, 4)) {
            p->init = ep;
            p->leave = xp;
            p->value = a->expr.elems[2];
            p->act = NH_ACT_WITH;
        }
    } else if (nh_head_is(a, nh_s_act_construct, 5u) && nh_sym_of(a->expr.elems[1], &p->ohead)) {
        const Atom *fs = a->expr.elems[2], *d = a->expr.elems[3], *init = a->expr.elems[4];
        bool ok = fs->kind == ATOM_EXPR;
        if (ok) {
            p->nfields = fs->expr.len;
            p->fsym = (SymbolId *)malloc((p->nfields ? p->nfields : 1u) * sizeof *p->fsym);
            p->fval = (Atom **)malloc((p->nfields ? p->nfields : 1u) * sizeof *p->fval);
            if (!p->fsym || !p->fval) abort();
            for (uint32_t i = 0; ok && i < p->nfields; i++) {
                const Atom *f = fs->expr.elems[i];
                ok = f->kind == ATOM_EXPR && f->expr.len == 2u && nh_sym_of(f->expr.elems[0], &p->fsym[i]);
                if (ok) p->fval[i] = f->expr.elems[1];
            }
        }
        if (ok && nh_head_is(d, nh_s_dict, 3u))
            ok = nh_sym_of(d->expr.elems[1], &p->dfield) && nh_sym_of(d->expr.elems[2], &p->ddhead), p->has_dict = ok;
        if (ok) {
            p->fcache = (MutAddCache *)calloc((size_t)p->nfields + 1u, sizeof *p->fcache);
            if (!p->fcache) abort();
            p->ohead_atom = atom_symbol_id(vm->A, p->ohead);
            if (p->has_dict) p->ddhead_atom = atom_symbol_id(vm->A, p->ddhead);
        }
        if (ok && nh_head_is(init, nh_s_act_call, 6u)) {
            NhPlan *ip = nh_plan_new(vm);
            ok = nh_plan_call_of(vm, ip, init);
            p->init = ok ? ip : NULL;
        } else if (ok) ok = nh_head_is(init, nh_s_act_no_init, 1u);
        if (ok) p->act = NH_ACT_CONSTRUCT;
    }
    return p;
}

/* the receiver's record's dict entry NAME, by the cache: 1 found (*V), 0 none, -1 no such dict */
static int nh_own_get(NativeVM *vm, NhPlan *p, NativeWord obj, Atom *name, MutReadCache *rc, Atom **v) {
    uint64_t id, did;
    Atom *d = NULL;
    if (!nh_nv_ref(obj, p->g_head, &id)) return -1;
    if (!mutstore_rec_get_sym_cached(vm->st, id, p->field, &p->dcache, &d)) return 0;
    if (!nh_ref(d, p->dhead, &did)) return -1;
    return mutstore_omap_get_cached(vm->st, did, name, rc, v) ? 1 : 0;
}

/* the tuple of the N words at XS, a call's *args */
static Atom *nh_star_tuple(NativeVM *vm, const NativeWord *xs, int n) {
    if (n <= 0) {
        if (!vm->empty_tuple) vm->empty_tuple = atom_expr(vm->A, (Atom *[]){atom_symbol_id(vm->A, nh_s_rep_tuple)}, 1u);
        return vm->empty_tuple;
    }
    Atom *as[17];
    as[0] = atom_symbol_id(vm->A, nh_s_rep_tuple);
    for (int i = 0; i < n; i++) as[i + 1] = nh_atom_of_nv(vm, xs[i]);
    return atom_expr(vm->A, as, (uint32_t)n + 1u);
}
/* the lowered function of plan P called with N arguments (the defaults after them; those past its
 * parameters its *args tuple, after them) */
static NativeRet nh_plan_invoke(NativeVM *vm, const NhPlan *p, const NativeWord *args, int n) {
    const NhFnEntry *e = p->fn;
    if (n == p->direct_n) return e->fn(vm, &nh_rt, e->consts, e->spans, p->g, p->g, e->code_atom, n, args, p->frees, 0u);
    NativeWord filled[17];
    int total = (int)p->total, k = n < total ? n : total;
    for (int i = 0; i < k; i++) filled[i] = args[i];
    for (int i = k; i < total; i++) filled[i] = nh_nv_of_atom(vm, p->dflts[i - (total - (int)p->ndflt)]);
    if (p->star) filled[total++] = nw_from_atom_ptr(nh_star_tuple(vm, args + k, n - k));
    return e->fn(vm, &nh_rt, e->consts, e->spans, p->g, p->g, e->code_atom, total, filled, p->frees, 0u);
}
static inline bool nh_plan_takes(const NhPlan *p, int n) {
    return (n <= (int)p->total || (p->star && n <= 16)) && n >= (int)p->total - (int)p->ndflt;
}
/* a new instance of the plan's class (its record, its fields, its dict), each field written by the
 * plan's cache of that write: instances are made alike, so each write is a step their shape has
 * taken before */
static Atom *nh_construct(NativeVM *vm, NhPlan *p) {
    uint64_t id = 0, did = 0;
    if (!mutstore_rec_new(vm->st, &id)) return NULL;
    for (uint32_t i = 0; i < p->nfields; i++)
        (void)mutstore_rec_set_sym_cached(vm->st, id, p->fsym[i], p->fval[i], &p->fcache[i]);
    if (p->has_dict) {
        if (!mutstore_omap_new(vm->st, &did)) return NULL;
        Atom *d = atom_expr2(vm->A, p->ddhead_atom, atom_int(vm->A, (int64_t)did));
        (void)mutstore_rec_set_sym_cached(vm->st, id, p->dfield, d, &p->fcache[p->nfields]);
    }
    return atom_expr2(vm->A, p->ohead_atom, atom_int(vm->A, (int64_t)id));
}

/* ---- the lane's operations ---- */

static NativeWord nh_nv_from_atom(NativeVM *vm, Atom *a) { return nh_nv_of_atom(vm, a); }
static Atom *nh_nv_to_atom(NativeVM *vm, NativeWord v) { return nh_atom_of_nv(vm, v); }
static bool nh_is_exhausted(NativeVM *vm, NativeWord v) { (void)vm; return nw_is_exhausted(v); }

static NativeRet nh_load_vec_local(NativeVM *vm, NativeFrame *nf, int64_t slot) {
    Atom *v = NULL;
    (void)mutstore_vec_get(vm->st, nh_frame_materialize(vm, nf), (size_t)slot, &v);
    NativeWord w = nh_nv_of_atom(vm, v);
    if (w != NW_UNBOUND) return native_ok(w);
    return nh_unbound_local(vm, nf->code_atom, slot);
}
static NativeRet nh_load_vec_tmp(NativeVM *vm, NativeFrame *nf, int64_t slot) {
    Atom *v = NULL;
    if (mutstore_vec_get(vm->st, nh_frame_materialize(vm, nf), (size_t)slot, &v) && v)
        return native_ok(nh_nv_of_atom(vm, v));
    return native_ok(NW_UNBOUND);
}
static void nh_store_vec_slot(NativeVM *vm, NativeFrame *nf, int64_t slot, NativeWord v) {
    (void)mutstore_vec_set(vm->st, nh_frame_materialize(vm, nf), (size_t)slot, nh_atom_of_nv(vm, v));
}
/* a cell slot's content, the cell itself (the locals of a frame that keeps them, else the heap's) */
static inline NativeWord nh_slot_word(NativeVM *vm, NativeFrame *nf, int64_t slot) {
    if (nf->locals_nv) return nf->locals_nv[slot];
    Atom *c = NULL;
    (void)mutstore_vec_get(vm->st, nh_frame_materialize(vm, nf), (size_t)slot, &c);
    return c ? nh_nv_of_atom(vm, c) : NW_UNBOUND;
}
static NativeRet nh_load_cellref(NativeVM *vm, NativeFrame *nf, int64_t slot) {
    return native_ok(nh_slot_word(vm, nf, slot));
}
/* a new cell holding V: (CELL ID), the heap's cell ID */
static NativeWord nh_make_cell(NativeVM *vm, NativeWord v) {
    uint64_t id = 0;
    if (!mutstore_cell_new(vm->st, nh_atom_of_nv(vm, v), &id)) abort();
    if (!vm->cell_head) vm->cell_head = atom_symbol_id(vm->A, nh_s_rep_cell);
    return nw_from_atom_ptr(atom_expr2(vm->A, vm->cell_head, atom_int(vm->A, (int64_t)id)));
}
/* a tuple display: the value (TUPLE ITEM...) */
static NativeRet nh_build_tuple(NativeVM *vm, const NativeWord *items, int n) {
    Atom *small[17] = {0};
    Atom **as = n < 16 ? small : (Atom **)malloc((size_t)(n + 1) * sizeof *as);
    if (!as) abort();
    as[0] = atom_symbol_id(vm->A, nh_s_rep_tuple);
    for (int i = 0; i < n; i++) as[i + 1] = nh_atom_of_nv(vm, items[i]);
    Atom *t = atom_expr(vm->A, as, (uint32_t)n + 1u);
    if (as != small) free(as);
    return native_ok(nw_from_atom_ptr(t));
}
/* a method called: with the receiver first when it was found on the class */
static NativeRet nh_call_method(NativeVM *vm, NativeFrame *nf, NativeWord meth, bool is_unbound, NativeWord self_obj,
                                const NativeWord *args, int nargs, NativeCallIC *cic) {
    if (!is_unbound) return nh_call_pos(vm, nf, meth, args, nargs, cic);
    NativeWord small[16];
    NativeWord *margs = nargs < 16 ? small : (NativeWord *)malloc((size_t)(nargs + 1) * sizeof(NativeWord));
    if (!margs) abort();
    margs[0] = self_obj;
    for (int i = 0; i < nargs; i++) margs[i + 1] = args[i];
    NativeRet r = nh_call_pos(vm, nf, meth, margs, nargs + 1, cic);
    if (margs != small) free(margs);
    return r;
}

/* ---- the fast paths: an operation done on the heap's declared representations or by a plan;
 * false when it is not one they do (then the operation is the host's) ---- */

/* the heap's dict a namespace atom names (DICT ID), the last one remembered */
static inline bool nh_dict_of(NativeVM *vm, Atom *ns, uint64_t *id) {
    if (ns == vm->last_ns) { *id = vm->last_ns_id; return true; }
    if (!nh_ref(ns, nh_s_rep_dict, id)) return false;
    vm->last_ns = ns;
    vm->last_ns_id = *id;
    return true;
}
/* the builtins' namespace (the dict the heap's root builtins names) and the prelude's globals, once
 * the prelude has filled them; 0 before */
static uint64_t nh_root_dict(NativeVM *vm, const char *name) {
    Atom *a = mutstore_root_get_sym(vm->st, symbol_intern_cstr(g_symbols, name));
    uint64_t id;
    return a && nh_ref(a, nh_s_rep_dict, &id) ? id : 0u;
}
static inline uint64_t nh_builtins_of(NativeVM *vm) {
    if (!vm->builtins_id && (vm->builtins_id = nh_root_dict(vm, "builtins")) != 0u)
        vm->prelude_id = nh_root_dict(vm, "prelude");
    return vm->builtins_id;
}
/* names: a dict's entry read and written by the operation's cache; any other namespace, a name a
 * dict lacks, and a value only the host reads are the host's.  A global no globals have is the
 * builtins' (LOAD_GLOBAL_BUILTIN), kept by both dicts' versions (the prelude's own code reads the
 * runtime's builtins: its globals have them) */
static inline bool nh_fast_global_get(NativeVM *vm, NativeFrame *nf, Atom *name, NativeGlobalIC *ic, NativeRet *out) {
    uint64_t did;
    Atom *v = NULL;
    if (!nh_dict_of(vm, nf->g, &did)) return false;
    /* the value read last, while the globals keep their version (the heap's collections reuse
     * ids: the version of a dict made again starts over, so the epoch is part of the key) */
    uint64_t ver = mutstore_omap_version(vm->st, did) ^ ((uint64_t)vm->epoch << 40);
    if (ic->dict_id == did + 1u && ic->dict_ver == ver) { *out = native_ok(ic->val); return true; }
    if (!mutstore_omap_get_cached(vm->st, did, name, &ic->rcache, &v) || nh_host_only(v)) return false;
    NativeWord nv = nh_nv_of_atom(vm, v);
    ic->dict_id = did + 1u;
    ic->dict_ver = ver;
    ic->val = nv;
    *out = native_ok(nv);
    return true;
}
/* a global the globals lack: the builtins' (LOAD_GLOBAL_BUILTIN), kept by both dicts' versions (its
 * cache's dict_id marked so); the prelude's own code reads the runtime's builtins: its globals have
 * them */
#define NH_FROM_BUILTINS (UINT64_C(1) << 63)
static __attribute__((noinline)) bool nh_fast_global_builtin(NativeVM *vm, NativeFrame *nf, Atom *name,
                                                            NativeGlobalIC *ic, NativeRet *out) {
    uint64_t did, bid = nh_builtins_of(vm);
    Atom *v = NULL;
    if (!bid || !nh_dict_of(vm, nf->g, &did) || did == vm->prelude_id || did == bid) return false;
    uint64_t ver = mutstore_omap_version(vm->st, did) ^ ((uint64_t)vm->epoch << 40);
    uint64_t bver = mutstore_omap_version(vm->st, bid) ^ ((uint64_t)vm->epoch << 40);
    if (ic->dict_id == ((did + 1u) | NH_FROM_BUILTINS) && ic->dict_ver == ver && ic->builtins_ver == bver) {
        *out = native_ok(ic->val);
        return true;
    }
    if (mutstore_omap_get(vm->st, did, name, &v) || !mutstore_omap_get(vm->st, bid, name, &v) || nh_host_only(v))
        return false;
    NativeWord nv = nh_nv_of_atom(vm, v);
    ic->dict_id = (did + 1u) | NH_FROM_BUILTINS;
    ic->dict_ver = ver;
    ic->builtins_ver = bver;
    ic->val = nv;
    *out = native_ok(nv);
    return true;
}
static inline bool nh_fast_global_put(NativeVM *vm, NativeFrame *nf, Atom *name, NativeWord v) {
    uint64_t did;
    return nh_dict_of(vm, nf->g, &did) && mutstore_omap_put_cached(vm->st, did, name, nh_atom_of_nv(vm, v), NULL);
}
static inline bool nh_fast_name_get(NativeVM *vm, NativeFrame *nf, Atom *name, MutReadCache *rc, NativeRet *out) {
    uint64_t did;
    Atom *v = NULL;
    if (!nh_dict_of(vm, nf->ns, &did) || !mutstore_omap_get_cached(vm->st, did, name, rc, &v) || nh_host_only(v))
        return false;
    *out = native_ok(nh_nv_of_atom(vm, v));
    return true;
}
/* (LOAD_NAME in a module's body, where the namespace is the globals: a name they lack is the
 * builtins') */
static __attribute__((noinline)) bool nh_fast_name_builtin(NativeVM *vm, NativeFrame *nf, Atom *name, MutReadCache *rc,
                                                          NativeRet *out) {
    (void)rc;
    uint64_t did, bid = nh_builtins_of(vm);
    Atom *v = NULL;
    if (!bid || !nh_same(nf->ns, nf->g) || !nh_dict_of(vm, nf->ns, &did) || did == vm->prelude_id || did == bid ||
        mutstore_omap_get(vm->st, did, name, &v) || !mutstore_omap_get(vm->st, bid, name, &v) || nh_host_only(v))
        return false;
    *out = native_ok(nh_nv_of_atom(vm, v));
    return true;
}
static inline bool nh_fast_name_put(NativeVM *vm, NativeFrame *nf, Atom *name, NativeWord v, MutAddCache *ac, NativeRet *out) {
    uint64_t did;
    if (!nh_dict_of(vm, nf->ns, &did) || !mutstore_omap_put_cached(vm->st, did, name, nh_atom_of_nv(vm, v), ac))
        return false;
    *out = native_ok(NW_NONE);
    return true;
}
/* cells: the content of the cell a slot holds, read and written in the heap; a cell not yet
 * given a value (the host's error), a value only the host reads, and a slot of no cell are the host's */
static inline bool nh_slot_cell(NativeVM *vm, NativeFrame *nf, int64_t slot, uint64_t *id) {
    NativeWord c = nh_slot_word(vm, nf, slot);
    return nh_nv_ref(c, nh_s_rep_cell, id);
}
static inline bool nh_fast_cell_get(NativeVM *vm, NativeFrame *nf, int64_t slot, NativeRet *out) {
    uint64_t id;
    Atom *v = NULL;
    if (!nh_slot_cell(vm, nf, slot, &id) || !mutstore_cell_get(vm->st, id, &v) || !v || nh_host_only(v)) return false;
    NativeWord w = nh_nv_of_atom(vm, v);
    if (w == NW_UNBOUND) return false;
    *out = native_ok(w);
    return true;
}
static inline bool nh_fast_cell_put(NativeVM *vm, NativeFrame *nf, int64_t slot, NativeWord v) {
    uint64_t id;
    return nh_slot_cell(vm, nf, slot, &id) && mutstore_cell_set(vm->st, id, nh_atom_of_nv(vm, v));
}
/* attributes: by the plan the host made for the receiver */
static inline bool nh_fast_attr_get(NativeVM *vm, NativeWord obj, Atom *name, NativeAttrIC *ic, NativeRet *out) {
    NhPlan *p = (NhPlan *)ic->plan;
    if (!nh_plan_holds(vm, p, obj))
        ic->plan = p = nh_plan_make(vm, NH_H_PLAN_GETATTR, nh_t(vm, obj), rc_metta_lift(name), obj);
    if (p->act == NH_ACT_GETTER) { *out = nh_plan_invoke(vm, p->init, &obj, 1); return true; }
    if (p->act == NH_ACT_SLOT) {
        uint64_t id;
        Atom *v = NULL;
        if (!nh_nv_ref(obj, p->g_head, &id) || !mutstore_rec_get_sym_cached(vm->st, id, p->slot, &p->dcache, &v) || !v ||
            nh_host_only(v))
            return false;
        *out = native_ok(nh_nv_of_atom(vm, v));
        return true;
    }
    if (p->act != NH_ACT_OWN) return false;
    Atom *v = NULL;
    int got = nh_own_get(vm, p, obj, name, &ic->rcache, &v);
    if (got > 0 && !nh_host_only(v)) { *out = native_ok(nh_nv_of_atom(vm, v)); return true; }
    if (got == 0 && p->fb_value) { *out = native_ok(nh_nv_of_atom(vm, p->value)); return true; }
    return false;
}
static inline bool nh_fast_attr_put(NativeVM *vm, NativeWord obj, Atom *name, NativeWord val, NativeAttrIC *ic, NativeRet *out) {
    NhPlan *p = (NhPlan *)ic->plan;
    if (!nh_plan_holds(vm, p, obj))
        ic->plan = p = nh_plan_make(vm, NH_H_PLAN_SETATTR, nh_t(vm, obj), rc_metta_lift(name), obj);
    uint64_t id, did;
    if (p->act == NH_ACT_PUT_SLOT) {
        if (!nh_nv_ref(obj, p->g_head, &id) ||
            !mutstore_rec_set_sym_cached(vm->st, id, p->slot, nh_atom_of_nv(vm, val), &ic->acache))
            return false;
        *out = native_ok(NW_NONE);
        return true;
    }
    if (p->act != NH_ACT_PUT_OWN) return false;
    Atom *d = NULL;
    if (!nh_nv_ref(obj, p->g_head, &id) || !mutstore_rec_get_sym_cached(vm->st, id, p->field, &p->dcache, &d) ||
        !nh_ref(d, p->dhead, &did) || !mutstore_omap_put_cached(vm->st, did, name, nh_atom_of_nv(vm, val), &ic->acache))
        return false;
    *out = native_ok(NW_NONE);
    return true;
}
static inline bool nh_fast_method(NativeVM *vm, NativeWord obj, Atom *name, NativeAttrIC *ic, bool *is_unbound_out,
                                  NativeRet *out) {
    *is_unbound_out = false;
    NhPlan *p = (NhPlan *)ic->plan;
    if (!nh_plan_holds(vm, p, obj))
        ic->plan = p = nh_plan_make(vm, NH_H_PLAN_METHOD, nh_t(vm, obj), rc_metta_lift(name), obj);
    if (p->act == NH_ACT_UNBOUND) {
        *is_unbound_out = true;
        *out = native_ok(nh_nv_of_atom(vm, p->value));
        return true;
    }
    if (p->act != NH_ACT_METHOD) return false;
    Atom *v = NULL;
    int got = nh_own_get(vm, p, obj, name, &ic->rcache, &v);
    if (got > 0 && !nh_host_only(v)) { *out = native_ok(nh_nv_of_atom(vm, v)); return true; }
    if (got == 0) { *is_unbound_out = true; *out = native_ok(nh_nv_of_atom(vm, p->value)); return true; }
    return false;
}
/* the builtin functions the lane does itself (CPython's CALL_LEN, CALL_ISINSTANCE), on the operands
 * whose representation it reads; false for any other (then the host's call) */
static bool nh_len_of(NativeVM *vm, NativeWord x, int64_t *n) {
    if (!nw_is_atom(x)) return false;
    Atom *a = nw_atom_ptr(x);
    uint64_t id;
    size_t len = 0u, bad = 0u;
    int64_t r0, r1, r2;
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_STRING) {
        if (!cetta_utf8_count_in(a->ground.sval, a->ground.slen, &len, &bad, true)) return false;
    } else if (a->kind != ATOM_EXPR || a->expr.len == 0u || a->expr.elems[0]->kind != ATOM_SYMBOL) {
        return false;
    } else if (atom_symbol_current_id(a->expr.elems[0]) == nh_s_rep_tuple) {
        len = a->expr.len - 1u;
    } else if (nh_ref(a, nh_s_rep_list, &id)) {
        if (!mutstore_vec_len(vm->st, id, &len)) return false;
    } else if (nh_ref(a, nh_s_rep_dict, &id)) {
        if (!mutstore_omap_len(vm->st, id, &len)) return false;
    } else if (nh_head_is(a, nh_s_rep_bytes, 2u) && a->expr.elems[1]->kind == ATOM_GROUNDED &&
               a->expr.elems[1]->ground.gkind == GV_STRING) {
        if (!cetta_utf8_count_in(a->expr.elems[1]->ground.sval, a->expr.elems[1]->ground.slen, &len, &bad, true))
            return false;
    } else if (nh_head_is(a, nh_s_rep_range, 4u) && nh_int_of(a->expr.elems[1], &r0) && nh_int_of(a->expr.elems[2], &r1) &&
               nh_int_of(a->expr.elems[3], &r2) && r2 != 0 && r2 != INT64_MIN) {
        /* range_length: (b - a - 1) // s + 1 going up, likewise down, else 0 */
        __int128 lo = r2 > 0 ? r0 : r1, hi = r2 > 0 ? r1 : r0, st = r2 > 0 ? r2 : -(__int128)r2;
        __int128 k = lo < hi ? (hi - lo - 1) / st + 1 : 0;
        if (k > INT64_MAX) return false;
        *n = (int64_t)k;
        return true;
    } else {
        return false;
    }
    *n = (int64_t)len;
    return true;
}
static bool nh_builtin_call(NativeVM *vm, NhPlan *p, const NativeWord *args, int nargs, NativeRet *out) {
    if (p->builtin == NH_B_LEN) {
        int64_t n;
        if (nargs != 1 || !nh_len_of(vm, args[0], &n) || !nw_fits_i64(n)) return false;
        *out = native_ok(nw_from_i64(n));
        return true;
    }
    /* isinstance(X, T): X a program's object of the type T exactly (CPython answers so before any
     * __instancecheck__); else the answer the host gives for every value of X's form and T, kept */
    if (nargs != 2 || !nw_is_atom(args[1])) return false;
    NativeWord x = args[0];
    Atom *t = nw_atom_ptr(args[1]), *cls = NULL;
    uint64_t id;
    if (nh_nv_ref(x, nh_s_rep_object, &id)) {
        if (!mutstore_rec_get_sym(vm->st, id, nh_s_rep_object_class, &cls) || !nh_same(cls, t)) return false;
        *out = native_ok(NW_TRUE);
        return true;
    }
    uint64_t shape = nh_shape(x);
    for (uint32_t i = 0; i < p->n_isi; i++)
        if (p->isi[i].shape == shape && nh_same(p->isi[i].t, t)) {
            *out = native_ok(p->isi[i].yes ? NW_TRUE : NW_FALSE);
            return true;
        }
    RcRegion rg = rc_region_begin();
    T *a[2] = {nh_t(vm, x), nh_t(vm, args[1])};
    T *r = nh_call(nh_host[NH_H_ISINSTANCE_FIXED], a);
    NativeWord w = (r && r != RC_STOPPED) ? nh_nv(vm, r) : NW_NONE;
    (void)rc_region_end(&rg, NULL);
    if (w != NW_TRUE && w != NW_FALSE) return false;
    uint32_t k = p->n_isi < NH_ISI_CACHE ? p->n_isi++ : (uint32_t)(shape % NH_ISI_CACHE);
    p->isi[k].shape = shape;
    p->isi[k].t = t;
    p->isi[k].yes = w == NW_TRUE;
    *out = native_ok(w);
    return true;
}
/* FN called by the host on the values ARGS alone (its role call) */
static NativeRet nh_host_call(NativeVM *vm, NativeFrame *nf, NativeWord fn, const NativeWord *args, int n) {
    Atom *small[17];
    Atom **as = n <= 16 ? small : (Atom **)malloc((size_t)n * sizeof *as);
    if (!as) abort();
    for (int i = 0; i < n; i++) as[i] = nh_atom_of_nv(vm, args[i]);
    NH_BEGIN;
    T *a[2] = {nh_t(vm, fn), rc_metta_lift(atom_expr(vm->A, as, (uint32_t)n))};
    NativeRet r = nh_ask(vm, nf, NH_H_CALL, a);
    (void)rc_region_end(&nh_rg_, NULL);
    if (as != small) free(as);
    return r;
}
/* a builtin's call by its plan (act:builtin, act:host-call), apart from the hot calls' path */
static __attribute__((noinline)) bool nh_call_builtin_form(NativeVM *vm, NativeFrame *nf, NhPlan *p, NativeWord fn,
                                                          const NativeWord *args, int nargs, NativeRet *out) {
    if (p->act == NH_ACT_BUILTIN && nh_builtin_call(vm, p, args, nargs, out)) return true;
    if (p->act != NH_ACT_BUILTIN && p->act != NH_ACT_HOST_CALL) return false;
    *out = nh_host_call(vm, nf, fn, args, nargs);
    return true;
}
/* calls: by the plan the host made for the callee */
static inline bool nh_fast_call(NativeVM *vm, NativeFrame *nf, NativeWord fn, const NativeWord *args, int nargs,
                                NativeCallIC *ic, NativeRet *out) {
    NhPlan *p = (NhPlan *)ic->plan;
    if (!nh_plan_holds(vm, p, fn))
        ic->plan = p = nh_plan_make(vm, NH_H_PLAN_CALL, nh_t(vm, fn), rc_bridge_mk_int(nargs), fn);
    if (p->act == NH_ACT_CALL && nh_plan_takes(p, nargs)) { *out = nh_plan_invoke(vm, p, args, nargs); return true; }
    if (p->act != NH_ACT_CONSTRUCT) return nh_call_builtin_form(vm, nf, p, fn, args, nargs, out);
    if (nargs >= 15 || (!p->init ? nargs != 0 : !nh_plan_takes(p->init, nargs + 1))) return false;
    Atom *o = nh_construct(vm, p);
    if (!o) return false;
    NativeWord self = nw_from_atom_ptr(o);
    if (!p->init) { *out = native_ok(self); return true; }
    NativeWord iargs[16];
    iargs[0] = self;
    for (int i = 0; i < nargs; i++) iargs[i + 1] = args[i];
    NativeRet r = nh_plan_invoke(vm, p->init, iargs, nargs + 1);
    if (!native_is_ok(r) || r.nv == NW_NONE) { *out = native_is_ok(r) ? native_ok(self) : r; return true; }
    NH_BEGIN;
    T *a[1] = {nh_t(vm, r.nv)};
    *out = nh_ask(vm, nf, NH_H_INIT_RESULT_ERROR, a);
    (void)rc_region_end(&nh_rg_, NULL);
    return true;
}
/* with: a manager whose class's plan finds __enter__ and __exit__ as functions is entered by the plan
 * (*PLAN_OUT the plan, which leaves it); else the host's.  While the with runs, its manager (or the
 * bound __exit__ the host found) is kept from the heap's collection. */
static void nh_pin(NativeVM *vm, Atom *a) {
    if (vm->n_pins == vm->cap_pins) {
        vm->cap_pins = vm->cap_pins ? 2u * vm->cap_pins : 16u;
        vm->pins = (Atom **)realloc(vm->pins, vm->cap_pins * sizeof *vm->pins);
        if (!vm->pins) abort();
    }
    vm->pins[vm->n_pins++] = a;
}
static NativeRet nh_with_enter(NativeVM *vm, NativeFrame *nf, NativeWord mgr, NativeAttrIC *ic, Atom **exit_out,
                               void **plan_out) {
    *plan_out = NULL;
    *exit_out = NULL;
    NhPlan *p = (NhPlan *)ic->plan;
    if (!nh_plan_holds(vm, p, mgr))
        ic->plan = p = nh_plan_make(vm, NH_H_PLAN_WITH, nh_t(vm, mgr), rc_bridge_mk_int(0), mgr);
    if (p->act == NH_ACT_WITH) {
        NativeRet r = nh_plan_invoke(vm, p->init, &mgr, 1);
        if (native_is_ok(r)) {
            *plan_out = p;
            nh_pin(vm, nh_atom_of_nv(vm, mgr));
        }
        return r;
    }
    NH_BEGIN;
    T *a[1] = {nh_t(vm, mgr)};
    NativeRet r = nh_enter_ask(vm, nf, NH_H_ENTER_MANAGER, a, exit_out);
    (void)rc_region_end(&nh_rg_, NULL);
    if (native_is_ok(r) && *exit_out) nh_pin(vm, *exit_out);
    return r;
}
/* left: by the plan's __exit__ (directly while the plan holds and no exception is in flight, else
 * through the host with the manager first), or the host's bound __exit__ (EXIT_FN); *SUPPRESS_OUT
 * whether the exception EXC_OR_NULL is suppressed */
static NativeRet nh_with_leave(NativeVM *vm, NativeFrame *nf, NativeWord mgr, Atom *exit_fn, void *plan,
                               Atom *exc_or_null, bool *suppress_out) {
    NhPlan *p = (NhPlan *)plan;
    if ((p || exit_fn) && vm->n_pins) vm->n_pins--;
    *suppress_out = false;
    if (p && !exc_or_null && nh_plan_holds(vm, p, mgr)) {
        NativeWord xs[4] = {mgr, NW_NONE, NW_NONE, NW_NONE};
        NativeRet r = nh_plan_invoke(vm, p->leave, xs, 4);
        return native_is_ok(r) ? native_ok(NW_FALSE) : r;
    }
    NH_BEGIN;
    T *how = exc_or_null ? rc_mk1((uint16_t)nh_term[NH_T_EXC], rc_metta_lift(exc_or_null)) : nh_nul(nh_term[NH_T_NO_EXC]);
    NativeRet r;
    if (p) {
        T *a[3] = {rc_metta_lift(p->value), nh_t(vm, mgr), how};
        r = nh_leave_ask(vm, nf, NH_H_WITH_EXIT_METHOD, a, exc_or_null, suppress_out);
    } else {
        T *a[2] = {rc_metta_lift(exit_fn), how};
        r = nh_leave_ask(vm, nf, NH_H_WITH_EXIT, a, exc_or_null, suppress_out);
    }
    (void)rc_region_end(&nh_rg_, NULL);
    return r;
}

/* subscripts: a dict's entry at an integer key (the integer its own canonical key), a list's item
 * at an index in range (counted from the end when negative) */
static inline bool nh_fast_item_get(NativeVM *vm, NativeWord obj, NativeWord key, NativeRet *out) {
    uint64_t id;
    if (!nw_is_int(key)) return false;
    int64_t k = nw_to_i64(key);
    Atom *v = NULL;
    if (nh_nv_ref(obj, nh_s_rep_dict, &id)) {
        if (!mutstore_omap_get_i64(vm->st, id, k, &v) || nh_host_only(v)) return false;
        *out = native_ok(nh_nv_of_atom(vm, v));
        return true;
    }
    if (nh_nv_ref(obj, nh_s_rep_list, &id)) {
        Atom *const *items = NULL;
        size_t n = 0;
        if (!mutstore_vec_raw(vm->st, id, &items, &n)) return false;
        int64_t i = k < 0 ? k + (int64_t)n : k;
        if (i < 0 || (size_t)i >= n) return false;
        *out = native_ok(nh_nv_of_atom(vm, items[i]));
        return true;
    }
    return false;
}
static inline bool nh_fast_item_put(NativeVM *vm, NativeWord obj, NativeWord key, NativeWord val, NativeRet *out) {
    uint64_t id;
    if (!nw_is_int(key)) return false;
    int64_t k = nw_to_i64(key);
    if (nh_nv_ref(obj, nh_s_rep_dict, &id)) {
        if (!mutstore_omap_put_i64(vm->st, id, k, nh_atom_of_nv(vm, val))) return false;
        *out = native_ok(NW_NONE);
        return true;
    }
    if (nh_nv_ref(obj, nh_s_rep_list, &id)) {
        size_t n = 0;
        if (!mutstore_vec_len(vm->st, id, &n)) return false;
        int64_t i = k < 0 ? k + (int64_t)n : k;
        if (i < 0 || (size_t)i >= n || !mutstore_vec_set(vm->st, id, (size_t)i, nh_atom_of_nv(vm, val))) return false;
        *out = native_ok(NW_NONE);
        return true;
    }
    return false;
}
static Atom *nh_iter_push(NativeVM *vm, uint8_t kind, int64_t a, int64_t b, int64_t s, uint64_t vec) {
    if (vm->n_iters == vm->cap_iters) {
        uint32_t old = vm->cap_iters;
        vm->cap_iters = old ? 2u * old : 16u;
        vm->iters = (NhIter *)realloc(vm->iters, vm->cap_iters * sizeof *vm->iters);
        if (!vm->iters) abort();
        for (uint32_t k = old; k < vm->cap_iters; k++) vm->iters[k].atom = NULL;
    }
    uint32_t k = vm->n_iters++;
    NhIter *it = &vm->iters[k];
    if (!it->atom) it->atom = atom_expr2(vm->A, atom_symbol_id(vm->A, nh_s_rep_iter), atom_int(vm->A, (int64_t)k));
    it->kind = kind; it->a = a; it->b = b; it->s = s; it->vec = vec;
    return it->atom;
}
/* iter(X) of a for loop: a range of machine integers, a list, as the loop's own iterator */
static inline bool nh_fast_loop_iter(NativeVM *vm, NativeWord obj, NativeRet *out) {
    if (!nw_is_atom(obj)) return false;
    Atom *x = nw_atom_ptr(obj);
    int64_t a, b, s;
    uint64_t vec;
    if (nh_head_is(x, nh_s_rep_range, 4u) && nh_int_of(x->expr.elems[1], &a) && nh_int_of(x->expr.elems[2], &b) &&
        nh_int_of(x->expr.elems[3], &s) && s != 0 && nw_fits_i64(a) && nw_fits_i64(b) && nw_fits_i64(s)) {
        *out = native_ok(nw_from_atom_ptr(nh_iter_push(vm, 1u, a, b, s, 0u)));
        return true;
    }
    if (nh_ref(x, nh_s_rep_list, &vec)) {
        *out = native_ok(nw_from_atom_ptr(nh_iter_push(vm, 2u, 0, 0, 0, vec)));
        return true;
    }
    return false;
}
static inline bool nh_fast_loop_next(NativeVM *vm, NativeWord itv, NativeRet *out) {
    int64_t k;
    if (!nw_is_atom(itv) || !nh_head_is(nw_atom_ptr(itv), nh_s_rep_iter, 2u) ||
        !nh_int_of(nw_atom_ptr(itv)->expr.elems[1], &k))
        return false;
    if (k < 0 || (uint64_t)k >= vm->n_iters) { *out = native_ok(NW_EXHAUSTED); return true; }
    NhIter *it = &vm->iters[k];
    if (it->kind == 1u) {
        if (it->s > 0 ? it->a < it->b : it->a > it->b) {
            int64_t v = it->a;
            if (__builtin_add_overflow(it->a, it->s, &it->a)) it->a = it->b;
            *out = native_ok(nw_from_i64(v));
            return true;
        }
    } else if (it->kind == 2u) {
        Atom *const *items = NULL;
        size_t n = 0;
        if (mutstore_vec_raw(vm->st, it->vec, &items, &n) && (size_t)it->a < n) {
            *out = native_ok(nh_nv_of_atom(vm, items[it->a++]));
            return true;
        }
    }
    it->kind = 0u;
    uint32_t floor = vm->native_top ? vm->native_top->iters_mark : 0u;
    while (vm->n_iters > floor && vm->iters[vm->n_iters - 1u].kind == 0u) vm->n_iters--;
    *out = native_ok(NW_EXHAUSTED);
    return true;
}
/* displays: a list, the heap's vector of its items (LIST ID); an empty dict, the heap's empty keyed
 * container (DICT ID); an item appended to a list */
static inline bool nh_fast_list_make(NativeVM *vm, const NativeWord *items, int n, NativeRet *out) {
    Atom *small[16] = {0};
    Atom **as = n <= 16 ? small : (Atom **)malloc((size_t)n * sizeof *as);
    if (!as) abort();
    for (int i = 0; i < n; i++) as[i] = nh_atom_of_nv(vm, items[i]);
    uint64_t id = 0;
    bool ok = mutstore_vec_from_items(vm->st, as, (size_t)n, &id);
    if (as != small) free(as);
    if (!ok) return false;
    *out = native_ok(nw_from_atom_ptr(atom_expr2(vm->A, atom_symbol_id(vm->A, nh_s_rep_list), atom_int(vm->A, (int64_t)id))));
    return true;
}
static inline bool nh_fast_dict_make(NativeVM *vm, NativeRet *out) {
    uint64_t id = 0;
    if (!mutstore_omap_new(vm->st, &id)) return false;
    *out = native_ok(nw_from_atom_ptr(atom_expr2(vm->A, atom_symbol_id(vm->A, nh_s_rep_dict), atom_int(vm->A, (int64_t)id))));
    return true;
}
static inline bool nh_fast_list_push(NativeVM *vm, NativeWord lst, NativeWord val, NativeRet *out) {
    uint64_t id;
    size_t n = 0;
    if (!nh_nv_ref(lst, nh_s_rep_list, &id) || !mutstore_vec_push(vm->st, id, nh_atom_of_nv(vm, val), &n)) return false;
    *out = native_ok(NW_NONE);
    return true;
}

/* P kept in the growing array *ARR of *N (capacity *CAP) */
static void nh_keep(void ***arr, size_t *n, size_t *cap, void *p) {
    if (*n == *cap) {
        *cap = *cap ? 2u * *cap : 8u;
        *arr = (void **)realloc(*arr, *cap * sizeof **arr);
        if (!*arr) abort();
    }
    (*arr)[(*n)++] = p;
}
static void nh_register_fn(NativeVM *vm, Atom *code_atom, NativeFn fn, Atom *const *consts,
                           Atom *const *spans, uint8_t fast_call) {
    /* an entry an image dropped (nh_keep_outliving): its code ran when the image was written */
    if (!code_atom || code_atom->kind != ATOM_EXPR || code_atom->expr.len == 0u) return;
    /* the entries made in blocks of NH_FN_BLOCK, which the run keeps */
    if (vm->fn_block_used == NH_FN_BLOCK || !vm->fn_block) {
        vm->fn_block = (NhFnEntry *)malloc(NH_FN_BLOCK * sizeof *vm->fn_block);
        if (!vm->fn_block) abort();
        nh_keep((void ***)&vm->tables, &vm->n_tables, &vm->cap_tables, vm->fn_block);
        vm->fn_block_used = 0;
    }
    NhFnEntry *e = &vm->fn_block[vm->fn_block_used++];
    /* the buckets as many as the entries, at least 16: grown by four, the chains rebuilt */
    if (vm->n_entries + 1u > vm->n_keys) {
        size_t nk = vm->n_keys ? 4u * vm->n_keys : 16u;
        NhFnEntry **nb = (NhFnEntry **)calloc(nk, sizeof *nb);
        if (!nb) abort();
        for (size_t i = 0; i < vm->n_entries; i++) {
            NhFnEntry *x = vm->entries[i];
            x->next = nb[x->key & (nk - 1u)];
            nb[x->key & (nk - 1u)] = x;
        }
        free(vm->by_key);
        vm->by_key = nb;
        vm->n_keys = nk;
    }
    uint32_t k = nh_code_key(code_atom);
    *e = (NhFnEntry){code_atom, fn, consts, spans, fast_call, k, vm->by_key[k & (vm->n_keys - 1u)]};
    vm->by_key[k & (vm->n_keys - 1u)] = e;
    if (vm->n_entries == vm->cap_entries) {
        vm->cap_entries = vm->cap_entries ? 2u * vm->cap_entries : 16u;
        vm->entries = (NhFnEntry **)realloc(vm->entries, vm->cap_entries * sizeof *vm->entries);
        if (!vm->entries) abort();
    }
    vm->entries[vm->n_entries++] = e;
    rc_ptr_put(&vm->fns, code_atom, e);
}

/* ---- the heap's collection ----
 * The heap collected (mutstore_gc_collect_ex) at a safepoint of lowered code once it holds twice the
 * objects the last collection left (16384 at least), and never while the compiled host runs below.
 * Its roots: the heap's named roots, the frames of lowered code (their locals and slots, globals,
 * namespaces, codes), the for loops' cursors, the withs' managers, and what the compiled host keeps between calls (its
 * states and its spaces' atoms); a reference is a value (HEAD ID ...) or a record's field as the
 * declaration's references say.  A collection reuses ids: the plans made before it are forgotten,
 * and the host forgets the caches it keeps by id (its after-collection). */
static void nh_root_atom(Atom ***as, size_t *n, size_t *cap, Atom *a) {
    if (!a) return;
    if (*n == *cap) {
        *cap = *cap ? 2u * *cap : 256u;
        *as = (Atom **)realloc(*as, *cap * sizeof **as);
        if (!*as) abort();
    }
    (*as)[(*n)++] = a;
}
static void nh_root_id(uint64_t **ids, size_t *n, size_t *cap, uint64_t id) {
    if (*n == *cap) {
        *cap = *cap ? 2u * *cap : 64u;
        *ids = (uint64_t *)realloc(*ids, *cap * sizeof **ids);
        if (!*ids) abort();
    }
    (*ids)[(*n)++] = id;
}
/* the heap collected now, from the roots above */
static void nh_collect(NativeVM *vm) {
    static const char *const head_names[] = {NH_REFERENCE_HEADS};
    static const char *const field_names[] = {NH_REFERENCE_FIELDS};
    SymbolId heads[sizeof head_names / sizeof head_names[0]];
    SymbolId fields[sizeof field_names / sizeof field_names[0]];
    for (size_t i = 0; i < sizeof heads / sizeof heads[0]; i++) heads[i] = symbol_intern_cstr(g_symbols, head_names[i]);
    for (size_t i = 0; i < sizeof fields / sizeof fields[0]; i++) fields[i] = symbol_intern_cstr(g_symbols, field_names[i]);
    Atom **as = NULL;
    uint64_t *ids = NULL;
    size_t na = 0, ca = 0, ni = 0, ci = 0;
    for (NativeFrame *f = vm->native_top; f; f = f->prev) {
        nh_root_atom(&as, &na, &ca, f->g);
        nh_root_atom(&as, &na, &ca, f->ns);
        nh_root_atom(&as, &na, &ca, f->code_atom);
        if (f->locals_id) nh_root_id(&ids, &ni, &ci, f->locals_id);
        if (f->locals_nv)
            for (uint32_t i = 0; i < f->nslots; i++)
                if (nw_is_atom(f->locals_nv[i])) nh_root_atom(&as, &na, &ca, nw_atom_ptr(f->locals_nv[i]));
    }
    for (uint32_t k = 0; k < vm->n_iters; k++)
        if (vm->iters[k].kind == 2u) nh_root_id(&ids, &ni, &ci, vm->iters[k].vec);
    for (uint32_t k = 0; k < vm->n_pins; k++) nh_root_atom(&as, &na, &ca, vm->pins[k]);
    for (size_t i = 0; i < rc_metta_nstates; i++)
        nh_root_atom(&as, &na, &ca, rc_metta_lower(vm->A, rc_metta_states[i].value));
    for (size_t i = 0; i < rc_metta_nspaces; i++)
        for (size_t r = 0; r < rc_metta_spaces[i].n; r++)
            nh_root_atom(&as, &na, &ca, rc_metta_lower(vm->A, rc_metta_spaces[i].atoms[r]));
    (void)mutstore_gc_collect_ex(vm->st, ids, ni, as, na, heads, sizeof heads / sizeof heads[0],
                                 fields, sizeof fields / sizeof fields[0]);
    free(as);
    free(ids);
    vm->epoch++;
    vm->last_ns = NULL;
    RcRegion rg = rc_region_begin();
    (void)nh_call(nh_host[NH_H_AFTER_COLLECTION], NULL);
    (void)rc_region_end(&rg, NULL);
}
static void nh_gc_safepoint(NativeVM *vm) {
    if (vm->host_depth) return;
    if (vm->gc_threshold == 0u) vm->gc_threshold = 16384u;
    if (mutstore_live_objects(vm->st) < vm->gc_threshold) return;
    nh_collect(vm);
    size_t after = mutstore_live_objects(vm->st);
    vm->gc_threshold = 2u * after > 16384u ? 2u * after : 16384u;
}

/* ---- the loader: the lowered module's C, compiled once per content and loaded ---- */

static bool nh_has_abi_hdr(const char *root) {
    char p[PATH_MAX];
    int n = snprintf(p, sizeof p, "%s/%s", root, NH_ABI_HEADER);
    return n > 0 && (size_t)n < sizeof p && access(p, R_OK) == 0;
}
/* the tree that holds the native interface's header: the binary's directory, the language's
 * directory two up, or the working directory */
static bool nh_find_root(const char *langdef_dir, char out[PATH_MAX]) {
    char exe[PATH_MAX];
    ssize_t elen = readlink("/proc/self/exe", exe, sizeof exe - 1u);
    if (elen > 0) {
        exe[elen] = '\0';
        char *sl = strrchr(exe, '/');
        if (sl) {
            *sl = '\0';
            if (nh_has_abi_hdr(exe)) { snprintf(out, PATH_MAX, "%s", exe); return true; }
        }
    }
    if (langdef_dir && langdef_dir[0]) {
        char cand[PATH_MAX * 2];
        snprintf(cand, sizeof cand, "%s../..", langdef_dir);
        char resolved[PATH_MAX];
        if (realpath(cand, resolved) && nh_has_abi_hdr(resolved)) { snprintf(out, PATH_MAX, "%s", resolved); return true; }
    }
    char cwd[PATH_MAX];
    if (getcwd(cwd, sizeof cwd) && nh_has_abi_hdr(cwd)) { snprintf(out, PATH_MAX, "%s", cwd); return true; }
    return false;
}

/* the directory the compiled modules are kept in: the environment's NH_ENV_CACHE_DIR, else NH_CACHE
 * under ROOT */
static void nh_cache_dir(const char *root, char *out, size_t cap) {
    const char *env_cache = getenv(NH_ENV_CACHE_DIR);
    if (env_cache && env_cache[0]) snprintf(out, cap, "%s", env_cache);
    else snprintf(out, cap, "%s/%s", root, NH_CACHE);
}
/* the compiled object named HEX: in the cache, else among the build's (NH_BUILD_CACHE under ROOT,
 * where the build keeps the objects of the images it writes); false when neither has it */
static bool nh_object_path(const char *root, const char *hex, char *out, size_t cap) {
    char dir[PATH_MAX + 64];
    nh_cache_dir(root, dir, sizeof dir);
    snprintf(out, cap, "%s/%s.so", dir, hex);
    if (access(out, R_OK) == 0) return true;
    snprintf(out, cap, "%s/%s/%s.so", root, NH_BUILD_CACHE, hex);
    return access(out, R_OK) == 0;
}

/* the object at SO_PATH loaded and its functions registered over the tables CONSTS and SPANS (N_SPANS
 * of them; the run keeps all three); when the object keeps its spans' positions and SPANS lacks
 * them, a table of them made on demand instead; its entry in *ENTRY when ENTRY is given.  False,
 * and the tables freed, when it cannot be loaded. */
/* A lowered module's functions keep per-site caches in their object's static data, which presume
 * the site's constants (a name's put remembers where that name went).  Two modules whose C is the
 * same text but whose constants differ (two modules of one shape) are one object, which the process
 * loads once: the second module bound in a process is bound to a private copy of it, which the
 * process loads apart (the copy removed once loaded; its mapping stays). */
static void *nh_dlopen_unit(NativeVM *vm, const char *so_path) {
    void *dl = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
    bool shared = false;
    for (size_t i = 0; dl && i < vm->n_dl && !shared; i++) shared = vm->dl[i] == dl;
    if (!shared) return dl;
    dlclose(dl);
    static unsigned copies;
    char priv[PATH_MAX + 256];
    snprintf(priv, sizeof priv, "%s.%ld.%u.unit.so", so_path, (long)getpid(), copies++);
    size_t len = 0;
    char *bytes = cetta_fs_read_file(so_path, &len, NULL, 0u);
    bool ok = bytes && cetta_fs_write_file(priv, bytes, len, false, NULL, 0u);
    free(bytes);
    dl = ok ? dlopen(priv, RTLD_NOW | RTLD_LOCAL) : NULL;
    unlink(priv);
    return dl;
}

static bool nh_bind_object(NativeVM *vm, const char *so_path, Atom **consts, Atom **spans, size_t n_spans,
                           NativeEntryFn *entry) {
    void *dl = nh_dlopen_unit(vm, so_path);
    NativeBindFn bind_fn = NULL;
    NativeEntryFn e = NULL;
    if (dl) {
        *(void **)(&bind_fn) = dlsym(dl, "native_module_bind");
        *(void **)(&e) = dlsym(dl, "native_module_entry");
    }
    if (!dl || !bind_fn || !e) {
        if (dl) dlclose(dl);
        free(consts); free(spans);
        return false;
    }
    const unsigned *span_count = (const unsigned *)dlsym(dl, "native_module_span_count");
    const long long *span_pos = (const long long *)dlsym(dl, "native_module_spans");
    if (span_count && span_pos && n_spans < (size_t)*span_count) {
        free(spans);
        spans = (Atom **)calloc(*span_count ? *span_count : 1u, sizeof *spans);
        if (!spans) abort();
        rc_ptr_put(&vm->span_src, spans, (void *)span_pos);
    }
    nh_keep(&vm->dl, &vm->n_dl, &vm->cap_dl, dl);
    nh_keep((void ***)&vm->tables, &vm->n_tables, &vm->cap_tables, consts);
    nh_keep((void ***)&vm->tables, &vm->n_tables, &vm->cap_tables, spans);
    bind_fn(vm, &nh_rt, consts, spans);
    vm->bound++;
    if (entry) *entry = e;
    return true;
}

/* A module's spans are its statements' positions, (c:span LINE COL END-LINE END-COL): when every one
 * is, the object keeps them as numbers (native_module_spans, native_module_span_count, appended to
 * its C), its kept tables keep none, and a run makes a span's atom when a frame's position is first
 * read there (nh_span_at) */
static bool nh_span_ints(const Atom *a, long long out[4]) {
    if (!a || a->kind != ATOM_EXPR || a->expr.len != 5u || a->expr.elems[0]->kind != ATOM_SYMBOL ||
        strcmp(atom_name_cstr(a->expr.elems[0]), "c:span") != 0)
        return false;
    for (int i = 0; i < 4; i++) {
        const Atom *x = a->expr.elems[i + 1];
        if (x->kind != ATOM_GROUNDED || x->ground.gkind != GV_INT) return false;
        out[i] = (long long)x->ground.ival;
    }
    return true;
}
static void nh_spans_into_object(RcLoweredModule *lm) {
    long long pos[4] = {0, 0, 0, 0};
    for (size_t i = 0; i < lm->spans_len; i++)
        if (!nh_span_ints(lm->spans[i], pos)) return;
    CettaByteBuffer b = {0};
    cetta_byte_buffer_put(&b, lm->c_source, lm->c_len);
    char line[160];
    int n = snprintf(line, sizeof line, "\nconst unsigned native_module_span_count = %zuu;\n"
                     "const long long native_module_spans[] = {", lm->spans_len);
    cetta_byte_buffer_put(&b, line, (size_t)n);
    for (size_t i = 0; i < lm->spans_len; i++) {
        (void)nh_span_ints(lm->spans[i], pos);
        n = snprintf(line, sizeof line, "%s%lld,%lld,%lld,%lld", i ? "," : "", pos[0], pos[1], pos[2], pos[3]);
        cetta_byte_buffer_put(&b, line, (size_t)n);
    }
    cetta_byte_buffer_put(&b, lm->spans_len ? "};\n" : "0};\n", lm->spans_len ? 3u : 4u);
    free(lm->c_source);
    lm->c_source = (char *)malloc(b.len + 1u);
    if (!lm->c_source) abort();
    memcpy(lm->c_source, b.bytes, b.len);
    lm->c_source[b.len] = '\0';
    lm->c_len = b.len;
    lm->spans_in_object = true;
    cetta_byte_buffer_free(&b);
}

/* the C compiler's run that compiles C_PATH into the object SO_PATH (through SO_TMP, renamed when it
 * succeeds; the C removed after), started with spawn: in the foreground, waited for; in the
 * background, a shell that does the same after the run may have ended, its process in *PID */
static bool nh_spawn_cc(const char *root, const char *c_path, const char *so_tmp, const char *so_path, bool background,
                        pid_t *pid_out) {
    char inc_root[PATH_MAX + 16], inc_src[PATH_MAX + 16];
    snprintf(inc_root, sizeof inc_root, "-I%s", root);
    snprintf(inc_src, sizeof inc_src, "-I%s/src", root);
    const char *cc = getenv(NH_ENV_CC);
    if (!cc || !cc[0]) cc = "gcc";
    pid_t pid = 0;
    int status = -1;
    if (background) {
        /* sh -c SCRIPT CC INC-ROOT INC-SRC SO-TMP C SO */
        char *argv[] = {"/bin/sh", "-c",
                        "\"$0\" -O2 -std=c11 -Wall -Wextra -Werror -Wno-unused-label -shared -fPIC \"$1\" \"$2\" "
                        "-o \"$3\" \"$4\" && mv -f \"$3\" \"$5\"; rm -f \"$3\" \"$4\"",
                        (char *)cc, inc_root, inc_src, (char *)so_tmp, (char *)c_path, (char *)so_path, NULL};
        if (posix_spawn(&pid, "/bin/sh", NULL, NULL, argv, environ) != 0) return false;
        *pid_out = pid;
        return true;
    }
    char *argv[] = {(char *)cc, "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-unused-label",
                    "-shared", "-fPIC", inc_root, inc_src, "-o", (char *)so_tmp, (char *)c_path, NULL};
    int sp = posix_spawnp(&pid, cc, NULL, NULL, argv, environ);
    if (sp == 0) (void)waitpid(pid, &status, 0);
    unlink(c_path);
    bool ok = sp == 0 && WIFEXITED(status) && WEXITSTATUS(status) == 0 && rename(so_tmp, so_path) == 0;
    if (!ok) unlink(so_tmp);
    return ok;
}

/* the module lowered: its C in *LM (the spans' positions appended when KEPT) and its name HEX, the
 * SHA-256 of the interface (its version, its records' sizes) and the text; the cache's directory in CACHE_DIR (made).  False when it
 * cannot be lowered. */
static bool nh_lower_named(Atom *core_code, const char *root, RcLoweredModule *lm, char hex[65], char *cache_dir,
                           size_t cache_cap, bool kept) {
    if (!NH_LOWER(core_code, lm) || !lm->ok || !lm->c_source) return false;
    if (kept) nh_spans_into_object(lm);
    CettaNativeSha256 sha;
    cetta_native_sha256_init(&sha);
    /* the interface: its version and the size of each record lowered code shares with the runtime
     * (an object compiled against another layout is another object) */
    uint64_t abi_sig[10] = {(uint64_t)NATIVE_ABI_VERSION, (uint64_t)sizeof(Atom), (uint64_t)sizeof(NativeRuntime),
                            (uint64_t)sizeof(NativeFrame), (uint64_t)sizeof(NativeGlobalIC),
                            (uint64_t)sizeof(NativeAttrIC), (uint64_t)sizeof(NativeCallIC), (uint64_t)sizeof(NativeRet),
                            (uint64_t)sizeof(MutReadCache), (uint64_t)sizeof(MutAddCache)};
    cetta_native_sha256_update(&sha, (const uint8_t *)abi_sig, sizeof abi_sig);
    cetta_native_sha256_update(&sha, (const uint8_t *)lm->c_source, lm->c_len);
    cetta_native_sha256_finish_hex(&sha, hex);
    nh_cache_dir(root, cache_dir, cache_cap);
    bool ok = cetta_fs_make_directories(cache_dir, 0755);
    const char *keep_c = getenv(NH_ENV_KEEP_C);
    if (ok && keep_c && keep_c[0]) {
        char c_keep[PATH_MAX + 192];
        snprintf(c_keep, sizeof c_keep, "%s/%s.c", cache_dir, hex);
        (void)cetta_fs_write_file(c_keep, lm->c_source, lm->c_len, false, NULL, 0u);
    }
    if (!ok) {
        free(lm->c_source); free(lm->consts); free(lm->spans);
        lm->c_source = NULL; lm->consts = lm->spans = NULL;
    }
    return ok;
}

/* the module lowered and compiled: its C's name HEX, its object compiled into the cache unless the
 * cache or the build has it, its path in SO_PATH; the tables in *LM.  False when it cannot be (the
 * host runs it). */
static bool nh_compile_module(Atom *core_code, const char *root, RcLoweredModule *lm, char hex[65],
                              char *so_path, size_t so_cap, bool kept) {
    char cache_dir[PATH_MAX + 64];
    if (!nh_lower_named(core_code, root, lm, hex, cache_dir, sizeof cache_dir, kept)) return false;
    bool ok = true;
    if (!nh_object_path(root, hex, so_path, so_cap)) {
        snprintf(so_path, so_cap, "%s/%s.so", cache_dir, hex);
        pid_t me = getpid();
        char c_tmp[PATH_MAX + 224], so_tmp[PATH_MAX + 224];
        snprintf(c_tmp, sizeof c_tmp, "%s/%s.%ld.c", cache_dir, hex, (long)me);
        snprintf(so_tmp, sizeof so_tmp, "%s/%s.%ld.so.tmp", cache_dir, hex, (long)me);
        ok = cetta_fs_write_file(c_tmp, lm->c_source, lm->c_len, false, NULL, 0u) &&
             nh_spawn_cc(root, c_tmp, so_tmp, so_path, false, NULL);
    }
    free(lm->c_source);
    lm->c_source = NULL;
    if (!ok) {
        free(lm->consts); free(lm->spans);
        lm->consts = lm->spans = NULL;
    }
    return ok;
}

/* the module lowered, compiled (cached by the SHA-256 of the interface and the text) and loaded:
 * its functions registered, its entry in *ENTRY; false when it cannot be (the host runs it) */
static bool nh_load_module(NativeVM *vm, Atom *core_code, const char *langdef_dir, NativeEntryFn *entry,
                           RcLoweredModule *lm) {
    char root[PATH_MAX], hex[65], so_path[PATH_MAX + 192];
    if (!nh_find_root(langdef_dir, root)) return false;
    if (!nh_compile_module(core_code, root, lm, hex, so_path, sizeof so_path, false)) return false;
    return nh_bind_object(vm, so_path, lm->consts, lm->spans, lm->spans_len, entry);
}

static void nh_vm_free(NativeVM *vm) {
    nh_plans_free(vm);
    free(vm->iters);
    free(vm->pins);
    free(vm->entries);
    free(vm->by_key);
    rc_ptr_clear(&vm->fns);
    rc_ptr_clear(&vm->span_src);
    for (size_t i = 0; i < vm->n_tiers; i++) {
        free(vm->tiers[i].entry); free(vm->tiers[i].path); free(vm->tiers[i].so_path);
        free(vm->tiers[i].root); free(vm->tiers[i].c_path); free(vm->tiers[i].so_tmp);
        free(vm->tiers[i].consts); free(vm->tiers[i].spans);
    }
    free(vm->tiers);
    if (vm->text_codes)
        for (size_t k = 0; k < NH_TEXT_KEYS; k++)
            for (struct NhTextCode *c = vm->text_codes[k], *n; c; c = n) { n = c->next; free(c); }
    free(vm->text_codes);
    for (size_t i = 0; i < vm->n_tables; i++) free(vm->tables[i]);
    free(vm->tables);
    /* the loaded modules stay mapped: atoms of their constant tables may still be read */
    free(vm->dl);
    *vm = (NativeVM){0};
}

/* The module run natively: its frame as the host makes it (module-frame), its lowered entry, then
 * its status: 0, or the exception reported (report).  *RAN false when the module could not be
 * lowered or loaded. */
static int nh_run_module(NativeVM *vm, Atom *core_code, const char *langdef_dir, bool *ran) {
    *ran = false;
    NativeEntryFn entry = NULL;
    RcLoweredModule lm = {0};
    if (!nh_load_module(vm, core_code, langdef_dir, &entry, &lm)) return 70;
    *ran = true;
    RcRegion rg = rc_region_begin();
    T *a[1] = {rc_metta_lift(core_code)};
    T *f = nh_call(nh_host[NH_H_MODULE_FRAME], a);
    int64_t lid = 0;
    if (!nh_is_term(f, NH_T_FRAME) || !rc_atoms_int_of(f->k[0], (uint16_t)rc_bridge_c_int, &lid)) {
        fputs(NH_FATAL ": the module has no frame\n", stderr);
        return 70;
    }
    Atom *g = rc_metta_lower(vm->A, f->k[1]);
    Atom *ns = rc_metta_lower(vm->A, f->k[2]);
    (void)rc_region_end(&rg, NULL);
    NativeRet r = entry(vm, &nh_rt, lm.consts, lm.spans, g, ns, core_code, (uint64_t)lid);
    if (native_is_ok(r)) return 0;
    rg = rc_region_begin();
    T *b[1] = {rc_metta_lift(r.outcome.term)};
    T *s = nh_call(nh_host[NH_H_REPORT], b);
    int64_t st = 1;
    if (!s || s == RC_STOPPED || !rc_atoms_int_of(s, (uint16_t)rc_bridge_c_int, &st)) st = 1;
    (void)rc_region_end(&rg, NULL);
    return (int)st;
}

/* ---- the lane's blocks of the host: a module run natively, the heap collected ---- */

/* the lane for the heap the host holds now (its state NH_HEAP_STATE), made at its first use and
 * again when the host holds another heap; NULL when it holds none */
static NativeVM nh_lane_vm;
static NativeVM *nh_lane(void) {
    T *sv = rc_metta_get_state(rc_bridge_mk_sym(NH_HEAP_STATE));
    CettaMutStore *st = sv ? rc_heap_of(sv) : NULL;
    if (!st) return NULL;
    if (nh_vm == &nh_lane_vm && nh_lane_vm.st == st) return nh_vm;
    if (!nh_named()) return NULL;
    if (nh_vm == &nh_lane_vm) nh_vm_free(&nh_lane_vm);
    nh_lane_vm.st = st;
    nh_lane_vm.A = mutstore_arena(st);
    nh_vm_singletons(&nh_lane_vm);
    nh_vm = &nh_lane_vm;
    return nh_vm;
}

/* the language's directory: its manifest's, when a compiled pipeline runs it, else "" */
static void nh_langdef_dir(char dir[PATH_MAX]) {
    dir[0] = '\0';
    const char *manifest = cetta_compiled_pipeline_manifest();
    const char *sl = manifest ? strrchr(manifest, '/') : NULL;
    if (sl && (size_t)(sl - manifest) + 1u < PATH_MAX) {
        memcpy(dir, manifest, (size_t)(sl - manifest) + 1u);
        dir[(sl - manifest) + 1] = '\0';
    }
}
/* the lane, unless the settings say the machine runs every module (NH_ENV_MODE "machine") */
/* (NH_ENV_MODE "eager": every imported module lowered and compiled at its import, as the main
 * module is: the lowered code of imported modules tested on a cold cache) */
static NativeVM *nh_lane_unless_machine(void) {
    const char *mode = getenv(NH_ENV_MODE);
    return (mode && strcmp(mode, "machine") == 0) ? NULL : nh_lane();
}

/* native:run-module CODE: the module's code run natively, (EXIT STATUS) (its exception reported,
 * NH_H_REPORT); (NO-CODE) when it is not lowered and loaded, or the settings say the machine runs
 * every module */
static T *rc_host_native_run_module_1(T *code) {
    if (!nh_named()) return NULL;
    NativeVM *vm = nh_lane_unless_machine();
    if (!vm) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    char dir[PATH_MAX];
    nh_langdef_dir(dir);
    bool ran = false;
    int status = nh_run_module(vm, rc_metta_lower(vm->A, code), dir, &ran);
    if (!ran) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    return rc_mk1((uint16_t)nh_term[NH_T_EXIT], rc_bridge_mk_int(status));
}

/* ---- lowered modules kept: an imported module's, a held module's, the prelude's ----
 * A module lowered once is kept as its tables, (LOWERED CONSTS SPANS NAME): the atoms its C reads by
 * index and the name of its compiled object, which an image keeps beside the module's code (the
 * compiled modules' cache entry, a held module's image, the prelude's image), so a later run binds
 * the object to the tables again without lowering the code. */

/* an expression of the atoms TABLE[0..N) as a term of the host */
static T *nh_table_term(Atom *const *table, size_t n) {
    T **items = (T **)malloc((n ? n : 1u) * sizeof *items);
    if (!items) abort();
    for (size_t i = 0; i < n; i++) items[i] = rc_metta_lift(table[i]);
    T *r = rc_metta_expression(NULL, items, (uint32_t)n);
    free(items);
    return r;
}
/* the atoms of the table E, which the run keeps: an expression's elements, or the items of the
 * heap's vector a list of it (LIST ID) holds (an image's: read without building an atom of them);
 * NULL when E is neither */
static Atom **nh_table_of(NativeVM *vm, const Atom *e, size_t *len) {
    Atom *const *items = NULL;
    size_t n = 0;
    uint64_t id;
    if (nh_ref(e, nh_s_rep_list, &id)) {
        if (!mutstore_vec_raw(vm->st, id, &items, &n)) return NULL;
    } else if (e && e->kind == ATOM_EXPR) {
        items = e->expr.elems;
        n = e->expr.len;
    } else {
        return NULL;
    }
    Atom **t = (Atom **)malloc((n ? n : 1u) * sizeof *t);
    if (!t) abort();
    if (n) memcpy(t, items, n * sizeof *t);
    if (len) *len = n;
    return t;
}
/* the object named HEX (64 hex digits) bound over the tables CONSTS and SPANS (expressions) */
static bool nh_bind_tables(NativeVM *vm, const Atom *consts, const Atom *spans, const char *hex, size_t hex_len) {
    char dir[PATH_MAX], root[PATH_MAX], name[65], so_path[PATH_MAX + 192];
    if (hex_len != 64u) return false;
    memcpy(name, hex, 64u);
    name[64] = '\0';
    nh_langdef_dir(dir);
    if (!nh_find_root(dir, root) || !nh_object_path(root, name, so_path, sizeof so_path)) return false;
    size_t n_spans = 0;
    Atom **c = nh_table_of(vm, consts, NULL), **s = nh_table_of(vm, spans, &n_spans);
    if (!c || !s) { free(c); free(s); return false; }
    return nh_bind_object(vm, so_path, c, s, n_spans, NULL);
}

/* native:lower CODE: the module's code lowered and compiled, its functions registered when the run
 * has a lane, and its tables answered, (LOWERED CONSTS SPANS NAME); (NO-CODE) when it is not lowered,
 * was registered already, or the settings say the machine runs every module.  A build stage that
 * writes an image (no heap of the run's) lowers and compiles only. */
static Arena nh_stage_arena;   /* a build stage's atoms, kept to the process's end */
static bool nh_stage_arena_ready;
static T *rc_host_native_lower_1(T *code) {
    if (!nh_named()) return NULL;
    const char *mode = getenv(NH_ENV_MODE);
    if (mode && strcmp(mode, "machine") == 0) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    NativeVM *vm = nh_lane();
    if (!vm && !nh_stage_arena_ready) { arena_init(&nh_stage_arena); nh_stage_arena_ready = true; }
    Atom *ca = rc_metta_lower(vm ? vm->A : &nh_stage_arena, code);
    if (vm && nh_fn_of(vm, ca)) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    char dir[PATH_MAX], root[PATH_MAX], hex[65], so_path[PATH_MAX + 192];
    nh_langdef_dir(dir);
    RcLoweredModule lm = {0};
    if (!nh_find_root(dir, root) || !nh_compile_module(ca, root, &lm, hex, so_path, sizeof so_path, true))
        return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    T *tables = rc_mk3((uint16_t)nh_term[NH_T_LOWERED], nh_table_term(lm.consts, lm.consts_len),
                       nh_table_term(lm.spans, lm.spans_in_object ? 0u : lm.spans_len), rc_bridge_mk_cstr(hex));
    if (!vm) {
        free(lm.consts); free(lm.spans);
        return tables;
    }
    if (!nh_bind_object(vm, so_path, lm.consts, lm.spans, lm.spans_len, NULL)) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    return tables;
}

/* The tables an image keeps of a module whose own code ran when the image was written (the
 * prelude's): what its functions that can run later read.  A function can run later exactly when
 * the heap holds its code (a function object's, a class's method, a code nested in one: a closure,
 * a class body run inside a function); every other code of the module ran then or can never run
 * (the module's code, the class bodies it ran, a function bound to a name rebound since).  An entry
 * of the tables is used by a code that can run later exactly when it is one of that code's atoms (a
 * subterm: the lowering takes each entry from the code that reads it); every other entry is written
 * as the empty expression, which binds no function and is read by no code that runs. */
static bool nh_is_code(const Atom *a) {
    return a && a->kind == ATOM_EXPR && a->expr.len == 10u && a->expr.elems[0]->kind == ATOM_SYMBOL &&
           strcmp(atom_name_cstr(a->expr.elems[0]), nh_term_name[NH_T_CODE]) == 0;
}
/* every atom of X put in SEEN (by address); a code met is not entered when ENTER_CODES is false,
 * but put in CODES */
static void nh_atoms_into(const Atom *x, RcPtrMap *seen, bool enter_codes, const Atom ***codes, size_t *nc,
                          size_t *cc) {
    const Atom **stack = NULL;
    size_t sp = 0, cap = 0;
    nh_keep((void ***)&stack, &sp, &cap, (void *)x);
    while (sp) {
        const Atom *a = stack[--sp];
        if (rc_ptr_get(seen, a)) continue;
        if (!enter_codes && nh_is_code(a)) {
            nh_keep((void ***)codes, nc, cc, (void *)a);
            continue;
        }
        rc_ptr_put(seen, a, (void *)a);
        if (a->kind == ATOM_EXPR)
            for (CettaExprIndex i = 0; i < a->expr.len; i++) nh_keep((void ***)&stack, &sp, &cap, a->expr.elems[i]);
    }
    free(stack);
}
/* a set of atoms by structure: open addressing on atom_hash, equal by atom_eq */
typedef struct { Atom **slot; size_t cap, len; } NhAtomSet;
static void nh_set_put(NhAtomSet *s, Atom *a) {
    if (2u * (s->len + 1u) > s->cap) {
        size_t nc = s->cap ? 2u * s->cap : 4096u;
        Atom **ns = (Atom **)calloc(nc, sizeof *ns);
        if (!ns) abort();
        for (size_t i = 0; i < s->cap; i++) {
            if (!s->slot[i]) continue;
            size_t j = (size_t)atom_hash(s->slot[i]) & (nc - 1u);
            while (ns[j]) j = (j + 1u) & (nc - 1u);
            ns[j] = s->slot[i];
        }
        free(s->slot);
        s->slot = ns;
        s->cap = nc;
    }
    size_t j = (size_t)atom_hash(a) & (s->cap - 1u);
    for (; s->slot[j]; j = (j + 1u) & (s->cap - 1u))
        if (s->slot[j] == a || atom_eq(s->slot[j], a)) return;
    s->slot[j] = a;
    s->len++;
}
static bool nh_set_has(const NhAtomSet *s, Atom *a) {
    if (!s->cap) return false;
    for (size_t j = (size_t)atom_hash(a) & (s->cap - 1u); s->slot[j]; j = (j + 1u) & (s->cap - 1u))
        if (s->slot[j] == a || atom_eq(s->slot[j], a)) return true;
    return false;
}
/* the atoms of the codes the heap ST holds (every subterm of each), by structure, into LIVE */
static void nh_heap_code_atoms(CettaMutStore *st, NhAtomSet *live) {
    RcPtrMap seen = {0}, inner = {0};
    const Atom **codes = NULL;
    size_t nc = 0, cc = 0;
    Atom *heap = mutstore_atoms(&nh_stage_arena, st);
    if (heap) nh_atoms_into(heap, &seen, false, &codes, &nc, &cc);
    for (size_t i = 0; i < nc; i++) nh_atoms_into(codes[i], &inner, true, NULL, NULL, NULL);
    for (size_t i = 0; i < inner.cap; i++)
        if (inner.slots[i].key) nh_set_put(live, (Atom *)inner.slots[i].key);
    free(codes);
    rc_ptr_clear(&seen);
    rc_ptr_clear(&inner);
}
/* the entries of TABLE (N of them) no code that can run later uses, written as () ; their count */
static size_t nh_keep_outliving(const NhAtomSet *live, Atom **table, size_t n) {
    Atom *none = atom_expr(&nh_stage_arena, NULL, 0u);
    size_t dropped = 0;
    for (size_t i = 0; i < n; i++)
        if (!nh_set_has(live, table[i])) table[i] = none, dropped++;
    return dropped;
}

/* native:lower-kept CODE: the module's code lowered and compiled for an image of the heap it ran in
 * (the prelude's; collected): its tables, (LOWERED CONSTS SPANS NAME), keep what can run later
 * (nh_keep_outliving) and are set as the heap's lazy root NH_IMAGE_ROOT, which a run reads when it
 * binds the object (nh_bind_image_now), so a run that calls the module too little to pay for the binding never
 * builds them.  True when set; (NO-CODE) when the module is not lowered, or the run has no heap. */
static T *rc_host_native_lower_kept_1(T *code) {
    if (!nh_named()) return NULL;
    NativeVM *vm = nh_lane_unless_machine();
    if (!vm) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    if (!nh_stage_arena_ready) { arena_init(&nh_stage_arena); nh_stage_arena_ready = true; }
    Atom *ca = rc_metta_lower(&nh_stage_arena, code);
    char dir[PATH_MAX], root[PATH_MAX], hex[65], so_path[PATH_MAX + 192];
    nh_langdef_dir(dir);
    RcLoweredModule lm = {0};
    if (!nh_find_root(dir, root) || !nh_compile_module(ca, root, &lm, hex, so_path, sizeof so_path, true))
        return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    size_t n_spans = lm.spans_in_object ? 0u : lm.spans_len;
    NhAtomSet live = {0};
    nh_heap_code_atoms(vm->st, &live);
    size_t dropped = nh_keep_outliving(&live, lm.consts, lm.consts_len) + nh_keep_outliving(&live, lm.spans, n_spans);
    free(live.slot);
    if (getenv("CETTA_PY_IMAGE_STATS"))
        fprintf(stderr, "image tables: %zu consts, %zu spans, %zu entries dropped\n", lm.consts_len, n_spans, dropped);
    Arena *S = &nh_stage_arena;
    Atom *el[4] = {atom_symbol(S, nh_term_name[NH_T_LOWERED]), atom_expr(S, lm.consts, (CettaExprLen)lm.consts_len),
                   atom_expr(S, lm.spans, (CettaExprLen)n_spans), atom_string(S, hex)};
    free(lm.consts); free(lm.spans);
    bool ok = mutstore_root_set_lazy_sym(vm->st, symbol_intern_cstr(g_symbols, NH_IMAGE_ROOT), atom_expr(S, el, 4u));
    return ok ? rc_bridge_mk_bool(true) : RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
}

/* native:bind CODE TABLES: the module's kept object bound over its kept tables (LOWERED CONSTS SPANS
 * NAME): True when its functions are registered (now or before); False when the run has no lane,
 * TABLES are no tables, or the object is neither in the cache nor among the build's */
static T *rc_host_native_bind_2(T *code, T *tables) {
    if (!nh_named()) return NULL;
    NativeVM *vm = nh_lane_unless_machine();
    if (!vm || !nh_is_term(tables, NH_T_LOWERED)) return rc_bridge_mk_bool(false);
    if (nh_fn_of(vm, rc_metta_lower(vm->A, code))) return rc_bridge_mk_bool(true);
    const char *hex = NULL;
    size_t hex_len = 0;
    if (!rc_bridge_str_of(tables->k[2], &hex, &hex_len)) return rc_bridge_mk_bool(false);
    return rc_bridge_mk_bool(nh_bind_tables(vm, rc_metta_lower(vm->A, tables->k[0]),
                                            rc_metta_lower(vm->A, tables->k[1]), hex, hex_len));
}

/* the prelude's object bound over the tables its image keeps (its lazy root NH_IMAGE_ROOT, (LOWERED
 * CONSTS SPANS NAME), each table an expression), read now from the image's lazy section; the run
 * keeps its copies of the tables (their atoms are the heap's, which stay) */
static bool nh_bind_image_now(NativeVM *vm) {
    vm->image_pending = false;
    const Atom *t = mutstore_lazy_take(vm->st, vm->image_token);
    if (!t || t->kind != ATOM_EXPR || t->expr.len != 4u || t->expr.elems[0]->kind != ATOM_SYMBOL ||
        strcmp(atom_name_cstr(t->expr.elems[0]), nh_term_name[NH_T_LOWERED]) != 0)
        return false;
    const Atom *h = t->expr.elems[3];
    bool bound = h->kind == ATOM_GROUNDED && h->ground.gkind == GV_STRING &&
                 nh_bind_tables(vm, t->expr.elems[1], t->expr.elems[2], h->ground.sval, h->ground.slen);
    /* the plans made while the prelude's functions had none are made again (each call site's next call) */
    if (bound) vm->epoch++;
    return bound;
}
/* native:bind-image: the prelude's image's tables taken by the lane (no root of the heap: a
 * collection neither reads nor walks them; they hold no reference), to be bound when the prelude
 * has been called on the machine enough (nh_fn_to_run): True, or False when the run has no lane or the image
 * keeps none */
static T *rc_host_native_bind_image_0(void) {
    if (!nh_named()) return NULL;
    NativeVM *vm = nh_lane_unless_machine();
    if (!vm) return rc_bridge_mk_bool(false);
    vm->image_token = mutstore_root_take_lazy_sym(vm->st, symbol_intern_cstr(g_symbols, NH_IMAGE_ROOT));
    vm->image_pending = vm->image_token != 0u;
    return rc_bridge_mk_bool(vm->image_pending);
}

/* ---- tiered lowering: an imported module runs on the machine until it has paid for its compile ----
 * Lowering a module is an optimization that must pay for itself.  Its cost is the C compiler's
 * (measured: about 0.058G instructions a run of it with the interface's header, and 47k a byte of
 * the module's C, which is about 6 KB and 20 bytes a byte of its source), so a module of S source
 * bytes is expected to cost
 * NH_COMPILE_FIXED + NH_COMPILE_PER_BYTE * S to compile; what it saves is the machine's cost of its
 * code, at least NH_MACHINE_CALL a call of one of its functions (nh_fn_to_run).  A module whose
 * object the cache holds is bound at once (native:bind); any other runs on the machine, its
 * functions' calls counted (native:tick, at each call the host makes: from the machine, from lowered
 * code, from the host) and its machine cost kept across runs in its cache entry's ENTRY.cost
 * (written at the run's end when the run moved it by at least 1/NH_COST_SHARE of the compile cost,
 * so a module that would take more runs than that to pay never writes it).  When the cost spent
 * passes the compile cost (the ski-rental rule: never more than twice the better of the two
 * choices made in hindsight), the module is lowered and its entry kept with its tables, and its
 * object is compiled by a C compiler in the background, for the next run, which binds it at the
 * import: the compiler starts at the run's end and finishes after it.  The run itself switches the
 * object in only when it is likely to run long enough to gain from it: a run that has run for a
 * time is expected to run about as long again (an online algorithm's age rule), so the compiler
 * starts at once, and the run binds the object when it is there (polled every NH_POLL_TICKS calls),
 * when the run's age is at least NH_AGE_MARGIN times the compile's expected time (its cost at
 * NH_CC_RATE instructions a nanosecond, measured); at most NH_BG_JOBS compile at once.  The run that
 * crosses pays the module's lowering (its C and tables, about 145k instructions a source line), once.
 * The main module is lowered and compiled before it runs, as before: its body is the program's loop
 * in the common case, and moving a body that is running from the machine to lowered code would take
 * on-stack replacement, which the machine does not have.  An exec'd text is tiered by its codes
 * (nh_text_tier, below). */
enum { NH_BG_JOBS = 2, NH_POLL_TICKS = 64, NH_COST_SHARE = 1024, NH_AGE_MARGIN = 4, NH_CC_RATE = 8 };
/* The cache's growth is bounded by the rule (an object is compiled only for a module that has paid
 * its compile cost on the machine; a module that would take more than NH_COST_SHARE runs to pay never
 * writes its count) and by a cap on its objects' bytes: when a compile is started and the objects
 * exceed NH_CACHE_OBJECTS_MAX, the oldest go until they fit (an entry whose object went runs on the
 * machine again, and pays for it again before it is compiled again). */
#define NH_CACHE_OBJECTS_MAX ((uint64_t)256u << 20)
static void nh_cache_trim(const char *cache_dir) {
    DIR *d = opendir(cache_dir);
    if (!d) return;
    typedef struct { time_t mtime; off_t size; char name[96]; } NhObj;
    NhObj *objs = NULL;
    size_t n = 0, cap = 0;
    uint64_t total = 0;
    struct dirent *e;
    char path[PATH_MAX + 4352];
    while ((e = readdir(d))) {
        size_t len = strlen(e->d_name);
        struct stat st;
        if (len < 4 || len >= sizeof objs->name || strcmp(e->d_name + len - 3, ".so") != 0) continue;
        snprintf(path, sizeof path, "%s/%s", cache_dir, e->d_name);
        if (stat(path, &st) != 0) continue;
        if (n == cap) {
            cap = cap ? 2u * cap : 64u;
            objs = (NhObj *)realloc(objs, cap * sizeof *objs);
            if (!objs) abort();
        }
        objs[n].mtime = st.st_mtime;
        objs[n].size = st.st_size;
        memcpy(objs[n].name, e->d_name, len + 1u);
        n++;
        total += (uint64_t)st.st_size;
    }
    closedir(d);
    while (total > NH_CACHE_OBJECTS_MAX && n) {
        size_t oldest = 0;
        for (size_t i = 1; i < n; i++) if (objs[i].mtime < objs[oldest].mtime) oldest = i;
        snprintf(path, sizeof path, "%s/%s", cache_dir, objs[oldest].name);
        if (unlink(path) == 0) total -= (uint64_t)objs[oldest].size;
        objs[oldest] = objs[--n];
    }
    free(objs);
}
#define NH_COMPILE_FIXED UINT64_C(340000000)
#define NH_COMPILE_PER_BYTE UINT64_C(950000)

/* the file a code names, (c:src PATH LINE)'s PATH, as bytes; false when it names none (exec'd code,
 * the prelude's (c:builtin)) */
static bool nh_code_file(const T *code, const char **bytes, size_t *len) {
    if (!nh_is_term(code, NH_T_CODE)) return false;
    const T *src = code->k[8];
    return RC_IS_HEAP(src) && src->n == 2u && rc_bridge_str_of(src->k[0], bytes, len);
}
static NhTier *nh_tier_by_file(NativeVM *vm, const char *bytes, size_t len) {
    if (vm->tier_last_ok && len == vm->tier_last_len && memcmp(vm->tier_last_buf, bytes, len) == 0) return vm->tier_last;
    NhTier *t = NULL;
    for (size_t i = 0; i < vm->n_tiers && !t; i++)
        if (!vm->tiers[i].text && vm->tiers[i].path_len == len && memcmp(vm->tiers[i].path, bytes, len) == 0)
            t = &vm->tiers[i];
    vm->tier_last_ok = len <= sizeof vm->tier_last_buf;
    if (vm->tier_last_ok) {
        memcpy(vm->tier_last_buf, bytes, len);
        vm->tier_last_len = len;
        vm->tier_last = t;
    }
    return t;
}
static char *nh_strdup_n(const char *s, size_t n) {
    char *d = (char *)malloc(n + 1u);
    if (!d) abort();
    memcpy(d, s, n);
    d[n] = '\0';
    return d;
}
/* a new tier at the end of the run's */
static NhTier *nh_tier_new(NativeVM *vm) {
    if (vm->n_tiers == vm->cap_tiers) {
        vm->cap_tiers = vm->cap_tiers ? 2u * vm->cap_tiers : 16u;
        vm->tiers = (NhTier *)realloc(vm->tiers, vm->cap_tiers * sizeof *vm->tiers);
        if (!vm->tiers) abort();
    }
    NhTier *t = &vm->tiers[vm->n_tiers++];
    *t = (NhTier){0};
    vm->tier_last_ok = false;
    vm->tick_last_id = -1;
    return t;
}
/* a number kept in a file of its own (ENTRY.cost), else 0 */
static uint64_t nh_read_count(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) return 0u;
    unsigned long long v = 0u;
    if (fscanf(f, "%llu", &v) != 1) v = 0u;
    fclose(f);
    return (uint64_t)v;
}

/* the run's end: each module due compiled (its compiler left to finish after the run); each module
 * still on the machine keeps the machine cost spent, when this run moved it by at least its share */
static pid_t nh_tier_pid;     /* the process the tiers are its: a child it forked leaves them alone */
static void nh_tier_at_exit(void) {
    NativeVM *vm = &nh_lane_vm;
    if (getpid() != nh_tier_pid) return;
    for (size_t i = 0; i < vm->n_tiers; i++) {
        NhTier *t = &vm->tiers[i];
        pid_t pid = 0;
        if (t->state == NH_TIER_DUE && !nh_spawn_cc(t->root, t->c_path, t->so_tmp, t->so_path, true, &pid))
            unlink(t->c_path);
        uint64_t now = t->calls * (uint64_t)NH_MACHINE_CALL;
        if (t->state != NH_TIER_MACHINE || now * NH_COST_SHARE < t->cost) continue;
        char path[PATH_MAX + 16], tmp[PATH_MAX + 64], text[32];
        snprintf(path, sizeof path, "%s.cost", t->entry);
        snprintf(tmp, sizeof tmp, "%s.%ld.tmp", path, (long)getpid());
        int n = snprintf(text, sizeof text, "%llu\n", (unsigned long long)(t->spent + now));
        if (cetta_fs_write_file(tmp, text, (size_t)n, false, NULL, 0u) && rename(tmp, path) != 0) unlink(tmp);
    }
}

/* a compiling module's object bound when it is there; a failed compile leaves the module on the
 * machine for good (this run) */
static void nh_tier_poll(NativeVM *vm) {
    for (size_t i = 0; i < vm->n_tiers; i++) {
        NhTier *t = &vm->tiers[i];
        if (t->state != NH_TIER_COMPILING) continue;
        if (t->pid > 0) {
            int status = 0;
            if (waitpid(t->pid, &status, WNOHANG) != t->pid) continue;
        } else if (access(t->so_path, R_OK) != 0) {
            continue;
        }
        vm->compiling--;
        t->state = NH_TIER_DONE;
        bool bound = access(t->so_path, R_OK) == 0 && nh_bind_object(vm, t->so_path, t->consts, t->spans, t->n_spans, NULL);
        if (!bound && access(t->so_path, R_OK) != 0) { free(t->consts); free(t->spans); }
        t->consts = t->spans = NULL;
        /* the plans made while its functions had none are made again (each call site's next call) */
        if (bound) vm->epoch++;
    }
}

/* a compiled module kept in the cache with its lowered tables: its entry ENTRY written again, as
 * pyrt:keep-code writes it (a heap of the roots code and native, (LOWERED CONSTS SPANS NAME)),
 * beside it and renamed to it, so a reader sees a whole entry or none */
static void nh_keep_entry(NativeVM *vm, const char *entry, Atom *code, Atom **consts, size_t n_consts, Atom **spans,
                          size_t n_spans, const char *hex) {
    Arena *A = vm->A;
    Atom *el[4] = {atom_symbol(A, nh_term_name[NH_T_LOWERED]), atom_expr(A, consts, (CettaExprLen)n_consts),
                   atom_expr(A, spans, (CettaExprLen)n_spans), atom_string(A, hex)};
    CettaMutStore *h = mutstore_new();
    if (!h) return;
    char tmp[PATH_MAX + 64];
    snprintf(tmp, sizeof tmp, "%s.%ld.tmp", entry, (long)getpid());
    if (mutstore_root_set_sym(h, symbol_intern_cstr(g_symbols, "code"), code) &&
        mutstore_root_set_sym(h, symbol_intern_cstr(g_symbols, NH_IMAGE_ROOT), atom_expr(A, el, 4u)) &&
        mutstore_save_file(h, tmp, NULL, 0u) && rename(tmp, entry) == 0) {
        mutstore_free(h);
        return;
    }
    unlink(tmp);
    mutstore_free(h);
}

/* the module of tier T lowered, its entry kept with its tables, and its object compiled in the
 * background (bound now when the cache or the build has it already) */
static void nh_tier_promote(NativeVM *vm, NhTier *t, bool eager) {
    if (!eager && vm->compiling >= NH_BG_JOBS) return;        /* tried again at its next call */
    t->state = NH_TIER_DONE;
    /* the module's code as its entry keeps it (the run's copy is the host's); an exec'd text's, the
     * code it was noted with */
    if (!t->text) {
        CettaMutStore *es = mutstore_load_file(t->entry, NULL, 0u);
        Atom *code = es ? mutstore_root_get_sym(es, symbol_intern_cstr(g_symbols, "code")) : NULL;
        t->code = code ? atom_deep_copy_shared(vm->A, code) : NULL;
        mutstore_free(es);
    }
    char dir[PATH_MAX], root[PATH_MAX], hex[65], cache_dir[PATH_MAX + 64], so_path[PATH_MAX + 192];
    nh_langdef_dir(dir);
    RcLoweredModule lm = {0};
    if (!t->code || !nh_find_root(dir, root) || !nh_lower_named(t->code, root, &lm, hex, cache_dir, sizeof cache_dir, true))
        return;
    nh_keep_entry(vm, t->entry, t->code, lm.consts, lm.consts_len, lm.spans, lm.spans_in_object ? 0u : lm.spans_len, hex);
    char c_path[PATH_MAX + 224], so_tmp[PATH_MAX + 224];
    bool have = nh_object_path(root, hex, so_path, sizeof so_path);
    if (!have && eager) {
        /* the settings' eager mode: compiled now, as the main module is */
        snprintf(so_path, sizeof so_path, "%s/%s.so", cache_dir, hex);
        snprintf(c_path, sizeof c_path, "%s/%s.%ld.c", cache_dir, hex, (long)getpid());
        snprintf(so_tmp, sizeof so_tmp, "%s/%s.%ld.so.tmp", cache_dir, hex, (long)getpid());
        have = cetta_fs_write_file(c_path, lm.c_source, lm.c_len, false, NULL, 0u) &&
               nh_spawn_cc(root, c_path, so_tmp, so_path, false, NULL);
    }
    if (have) {
        free(lm.c_source);
        if (nh_bind_object(vm, so_path, lm.consts, lm.spans, lm.spans_len, NULL)) vm->epoch++;
        return;
    }
    if (eager) { free(lm.c_source); free(lm.consts); free(lm.spans); return; }
    snprintf(so_path, sizeof so_path, "%s/%s.so", cache_dir, hex);
    snprintf(c_path, sizeof c_path, "%s/%s.c", cache_dir, hex);
    snprintf(so_tmp, sizeof so_tmp, "%s/%s.%ld.so.tmp", cache_dir, hex, (long)getpid());
    /* the C a compile in progress writes, made only by its compile: another run's compiles it unless
     * it is older than any compile takes */
    struct stat cst;
    pid_t pid = 0;
    struct timespec age;
    bool now = clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &age) == 0 &&
               (uint64_t)age.tv_sec * UINT64_C(1000000000) + (uint64_t)age.tv_nsec >=
                   (uint64_t)NH_AGE_MARGIN * (t->cost / NH_CC_RATE);
    bool other = stat(c_path, &cst) == 0 && time(NULL) - cst.st_mtime < 900;
    if (!other) nh_cache_trim(cache_dir);
    bool ok = other || (cetta_fs_write_file(c_path, lm.c_source, lm.c_len, false, NULL, 0u) &&
                        (!now || nh_spawn_cc(root, c_path, so_tmp, so_path, true, &pid)));
    free(lm.c_source);
    if (!ok) { free(lm.consts); free(lm.spans); return; }
    if (!other && !now) {
        t->state = NH_TIER_DUE;
        t->root = nh_strdup_n(root, strlen(root));
        t->c_path = nh_strdup_n(c_path, strlen(c_path));
        t->so_tmp = nh_strdup_n(so_tmp, strlen(so_tmp));
        t->so_path = nh_strdup_n(so_path, strlen(so_path));
        free(lm.consts); free(lm.spans);
        return;
    }
    t->state = NH_TIER_COMPILING;
    t->pid = pid;
    t->so_path = nh_strdup_n(so_path, strlen(so_path));
    t->consts = lm.consts;
    t->spans = lm.spans;
    t->n_spans = lm.spans_len;
    vm->compiling++;
}

/* native:note ENTRY CODE: an imported module the cache holds no object of (ENTRY keeps its code),
 * run on the machine and tiered: its machine cost so far (ENTRY.cost), its expected compile cost (by
 * its file's size), its body's run counted (True); False when the run has no lane */
static bool nh_tier_exit_set;
static T *rc_host_native_note_2(T *entry, T *code) {
    if (!nh_named()) return NULL;
    NativeVM *vm = nh_lane_unless_machine();
    const char *ebytes = NULL, *fbytes = NULL;
    size_t elen = 0, flen = 0;
    if (!vm || !rc_bridge_str_of(entry, &ebytes, &elen) || !nh_code_file(code, &fbytes, &flen))
        return rc_bridge_mk_bool(false);
    NhTier *t = nh_tier_by_file(vm, fbytes, flen);
    if (!t) {
        t = nh_tier_new(vm);
        t->path = nh_strdup_n(fbytes, flen);
        t->path_len = flen;
    }
    free(t->entry);
    t->entry = nh_strdup_n(ebytes, elen);
    t->code = NULL;
    t->state = NH_TIER_MACHINE;
    struct stat fst;
    uint64_t size = stat(t->path, &fst) == 0 ? (uint64_t)fst.st_size : 0u;
    t->cost = NH_COMPILE_FIXED + NH_COMPILE_PER_BYTE * size;
    char cpath[PATH_MAX + 16];
    snprintf(cpath, sizeof cpath, "%s.cost", t->entry);
    t->spent = nh_read_count(cpath);
    t->calls = 1u;
    if (!nh_tier_exit_set) { nh_tier_exit_set = true; nh_tier_pid = getpid(); atexit(nh_tier_at_exit); }
    if (vm->compiling) nh_tier_poll(vm);
    const char *mode = getenv(NH_ENV_MODE);
    bool eager = mode && strcmp(mode, "eager") == 0;
    if (eager || t->spent + (uint64_t)NH_MACHINE_CALL >= t->cost) nh_tier_promote(vm, t, eager);
    return rc_bridge_mk_bool(true);
}

/* ---- exec'd texts tiered ----
 * Exec'd and eval'd code has no file to key it by: every exec'd text names the same file
 * ("<string>", or the name compile() was given).  A text the stages compiled is noted with its entry
 * (pyrt:text-entry, the SHA-256 of the compiler, the mode, the name and the text) and its size
 * (native:note-text), tiered as an imported module is (the same rule: its machine cost kept across
 * runs in ENTRY.cost, compiled once that has passed its compile cost); its entry is written only
 * then, with its code and its lowered tables, and a later run's compile() of that text reads the
 * code from it and binds its object.  Its functions' calls are attributed to it by their codes: each
 * code of the text (its own and those nested in it) is registered by its key (its name's, qualified
 * name's and source position's), and a code a tick names is found among the codes of its key (by
 * its structure when the texts of two tiers have codes of one key). */
static inline uint32_t nh_fnv(uint32_t h, const char *b, size_t n) {
    for (size_t i = 0; i < n; i++) h = (h ^ (uint8_t)b[i]) * 16777619u;
    return (h ^ 0xffu) * 16777619u;
}
static inline uint32_t nh_fnv_int(uint32_t h, int64_t v) {
    return (h ^ (uint32_t)v ^ (uint32_t)((uint64_t)v >> 32)) * 16777619u;
}
/* a code's key: its NAME, QUALNAME and SOURCE's PATH and LINE, (c:code NAME QUALNAME ARGS NSLOTS CELLS
 * FREES FLAGS BODY (c:src PATH LINE)), the host's term or the heap's atom alike */
static uint32_t nh_text_key_t(const T *code) {
    const char *b = NULL;
    size_t n = 0;
    int64_t v = 0;
    uint32_t h = 2166136261u;
    for (int i = 0; i < 2; i++) h = rc_bridge_str_of(code->k[i], &b, &n) ? nh_fnv(h, b, n) : h;
    const T *src = code->k[8];
    if (RC_IS_HEAP(src) && src->n == 2u) {
        if (rc_bridge_str_of(src->k[0], &b, &n)) h = nh_fnv(h, b, n);
        if (rc_atoms_int_of(src->k[1], (uint16_t)rc_bridge_c_int, &v)) h = nh_fnv_int(h, v);
    }
    return h;
}
static uint32_t nh_text_key_a(const Atom *code) {
    uint32_t h = 2166136261u;
    for (int i = 1; i <= 2; i++) {
        const Atom *x = code->expr.elems[i];
        if (x->kind == ATOM_GROUNDED && x->ground.gkind == GV_STRING) h = nh_fnv(h, x->ground.sval, x->ground.slen);
    }
    const Atom *src = code->expr.elems[9];
    if (src->kind == ATOM_EXPR && src->expr.len == 3u) {
        const Atom *f = src->expr.elems[1], *l = src->expr.elems[2];
        if (f->kind == ATOM_GROUNDED && f->ground.gkind == GV_STRING) h = nh_fnv(h, f->ground.sval, f->ground.slen);
        if (l->kind == ATOM_GROUNDED && l->ground.gkind == GV_INT) h = nh_fnv_int(h, l->ground.ival);
    }
    return h;
}
static inline bool nh_is_code_atom(const Atom *x) {
    return x->kind == ATOM_EXPR && x->expr.len == 10u && x->expr.elems[0]->kind == ATOM_SYMBOL &&
           strcmp(atom_name_cstr(x->expr.elems[0]), nh_term_name[NH_T_CODE]) == 0;
}
/* each code in X (the tier's code, its own and those nested in it) registered for the tier TIER */
static void nh_text_register(NativeVM *vm, Atom *x, uint32_t tier) {
    if (x->kind != ATOM_EXPR) return;
    if (nh_is_code_atom(x)) {
        if (!vm->text_codes && !(vm->text_codes = (NhTextCode **)calloc(NH_TEXT_KEYS, sizeof *vm->text_codes))) abort();
        NhTextCode *c = (NhTextCode *)malloc(sizeof *c);
        if (!c) abort();
        uint32_t k = nh_text_key_a(x);
        *c = (NhTextCode){k, tier, x, vm->text_codes[k % NH_TEXT_KEYS]};
        vm->text_codes[k % NH_TEXT_KEYS] = c;
        vm->n_text_codes++;
    }
    for (uint32_t i = 0; i < x->expr.len; i++) nh_text_register(vm, x->expr.elems[i], tier);
}
/* the tier of the exec'd text CODE is a code of (its index plus one), or 0 */
static uint32_t nh_text_tier(NativeVM *vm, const T *code) {
    uint32_t k = nh_text_key_t(code), tier = 0;
    bool several = false;
    for (NhTextCode *c = vm->text_codes[k % NH_TEXT_KEYS]; c; c = c->next) {
        if (c->key != k) continue;
        if (tier && tier != c->tier + 1u) several = true;
        tier = c->tier + 1u;
    }
    if (several) {
        tier = 0;
        RcRegion rg = rc_region_begin();
        for (NhTextCode *c = vm->text_codes[k % NH_TEXT_KEYS]; c && !tier; c = c->next)
            if (c->key == k && rc_term_equal(code, rc_metta_lift(c->code))) tier = c->tier + 1u;
        (void)rc_region_end(&rg, NULL);
    }
    return tier;
}
/* native:note-text ENTRY CODE SIZE: an exec'd text of SIZE bytes the stages compiled (ENTRY its entry,
 * which keeps no object of it), run on the machine and tiered by its codes; False when the run has no
 * lane */
static T *rc_host_native_note_text_3(T *entry, T *code, T *size) {
    if (!nh_named()) return NULL;
    NativeVM *vm = nh_lane_unless_machine();
    const char *ebytes = NULL;
    size_t elen = 0;
    int64_t bytes = 0;
    if (!vm || !rc_bridge_str_of(entry, &ebytes, &elen) || !nh_is_term(code, NH_T_CODE) ||
        !rc_atoms_int_of(size, (uint16_t)rc_bridge_c_int, &bytes))
        return rc_bridge_mk_bool(false);
    NhTier *t = NULL;
    for (size_t i = 0; i < vm->n_tiers && !t; i++)
        if (vm->tiers[i].text && strlen(vm->tiers[i].entry) == elen && memcmp(vm->tiers[i].entry, ebytes, elen) == 0)
            t = &vm->tiers[i];
    if (t) {                                    /* the text exec'd again: its body's run counted */
        if (t->state == NH_TIER_MACHINE && t->spent + ++t->calls * (uint64_t)NH_MACHINE_CALL >= t->cost)
            nh_tier_promote(vm, t, false);
        return rc_bridge_mk_bool(true);
    }
    t = nh_tier_new(vm);
    t->text = true;
    t->entry = nh_strdup_n(ebytes, elen);
    t->code = rc_metta_lower(vm->A, code);
    nh_text_register(vm, t->code, (uint32_t)(t - vm->tiers));
    t->state = NH_TIER_MACHINE;
    t->cost = NH_COMPILE_FIXED + NH_COMPILE_PER_BYTE * (uint64_t)(bytes > 0 ? bytes : 0);
    char cpath[PATH_MAX + 16];
    snprintf(cpath, sizeof cpath, "%s.cost", t->entry);
    t->spent = nh_read_count(cpath);
    t->calls = 1u;
    if (!nh_tier_exit_set) { nh_tier_exit_set = true; nh_tier_pid = getpid(); atexit(nh_tier_at_exit); }
    if (vm->compiling) nh_tier_poll(vm);
    const char *mode = getenv(NH_ENV_MODE);
    bool eager = mode && strcmp(mode, "eager") == 0;
    if (eager || t->spent + (uint64_t)NH_MACHINE_CALL >= t->cost) nh_tier_promote(vm, t, eager);
    return rc_bridge_mk_bool(true);
}

/* native:tick CODE ID: a call of CODE the host makes (True), ID the callee's identity (its object's id
 * in the heap): counted against its module's tier (its file's, else its exec'd text's; remembered
 * for the callee last called, while the heap keeps its ids and no tier is added), which is promoted
 * when its machine cost passes its compile cost; compiles in progress polled */
static T *rc_host_native_tick_2(T *code, T *id) {
    NativeVM *vm = nh_vm;
    if (!vm || !vm->n_tiers) return rc_bridge_mk_bool(true);
    if (vm->compiling && ++vm->tier_ticks % NH_POLL_TICKS == 0u) nh_tier_poll(vm);
    int64_t fid = -1;
    (void)rc_atoms_int_of(id, (uint16_t)rc_bridge_c_int, &fid);
    if (fid < 0 || fid != vm->tick_last_id || vm->tick_last_epoch != vm->epoch) {
        const char *bytes = NULL;
        size_t len = 0;
        uint32_t ti = 0;
        if (nh_code_file(code, &bytes, &len)) {
            NhTier *ft = nh_tier_by_file(vm, bytes, len);
            ti = ft ? (uint32_t)(ft - vm->tiers) + 1u : vm->n_text_codes ? nh_text_tier(vm, code) : 0u;
        }
        vm->tick_last_id = fid;
        vm->tick_last_epoch = vm->epoch;
        vm->tick_last_tier = ti;
    }
    NhTier *t = vm->tick_last_tier ? &vm->tiers[vm->tick_last_tier - 1u] : NULL;
    if (t && t->state == NH_TIER_MACHINE && t->spent + ++t->calls * (uint64_t)NH_MACHINE_CALL >= t->cost)
        nh_tier_promote(vm, t, false);
    return rc_bridge_mk_bool(true);
}

/* native:collect: the heap collected now from the lane's roots and the host's (True) */
static T *rc_host_native_collect_0(void) {
    NativeVM *vm = nh_lane();
    if (!vm) return NULL;
    nh_collect(vm);
    return rc_bridge_mk_bool(true);
}

#endif /* RC_NATIVE_LANE_H */
