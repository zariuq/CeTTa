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

#include <dlfcn.h>
#include <limits.h>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>

#include "native/compiled_pipeline.h"
#include "src/library_fs.h"
#include "src/native_sha256.h"

extern char **environ;

/* a lowered function, registered by its code */
typedef struct {
    Atom *code_atom;
    NativeFn fn;
    Atom *const *consts;
    Atom *const *spans;
    uint8_t fast_call;
} NhFnEntry;

enum { NH_NSINGLETONS = 16 };

/* the native lane's state for one run */
struct NativeVM {
    CettaMutStore *st;          /* the heap the host keeps (&py-store) */
    Arena *A;                   /* its arena: the atoms lowered code holds */
    NativeFrame *native_top;    /* the innermost frame of lowered code */
    RcPtrMap fns;               /* code atom -> NhFnEntry */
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
};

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

/* the lowered function of a code object: the heap keeps its own copy of a function's code, equal
 * to the module's, so a code is found by its structure, each copy remembered by its address */
static NhFnEntry nh_no_fn;
static NhFnEntry *nh_fn_of(NativeVM *vm, const Atom *code) {
    if (!code) return NULL;
    NhFnEntry *e = (NhFnEntry *)rc_ptr_get(&vm->fns, code);
    if (e) return e == &nh_no_fn ? NULL : e;
    for (size_t i = 0; i < vm->n_entries && !e; i++)
        if (atom_eq(vm->entries[i]->code_atom, (Atom *)code)) e = vm->entries[i];
    rc_ptr_put(&vm->fns, code, e ? e : &nh_no_fn);
    return e;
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
static SymbolId nh_s_plan, nh_s_plan_none, nh_s_guard_field, nh_s_guard_is, nh_s_act_own, nh_s_act_method,
    nh_s_act_put_own, nh_s_act_call, nh_s_act_construct, nh_s_act_no_init, nh_s_fb_value, nh_s_dict,
    nh_s_rep_dict, nh_s_rep_list, nh_s_rep_host_only, nh_s_rep_range, nh_s_rep_iter, nh_s_rep_tuple;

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
    nh_s_act_own = symbol_intern_cstr(g_symbols, "act:own");
    nh_s_act_method = symbol_intern_cstr(g_symbols, "act:method");
    nh_s_act_put_own = symbol_intern_cstr(g_symbols, "act:put-own");
    nh_s_act_call = symbol_intern_cstr(g_symbols, "act:call");
    nh_s_act_construct = symbol_intern_cstr(g_symbols, "act:construct");
    nh_s_act_no_init = symbol_intern_cstr(g_symbols, "act:no-init");
    nh_s_fb_value = symbol_intern_cstr(g_symbols, "fb:value");
    nh_s_dict = symbol_intern_cstr(g_symbols, "dict");
    nh_s_rep_dict = symbol_intern_cstr(g_symbols, NH_REP_DICT);
    nh_s_rep_list = symbol_intern_cstr(g_symbols, NH_REP_LIST);
    nh_s_rep_host_only = symbol_intern_cstr(g_symbols, NH_REP_HOST_ONLY);
    nh_s_rep_range = symbol_intern_cstr(g_symbols, NH_REP_RANGE);
    nh_s_rep_iter = symbol_intern_cstr(g_symbols, NH_REP_LOOP_ITERATOR);
    nh_s_rep_tuple = symbol_intern_cstr(g_symbols, NH_REP_TUPLE);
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
            if (nh_forms[k].form == NH_FORM_SYMBOL && a->sym_id == nh_form_sym[k]) return nh_form_word[k];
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
static T *nh_span(NativeFrame *nf) {
    return (nf->cur_span >= 0 && nf->spans) ? rc_metta_lift(nf->spans[nf->cur_span]) : nh_nul(nh_term[NH_T_NO_SPAN]);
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
    NhFnEntry *ent = nh_fn_of(vm, rc_metta_lower(vm->A, frame->k[3]));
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
            NhFnEntry *ent = nh_fn_of(vm, ca);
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
    return ent->fn(vm, &nh_rt, ent->consts, ent->spans, g, ns, ent->code_atom, 0, NULL, (uint64_t)lid);
}

/* ---- plans: what an operation does without the host ----
 * The host makes a plan for an operation's operands (its plan-getattr, -setattr, -method, -call:
 * (plan GUARD DEPS ACTION) or (plan:none)); the operation keeps it in its inline cache and does its
 * action itself while the guard holds of its operands and the heap's containers DEPS keep the
 * versions they had.  The plan language:
 *   GUARD (guard:field HEAD FIELD KEY): the operand is (HEAD ID), its record's FIELD is KEY;
 *         (guard:is X): the operand is X;
 *   DEPS  the ids of the heap's keyed containers whose versions keep the plan valid;
 *   ACTION (act:own FIELD DHEAD NAME FALLBACK): the entry NAME of the dict (DHEAD ID) the record
 *         keeps in FIELD, else FALLBACK's value (fb:value V);
 *         (act:method FIELD DHEAD NAME F): that entry, else F called with the operand first;
 *         (act:put-own FIELD DHEAD NAME): the entry NAME of that dict given the value;
 *         (act:call CODE TOTAL DEFAULTS GLOBALS): the lowered function of CODE called with its
 *         arguments, the defaults after them;
 *         (act:construct OHEAD ((FIELD V) ...) DICT INIT): a new record (OHEAD ID) of those
 *         fields, its dict (dict FIELD DHEAD) a new keyed container, then INIT, a call
 *         (act:call ...) with it first or (act:no-init); its answer other than NONE the host's
 *         init-result-error;
 *         anything else: no action (the host does the operation).
 * A plan of no guard (plan:none) is kept against the operand's form. */

enum { NH_ACT_NONE, NH_ACT_OWN, NH_ACT_METHOD, NH_ACT_PUT_OWN, NH_ACT_CALL, NH_ACT_CONSTRUCT };
enum { NH_G_FIELD, NH_G_IS, NH_G_SHAPE };

typedef struct NhPlan NhPlan;
struct NhPlan {
    NhPlan *all_next;
    uint32_t gen;                 /* the heap's collections when it was made (ids are reused after one) */
    uint8_t act, guard;
    bool fb_value, has_dict;
    SymbolId g_head, g_field;     /* (guard:field HEAD FIELD KEY) */
    Atom *key;                    /* the field's value, or the operand itself (guard:is) */
    uint64_t shape;               /* (plan:none): the operands' form */
    uint32_t ndeps;
    uint64_t *dep_id, *dep_ver;
    uint64_t watch_seen;          /* the heap's watch epoch when its DEPS were last seen at their versions */
    MutReadCache gcache;          /* the guard's field, by the receivers' shape */
    MutReadCache dcache;          /* own, method, put-own: the record's dict field, by its shape */
    SymbolId field, dhead;        /* own, method, put-own: the dict (DHEAD ID) the record keeps in FIELD */
    Atom *value;                  /* own: its fallback; method: the class's function */
    NhFnEntry *fn;                /* call: the lowered function, its arity, its defaults, its globals */
    uint32_t total, ndflt;
    Atom **dflts;
    Atom *g;
    SymbolId ohead, dfield, ddhead; /* construct: the instance (OHEAD ID), its dict (DDHEAD ID) in DFIELD */
    uint32_t nfields;
    SymbolId *fsym;
    Atom **fval;
    MutAddCache *fcache;          /* construct: each field's write, and the dict's after them */
    Atom *ohead_atom, *ddhead_atom;
    NhPlan *init;                 /* construct: its INIT's call, or NULL */
};

static inline bool nh_head_is(const Atom *a, SymbolId head, uint32_t len) {
    return a && a->kind == ATOM_EXPR && a->expr.len == len && a->expr.elems[0]->kind == ATOM_SYMBOL &&
           a->expr.elems[0]->sym_id == head;
}
static inline bool nh_int_of(const Atom *a, int64_t *v) {
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_INT) return false;
    *v = a->ground.ival;
    return true;
}
static inline bool nh_sym_of(const Atom *a, SymbolId *s) {
    if (!a || a->kind != ATOM_SYMBOL) return false;
    *s = a->sym_id;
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
        return ((uint64_t)a->expr.elems[0]->sym_id << 8) | 2u;
    if (a->kind == ATOM_GROUNDED) return ((uint64_t)a->ground.gkind << 8) | 3u;
    return 4u;
}
static inline bool nh_same(const Atom *a, const Atom *b) { return a == b || (a && b && atom_eq((Atom *)a, (Atom *)b)); }

/* whether plan P holds of operand V: its guard, then its dependencies, seen once while the heap's
 * watch epoch holds (each dependency is watched: a write to one moves the epoch, and only then are
 * their versions read again) */
static bool nh_plan_holds(NativeVM *vm, NhPlan *p, NativeWord v) {
    if (!p || p->gen != vm->epoch) return false;
    if (p->guard == NH_G_SHAPE) return p->shape == nh_shape(v);
    if (p->guard == NH_G_IS) {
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
/* (act:call CODE TOTAL DEFAULTS GLOBALS) into P; false when CODE has no lowered function to call so */
static bool nh_plan_call_of(NativeVM *vm, NhPlan *p, const Atom *a) {
    int64_t total;
    if (!nh_head_is(a, nh_s_act_call, 5u) || !nh_int_of(a->expr.elems[2], &total) || total < 0 || total > 15)
        return false;
    NhFnEntry *ent = nh_fn_of(vm, a->expr.elems[1]);
    const Atom *ds = a->expr.elems[3];
    if (!ent || !ent->fast_call || ds->kind != ATOM_EXPR || ds->expr.len > (uint32_t)total) return false;
    p->act = NH_ACT_CALL;
    p->fn = ent;
    p->total = (uint32_t)total;
    p->ndflt = ds->expr.len;
    p->dflts = (Atom **)malloc((p->ndflt ? p->ndflt : 1u) * sizeof *p->dflts);
    if (!p->dflts) abort();
    for (uint32_t i = 0; i < p->ndflt; i++) p->dflts[i] = ds->expr.elems[i];
    p->g = a->expr.elems[4];
    return true;
}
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
    } else if (nh_head_is(a, nh_s_act_call, 5u)) {
        (void)nh_plan_call_of(vm, p, a);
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
        if (ok && nh_head_is(init, nh_s_act_call, 5u)) {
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

/* the lowered function of plan P called with N arguments (the defaults after them) */
static NativeRet nh_plan_invoke(NativeVM *vm, const NhPlan *p, const NativeWord *args, int n) {
    const NhFnEntry *e = p->fn;
    if (n == (int)p->total) return e->fn(vm, &nh_rt, e->consts, e->spans, p->g, p->g, e->code_atom, n, args, 0u);
    NativeWord filled[16];
    int total = (int)p->total;
    for (int i = 0; i < n; i++) filled[i] = args[i];
    for (int i = n; i < total; i++) filled[i] = nh_nv_of_atom(vm, p->dflts[i - (total - (int)p->ndflt)]);
    return e->fn(vm, &nh_rt, e->consts, e->spans, p->g, p->g, e->code_atom, total, filled, 0u);
}
static inline bool nh_plan_takes(const NhPlan *p, int n) {
    return n <= (int)p->total && n >= (int)p->total - (int)p->ndflt;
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
static NativeRet nh_load_cellref(NativeVM *vm, NativeFrame *nf, int64_t slot) {
    Atom *c = NULL;
    (void)mutstore_vec_get(vm->st, nh_frame_materialize(vm, nf), (size_t)slot, &c);
    return native_ok(c ? nh_nv_of_atom(vm, c) : NW_UNBOUND);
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
/* names: a dict's entry read and written by the operation's cache; any other namespace, a name a
 * dict lacks, and a value only the host reads are the host's */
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
static inline bool nh_fast_name_put(NativeVM *vm, NativeFrame *nf, Atom *name, NativeWord v, MutAddCache *ac, NativeRet *out) {
    uint64_t did;
    if (!nh_dict_of(vm, nf->ns, &did) || !mutstore_omap_put_cached(vm->st, did, name, nh_atom_of_nv(vm, v), ac))
        return false;
    *out = native_ok(NW_NONE);
    return true;
}
/* attributes: by the plan the host made for the receiver */
static inline bool nh_fast_attr_get(NativeVM *vm, NativeWord obj, Atom *name, NativeAttrIC *ic, NativeRet *out) {
    NhPlan *p = (NhPlan *)ic->plan;
    if (!nh_plan_holds(vm, p, obj))
        ic->plan = p = nh_plan_make(vm, NH_H_PLAN_GETATTR, nh_t(vm, obj), rc_metta_lift(name), obj);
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
    if (p->act != NH_ACT_PUT_OWN) return false;
    uint64_t id, did;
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
    if (p->act != NH_ACT_METHOD) return false;
    Atom *v = NULL;
    int got = nh_own_get(vm, p, obj, name, &ic->rcache, &v);
    if (got > 0 && !nh_host_only(v)) { *out = native_ok(nh_nv_of_atom(vm, v)); return true; }
    if (got == 0) { *is_unbound_out = true; *out = native_ok(nh_nv_of_atom(vm, p->value)); return true; }
    return false;
}
/* calls: by the plan the host made for the callee */
static inline bool nh_fast_call(NativeVM *vm, NativeFrame *nf, NativeWord fn, const NativeWord *args, int nargs,
                                NativeCallIC *ic, NativeRet *out) {
    NhPlan *p = (NhPlan *)ic->plan;
    if (!nh_plan_holds(vm, p, fn))
        ic->plan = p = nh_plan_make(vm, NH_H_PLAN_CALL, nh_t(vm, fn), rc_bridge_mk_int(nargs), fn);
    if (p->act == NH_ACT_CALL && nh_plan_takes(p, nargs)) { *out = nh_plan_invoke(vm, p, args, nargs); return true; }
    if (p->act != NH_ACT_CONSTRUCT || nargs >= 15 || (!p->init ? nargs != 0 : !nh_plan_takes(p->init, nargs + 1)))
        return false;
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

static void nh_register_fn(NativeVM *vm, Atom *code_atom, NativeFn fn, Atom *const *consts,
                           Atom *const *spans, uint8_t fast_call) {
    NhFnEntry *e = (NhFnEntry *)malloc(sizeof *e);
    if (!e) abort();
    *e = (NhFnEntry){code_atom, fn, consts, spans, fast_call};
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
 * namespaces, codes), the for loops' cursors, and what the compiled host keeps between calls (its
 * states and its spaces' rows); a reference is a value (HEAD ID ...) or a record's field as the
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
    for (size_t i = 0; i < rc_metta_nstates; i++)
        nh_root_atom(&as, &na, &ca, rc_metta_lower(vm->A, rc_metta_states[i].value));
    for (size_t i = 0; i < rc_metta_nspaces; i++)
        for (size_t r = 0; r < rc_metta_spaces[i].n; r++)
            nh_root_atom(&as, &na, &ca, rc_metta_lower(vm->A, rc_metta_spaces[i].rows[r]));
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
static void nh_keep(void ***arr, size_t *n, size_t *cap, void *p) {
    if (*n == *cap) {
        *cap = *cap ? 2u * *cap : 8u;
        *arr = (void **)realloc(*arr, *cap * sizeof **arr);
        if (!*arr) abort();
    }
    (*arr)[(*n)++] = p;
}

/* the module lowered, compiled (cached by the SHA-256 of the interface and the text) and loaded:
 * its functions registered, its entry in *ENTRY; false when it cannot be (the host runs it) */
static bool nh_load_module(NativeVM *vm, Atom *core_code, const char *langdef_dir, NativeEntryFn *entry,
                           RcLoweredModule *lm) {
    char root[PATH_MAX];
    if (!nh_find_root(langdef_dir, root)) return false;
    if (!NH_LOWER(core_code, lm) || !lm->ok || !lm->c_source) return false;
    CettaNativeSha256 sha;
    cetta_native_sha256_init(&sha);
    uint64_t abi_sig[4] = {(uint64_t)NATIVE_ABI_VERSION, (uint64_t)sizeof(Atom),
                           (uint64_t)sizeof(NativeRuntime), (uint64_t)sizeof(NativeFrame)};
    cetta_native_sha256_update(&sha, (const uint8_t *)abi_sig, sizeof abi_sig);
    cetta_native_sha256_update(&sha, (const uint8_t *)lm->c_source, lm->c_len);
    char hex[65];
    cetta_native_sha256_finish_hex(&sha, hex);
    const char *env_cache = getenv(NH_ENV_CACHE_DIR);
    char cache_dir[PATH_MAX + 64];
    if (env_cache && env_cache[0]) snprintf(cache_dir, sizeof cache_dir, "%s", env_cache);
    else snprintf(cache_dir, sizeof cache_dir, "%s/%s", root, NH_CACHE);
    bool ok = cetta_fs_make_directories(cache_dir, 0755);
    char so_path[PATH_MAX + 192];
    snprintf(so_path, sizeof so_path, "%s/%s.so", cache_dir, hex);
    const char *keep_c = getenv(NH_ENV_KEEP_C);
    if (ok && keep_c && keep_c[0]) {
        char c_keep[PATH_MAX + 192];
        snprintf(c_keep, sizeof c_keep, "%s/%s.c", cache_dir, hex);
        (void)cetta_fs_write_file(c_keep, lm->c_source, lm->c_len, false, NULL, 0u);
    }
    if (ok && access(so_path, R_OK) != 0) {
        pid_t me = getpid();
        char c_tmp[PATH_MAX + 224], so_tmp[PATH_MAX + 224];
        snprintf(c_tmp, sizeof c_tmp, "%s/%s.%ld.c", cache_dir, hex, (long)me);
        snprintf(so_tmp, sizeof so_tmp, "%s/%s.%ld.so.tmp", cache_dir, hex, (long)me);
        ok = cetta_fs_write_file(c_tmp, lm->c_source, lm->c_len, false, NULL, 0u);
        if (ok) {
            char inc_root[PATH_MAX + 16], inc_src[PATH_MAX + 16];
            snprintf(inc_root, sizeof inc_root, "-I%s", root);
            snprintf(inc_src, sizeof inc_src, "-I%s/src", root);
            const char *cc = getenv(NH_ENV_CC);
            if (!cc || !cc[0]) cc = "gcc";
            char *argv[] = {(char *)cc, "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-unused-label",
                            "-shared", "-fPIC", inc_root, inc_src, "-o", so_tmp, c_tmp, NULL};
            pid_t pid = 0;
            int status = -1;
            int sp = posix_spawnp(&pid, cc, NULL, NULL, argv, environ);
            if (sp == 0) (void)waitpid(pid, &status, 0);
            unlink(c_tmp);
            ok = sp == 0 && WIFEXITED(status) && WEXITSTATUS(status) == 0 && rename(so_tmp, so_path) == 0;
            if (!ok) unlink(so_tmp);
        }
    }
    free(lm->c_source);
    lm->c_source = NULL;
    void *dl = ok ? dlopen(so_path, RTLD_NOW | RTLD_LOCAL) : NULL;
    NativeBindFn bind_fn = NULL;
    if (dl) {
        *(void **)(&bind_fn) = dlsym(dl, "native_module_bind");
        *(void **)entry = dlsym(dl, "native_module_entry");
    }
    if (!dl || !bind_fn || !*entry) {
        if (dl) dlclose(dl);
        free(lm->consts); free(lm->spans);
        lm->consts = lm->spans = NULL;
        return false;
    }
    nh_keep(&vm->dl, &vm->n_dl, &vm->cap_dl, dl);
    nh_keep((void ***)&vm->tables, &vm->n_tables, &vm->cap_tables, lm->consts);
    nh_keep((void ***)&vm->tables, &vm->n_tables, &vm->cap_tables, lm->spans);
    bind_fn(vm, &nh_rt, lm->consts, lm->spans);
    return true;
}

static void nh_vm_free(NativeVM *vm) {
    nh_plans_free(vm);
    free(vm->iters);
    for (size_t i = 0; i < vm->n_entries; i++) free(vm->entries[i]);
    free(vm->entries);
    rc_ptr_clear(&vm->fns);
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

/* native:run-module CODE: the module's code run natively, (EXIT STATUS) (its exception reported,
 * NH_H_REPORT); (NO-CODE) when it is not lowered and loaded, or the settings say the machine runs
 * every module (NH_ENV_MODE "machine") */
static T *rc_host_native_run_module_1(T *code) {
    if (!nh_named()) return NULL;
    const char *mode = getenv(NH_ENV_MODE);
    NativeVM *vm = (mode && strcmp(mode, "machine") == 0) ? NULL : nh_lane();
    if (!vm) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    /* the language's directory: its manifest's, when a compiled pipeline runs it */
    char dir[PATH_MAX] = "";
    const char *manifest = cetta_compiled_pipeline_manifest();
    const char *sl = manifest ? strrchr(manifest, '/') : NULL;
    if (sl && (size_t)(sl - manifest) + 1u < sizeof dir) {
        memcpy(dir, manifest, (size_t)(sl - manifest) + 1u);
        dir[(sl - manifest) + 1] = '\0';
    }
    bool ran = false;
    int status = nh_run_module(vm, rc_metta_lower(vm->A, code), dir, &ran);
    if (!ran) return RC_NUL_symbolic(nh_term[NH_T_NO_CODE]);
    return rc_mk1((uint16_t)nh_term[NH_T_EXIT], rc_bridge_mk_int(status));
}

/* native:collect: the heap collected now from the lane's roots and the host's (True) */
static T *rc_host_native_collect_0(void) {
    NativeVM *vm = nh_lane();
    if (!vm) return NULL;
    nh_collect(vm);
    return rc_bridge_mk_bool(true);
}

#endif /* RC_NATIVE_LANE_H */
