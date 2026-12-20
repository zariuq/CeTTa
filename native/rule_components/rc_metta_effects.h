/* rc_metta_effects.h - the effects of a module compiled from MeTTa functions
 * (native/gslt_rulec_direct_v1.c's functions), beside the pure operations of rc_metta_ops.h:
 *   - the programs' states, (bind! &NAME (new-state INIT)) at a program's top level:
 *     (get-state &NAME) the value last set, or the state's INIT (metta:state-init#1 of the name)
 *     when none was; (change-state! &NAME V) sets V and answers the state's name;
 *   - the programs' spaces, (bind! &NAME (new-space)): (add-atom &NAME A) keeps the atom A, and
 *     (collapse (match &NAME PATTERN TEMPLATE)) answers TEMPLATE for each atom PATTERN matches, in
 *     the atoms' order (the atoms are ground; PATTERN's variables, written (%var K), bind their parts);
 *   - (collapse (gslt:entry:ENTRY (quote CONFIG))): the module's entry ENTRY run on CONFIG in a heap
 *     of its own (a run that collects at its safepoint never moves what the caller holds), its value
 *     V answered as ((gslt:result:ENTRY V)), or () when the run has none;
 *   - (__cetta_lib_NAME ARGS...): a native operation of CeTTa's system and fs libraries.
 * A value kept beyond a call (a state's, a space's atom) is a static term, made once (rc_make_static:
 * what it shares with other static terms is not copied again).  And the module's values as CeTTa's
 * atoms, for a native store that keeps atoms: rc_metta_lift reads an atom as a static term, the same
 * term for the same atom each time (kept by the atom's address), and rc_metta_lower writes a term as
 * an atom, the atom it was read from when it was read (kept by the term's address), so a value that
 * goes out and comes back is a lookup each way.  rc_metta_effects_reset forgets them all (a new run).
 * Included inside a module instance's translation unit after rc_metta_ops.h.
 * Label: trusted (each effect states the PeTTa lane's). */
#ifndef RC_METTA_EFFECTS_H
#define RC_METTA_EFFECTS_H

#include "native/rule_components/rc_metta_effects_decls.h"
#include "src/library.h"

/* ---- atoms and terms ---- */

typedef struct { const void *key; void *val; } RcPtrSlot;
typedef struct { RcPtrSlot *slots; size_t cap, len; } RcPtrMap;

static inline size_t rc_ptr_hash(const void *p) {
    uint64_t h = (uint64_t)(uintptr_t)p * UINT64_C(0x9e3779b97f4a7c15);
    return (size_t)(h ^ (h >> 29));
}
static void *rc_ptr_get(const RcPtrMap *m, const void *key) {
    if (!m->cap) return NULL;
    for (size_t i = rc_ptr_hash(key) & (m->cap - 1u);; i = (i + 1u) & (m->cap - 1u)) {
        if (!m->slots[i].key) return NULL;
        if (m->slots[i].key == key) return m->slots[i].val;
    }
}
static void rc_ptr_put(RcPtrMap *m, const void *key, void *val) {
    if (2u * (m->len + 1u) > m->cap) {
        size_t cap = m->cap ? 2u * m->cap : 1024u;
        RcPtrSlot *s = (RcPtrSlot *)calloc(cap, sizeof *s);
        if (!s) abort();
        for (size_t i = 0; i < m->cap; i++) {
            if (!m->slots[i].key) continue;
            size_t j = rc_ptr_hash(m->slots[i].key) & (cap - 1u);
            while (s[j].key) j = (j + 1u) & (cap - 1u);
            s[j] = m->slots[i];
        }
        free(m->slots);
        m->slots = s;
        m->cap = cap;
    }
    size_t i = rc_ptr_hash(key) & (m->cap - 1u);
    while (m->slots[i].key && m->slots[i].key != key) i = (i + 1u) & (m->cap - 1u);
    if (!m->slots[i].key) m->len++;
    m->slots[i].key = key;
    m->slots[i].val = val;
}
static void rc_ptr_clear(RcPtrMap *m) { free(m->slots); *m = (RcPtrMap){0}; }

static RcPtrMap rc_metta_lifted;   /* atom -> its static term */
static RcPtrMap rc_metta_lowered;  /* static term -> the atom it was read from */

/* ATOM as a static term of the module (an immediate or a shared term where it is one) */
RC_METTA_OP T *rc_metta_lift(const Atom *a) {
    if (!a) return NULL;
    bool truth;
    /* a truth value of the PeTTa lane (true, false, True, False), whatever its spelling: a boolean */
    if (a->kind == ATOM_SYMBOL && petta_semantics_truth_value(a, &truth)) return rc_bridge_mk_bool(truth);
    if (a->kind != ATOM_EXPR) {
        if (a->kind == ATOM_GROUNDED && (a->ground.gkind == GV_FLOAT || a->ground.gkind == GV_BIGINT ||
                                         (a->ground.gkind == GV_STRING && a->ground.slen > 1u))) {
            T *hit = (T *)rc_ptr_get(&rc_metta_lifted, a);
            if (hit) return hit;
            T *t = rc_make_static(rc_bridge_from_atom(a));
            rc_ptr_put(&rc_metta_lifted, a, t);
            rc_ptr_put(&rc_metta_lowered, t, (void *)a);
            return t;
        }
        return rc_make_static(rc_bridge_from_atom(a));
    }
    T *hit = (T *)rc_ptr_get(&rc_metta_lifted, a);
    if (hit) return hit;
    uint32_t len = (uint32_t)a->expr.len;
    T *t;
    if (len == 0u) t = rc_bridge_empty_expr();
    else {
        int c = -1;
        if (a->expr.elems[0]->kind == ATOM_SYMBOL) c = rc_bridge_lookup(atom_symbol_current_id(a->expr.elems[0]), len - 1u, 1u);
        if (c >= 0 && len == 1u) t = RC_NUL_symbolic(c);
        else {
            uint32_t n = c >= 0 ? len - 1u : len, off = c >= 0 ? 1u : 0u;
            T stack_h;
            (void)stack_h;
            T **kids = (T **)malloc((size_t)n * sizeof(T *));
            if (!kids) abort();
            for (uint32_t i = 0; i < n; i++) kids[i] = rc_metta_lift(a->expr.elems[i + off]);
            /* the node built young, then made static: its children are static already */
            t = rc_make_static(rc_mkv((uint16_t)(c >= 0 ? c : rc_bridge_c_expression), n, kids));
            free(kids);
        }
    }
    rc_ptr_put(&rc_metta_lifted, a, t);
    if (RC_IS_HEAP(t)) rc_ptr_put(&rc_metta_lowered, t, (void *)a);
    return t;
}

/* X as an atom: the atom a static term was read from, else made in ARENA */
RC_METTA_OP Atom *rc_metta_lower(Arena *arena, const T *x) {
    if (!x) return NULL;
    if (RC_IS_HEAP(x) && x->space == RC_SPACE_STATIC) {
        Atom *a = (Atom *)rc_ptr_get(&rc_metta_lowered, x);
        if (a) return a;
    }
    if (RC_IS_HEAP(x) && !(x->flags & RC_FLAG_BYTES)) {
        /* an expression or an application: its parts lowered the same way (a part read from an atom
         * is that atom) */
        if (x->tag == (uint16_t)rc_bridge_c_expression) {
            uint32_t n = rc_seq_len(x);
            if (n == 0u) return atom_expr(arena, NULL, 0u);
            Atom **el = (Atom **)malloc((size_t)n * sizeof *el);
            if (!el) abort();
            RcSeqIt it;
            T *e;
            uint32_t i = 0u;
            rc_seq_it(&it, x);
            while (rc_seq_next(&it, &e)) el[i++] = rc_metta_lower(arena, e);
            Atom *r = atom_expr(arena, el, n);
            free(el);
            return r;
        }
        if (rc_bridge_ctor_is_expr[x->tag]) {
            uint32_t n = x->n + 1u;
            Atom **el = (Atom **)malloc((size_t)n * sizeof *el);
            if (!el) abort();
            el[0] = atom_symbol_id(arena, rc_bridge_ctor_symbol(x->tag));
            for (uint32_t i = 0; i < x->n; i++) el[i + 1u] = rc_metta_lower(arena, x->k[i]);
            Atom *r = atom_expr(arena, el, n);
            free(el);
            return r;
        }
    }
    return rc_bridge_to_atom(arena, x);
}

/* ---- the programs' states ---- */

typedef struct { SymbolId sym; T *value; } RcMettaState;
static RcMettaState *rc_metta_states;
static size_t rc_metta_nstates, rc_metta_capstates;
static int rc_metta_state_init_judgment = -2;

/* the state found last: a program asks one state (a host's heap) far more often than the others */
static size_t rc_metta_state_last;
static RcMettaState *rc_metta_state(T *name) {
    SymbolId sym;
    if (!rc_bridge_sym_of(name, &sym)) return NULL;
    if (rc_metta_state_last < rc_metta_nstates && rc_metta_states[rc_metta_state_last].sym == sym)
        return &rc_metta_states[rc_metta_state_last];
    for (size_t i = 0; i < rc_metta_nstates; i++)
        if (rc_metta_states[i].sym == sym) return &rc_metta_states[rc_metta_state_last = i];
    if (rc_metta_nstates == rc_metta_capstates) {
        size_t cap = rc_metta_capstates ? 2u * rc_metta_capstates : 16u;
        RcMettaState *g = (RcMettaState *)realloc(rc_metta_states, cap * sizeof *g);
        if (!g) abort();
        rc_metta_states = g;
        rc_metta_capstates = cap;
    }
    rc_metta_states[rc_metta_nstates] = (RcMettaState){sym, NULL};
    return &rc_metta_states[rc_metta_nstates++];
}

RC_METTA_OP T *rc_metta_get_state(T *name) {
    RcMettaState *s = rc_metta_state(name);
    if (!s) return NULL;
    if (!s->value) {
        if (rc_metta_state_init_judgment == -2) rc_metta_state_init_judgment = rc_bridge_judgment_of("metta:state-init#1");
        if (rc_metta_state_init_judgment < 0) return NULL;
        T *args[1] = {name};
        T *v = rc_call(rc_metta_state_init_judgment, args);
        if (!v || v == RC_STOPPED) return NULL;
        /* (the state's slot may have moved while INIT ran) */
        s = rc_metta_state(name);
        s->value = rc_make_static(v);
    }
    return s->value;
}

RC_METTA_OP T *rc_metta_change_state(T *name, T *value) {
    RcMettaState *s = rc_metta_state(name);
    if (!s) return NULL;
    s->value = rc_make_static(value);
    return name;
}

/* ---- the programs' spaces ----
 * A space keeps its atoms in order (a removed atom leaves a hole, NULL) and an index of them by
 * their structural hash, so a match by a ground pattern (one of no placeholder) reads only the atoms
 * equal to it, as a membership asks. */

typedef struct {
    SymbolId sym;
    T **atoms;
    size_t n, cap, live;
    uint32_t *index;        /* open addressing over the atoms' hashes: an atom's position plus one, 0 empty */
    uint64_t *index_hash;
    size_t index_cap, index_used;
} RcMettaSpace;
static RcMettaSpace *rc_metta_spaces;
static size_t rc_metta_nspaces, rc_metta_capspaces;

static void rc_metta_index_put(RcMettaSpace *sp, size_t at, uint64_t h);
static uint64_t rc_metta_hash(const T *x);
static int rc_metta_space_init_judgment = -2;
/* a space's first atoms: those of the file its program imports into it (metta:space-init#1 of its
 * name, an expression of them), none when it imports none */
static void rc_metta_space_init(RcMettaSpace *sp, T *name) {
    if (rc_metta_space_init_judgment == -2) rc_metta_space_init_judgment = rc_bridge_judgment_of("metta:space-init#1");
    if (rc_metta_space_init_judgment < 0) return;
    T *args[1] = {name};
    T *first = rc_call(rc_metta_space_init_judgment, args);
    int64_t n = first && first != RC_STOPPED ? rc_metta_len(first) : -1;
    if (n <= 0) return;
    sp->atoms = (T **)malloc((size_t)n * sizeof *sp->atoms);
    if (!sp->atoms) abort();
    sp->cap = (size_t)n;
    for (int64_t i = 0; i < n; i++) {
        T *kept = rc_make_static(rc_metta_at(first, (uint32_t)i));
        sp->atoms[sp->n] = kept;
        rc_metta_index_put(sp, sp->n, rc_metta_hash(kept));
        sp->n++;
        sp->live++;
    }
}

static RcMettaSpace *rc_metta_space(T *name) {
    SymbolId sym;
    if (!rc_bridge_sym_of(name, &sym)) return NULL;
    for (size_t i = 0; i < rc_metta_nspaces; i++) if (rc_metta_spaces[i].sym == sym) return &rc_metta_spaces[i];
    if (rc_metta_nspaces == rc_metta_capspaces) {
        size_t cap = rc_metta_capspaces ? 2u * rc_metta_capspaces : 8u;
        RcMettaSpace *g = (RcMettaSpace *)realloc(rc_metta_spaces, cap * sizeof *g);
        if (!g) abort();
        rc_metta_spaces = g;
        rc_metta_capspaces = cap;
    }
    rc_metta_spaces[rc_metta_nspaces] = (RcMettaSpace){.sym = sym};
    size_t at = rc_metta_nspaces++;
    rc_metta_space_init(&rc_metta_spaces[at], name);
    return &rc_metta_spaces[at];
}

/* a term's structural hash, the same for every spelling rc_atoms_equal takes as equal: a symbol by
 * its id, a string, a big integer by its bytes, a number, an expression by its elements */
static uint64_t rc_metta_hash(const T *x) {
    uint64_t h = UINT64_C(0xcbf29ce484222325);
    SymbolId sym;
    const char *s;
    size_t n;
    int64_t iv;
    double fv;
    bool bv;
    const uint8_t *bb;
    size_t bn;
    if (rc_atoms_int_of(x, (uint16_t)rc_bridge_c_int, &iv)) return (uint64_t)iv * UINT64_C(0x9e3779b97f4a7c15) ^ 1u;
    if (rc_atoms_bool_of(x, &bv)) return bv ? 2u : 3u;
    if (rc_bridge_str_of(x, &s, &n)) {
        for (size_t i = 0; i < n; i++) h = (h ^ (uint8_t)s[i]) * UINT64_C(0x100000001b3);
        return h ^ 4u;
    }
    if (rc_bridge_sym_of(x, &sym)) return (uint64_t)sym * UINT64_C(0xbf58476d1ce4e5b9) ^ 5u;
    if (rc_atoms_float_of(x, &fv)) {
        uint64_t bits;
        memcpy(&bits, &fv, sizeof bits);
        return bits * UINT64_C(0x94d049bb133111eb) ^ 6u;
    }
    if (rc_atoms_bigint_of(x, &bb, &bn)) {
        for (size_t i = 0; i < bn; i++) h = (h ^ bb[i]) * UINT64_C(0x100000001b3);
        return h ^ 7u;
    }
    int64_t len = rc_metta_len(x);
    if (len < 0) return 8u;
    h ^= (uint64_t)len;
    for (int64_t i = 0; i < len; i++) {
        h ^= rc_metta_hash(rc_metta_at(x, (uint32_t)i));
        h *= UINT64_C(0x100000001b3);
        h ^= h >> 29;
    }
    return h;
}

static void rc_metta_index_put(RcMettaSpace *sp, size_t at, uint64_t h) {
    if (2u * (sp->index_used + 1u) > sp->index_cap) {
        size_t cap = sp->index_cap ? 2u * sp->index_cap : 64u;
        uint32_t *ix = (uint32_t *)calloc(cap, sizeof *ix);
        uint64_t *ih = (uint64_t *)malloc(cap * sizeof *ih);
        if (!ix || !ih) abort();
        for (size_t i = 0; i < sp->index_cap; i++) {
            if (!sp->index[i]) continue;
            size_t j = (size_t)sp->index_hash[i] & (cap - 1u);
            while (ix[j]) j = (j + 1u) & (cap - 1u);
            ix[j] = sp->index[i];
            ih[j] = sp->index_hash[i];
        }
        free(sp->index);
        free(sp->index_hash);
        sp->index = ix;
        sp->index_hash = ih;
        sp->index_cap = cap;
    }
    size_t j = (size_t)h & (sp->index_cap - 1u);
    while (sp->index[j]) j = (j + 1u) & (sp->index_cap - 1u);
    sp->index[j] = (uint32_t)at + 1u;
    sp->index_hash[j] = h;
    sp->index_used++;
}
/* the index made again from the atoms that are there (after removals) */
static void rc_metta_index_rebuild(RcMettaSpace *sp) {
    free(sp->index);
    free(sp->index_hash);
    sp->index = NULL;
    sp->index_hash = NULL;
    sp->index_cap = sp->index_used = 0;
    for (size_t i = 0; i < sp->n; i++)
        if (sp->atoms[i]) rc_metta_index_put(sp, i, rc_metta_hash(sp->atoms[i]));
}

RC_METTA_OP T *rc_metta_space_add(T *name, T *atom) {
    RcMettaSpace *sp = rc_metta_space(name);
    if (!sp) return NULL;
    if (sp->n == sp->cap) {
        size_t cap = sp->cap ? 2u * sp->cap : 16u;
        T **g = (T **)realloc(sp->atoms, cap * sizeof *g);
        if (!g) abort();
        sp->atoms = g;
        sp->cap = cap;
    }
    T *kept = rc_make_static(atom);
    sp->atoms[sp->n] = kept;
    rc_metta_index_put(sp, sp->n, rc_metta_hash(kept));
    sp->n++;
    sp->live++;
    return rc_metta_true();
}

/* (remove-atom &NAME ATOM): every atom equal to ATOM removed, as the PeTTa lane removes them */
RC_METTA_OP T *rc_metta_space_remove(T *name, T *atom) {
    RcMettaSpace *sp = rc_metta_space(name);
    if (!sp) return NULL;
    uint64_t h = rc_metta_hash(atom);
    bool removed = false;
    for (size_t j = sp->index_cap ? (size_t)h & (sp->index_cap - 1u) : 0u; sp->index_cap && sp->index[j];
         j = (j + 1u) & (sp->index_cap - 1u)) {
        size_t at = sp->index[j] - 1u;
        if (sp->index_hash[j] != h || !sp->atoms[at] || !rc_atoms_equal(sp->atoms[at], atom)) continue;
        sp->atoms[at] = NULL;
        sp->live--;
        removed = true;
    }
    if (removed) {
        /* the holes closed up, the atoms' order kept */
        size_t k = 0;
        for (size_t i = 0; i < sp->n; i++) if (sp->atoms[i]) sp->atoms[k++] = sp->atoms[i];
        sp->n = k;
        rc_metta_index_rebuild(sp);
    }
    return rc_metta_true();
}

/* a placeholder (%var K) of a pattern: K, else -1 */
static int64_t rc_metta_placeholder(const T *x) {
    rc_metta_init();
    if (!rc_metta_is_app(x) || x->n != 1u) return -1;
    SymbolId sym = rc_bridge_ctor_symbol(x->tag);
    if (sym == SYMBOL_ID_NONE || !symbol_eq_cstr(g_symbols, sym, "%var")) return -1;
    int64_t k;
    return rc_atoms_int_of(x->k[0], (uint16_t)rc_bridge_c_int, &k) && k >= 0 && k < 64 ? k : -1;
}
/* PATTERN matched against the ground ATOM, its placeholders bound in B */
static bool rc_metta_match_atom(const T *p, T *atom, T **b) {
    int64_t k = rc_metta_placeholder(p);
    if (k >= 0) {
        if (b[k]) return rc_atoms_equal(b[k], atom);
        b[k] = atom;
        return true;
    }
    int64_t np = rc_metta_len(p), nr = rc_metta_len(atom);
    if (np < 0 || nr < 0) return rc_atoms_equal(p, atom);
    if (np != nr) return false;
    for (int64_t i = 0; i < np; i++)
        if (!rc_metta_match_atom(rc_metta_at(p, (uint32_t)i), rc_metta_at(atom, (uint32_t)i), b)) return false;
    return true;
}
/* TEMPLATE with its placeholders replaced by their values */
static T *rc_metta_instantiate(T *t, T *const *b) {
    int64_t k = rc_metta_placeholder(t);
    if (k >= 0) return b[k] ? b[k] : t;
    int64_t n = rc_metta_len(t);
    if (n <= 0) return t;
    T *stack_buf[16];
    T **buf = n <= 16 ? stack_buf : (T **)malloc((size_t)n * sizeof(T *));
    if (!buf) abort();
    bool same = true;
    for (int64_t i = 0; i < n; i++) {
        T *e = rc_metta_at(t, (uint32_t)i);
        buf[i] = rc_metta_instantiate(e, b);
        if (buf[i] != e) same = false;
    }
    T *r = same ? t : rc_metta_expression(NULL, buf, (uint32_t)n);
    if (buf != stack_buf) free(buf);
    return r;
}

/* whether X holds a placeholder (%var K) */
static bool rc_metta_has_placeholder(const T *x) {
    if (rc_metta_placeholder(x) >= 0) return true;
    int64_t n = rc_metta_len(x);
    for (int64_t i = 0; i < n; i++)
        if (rc_metta_has_placeholder(rc_metta_at(x, (uint32_t)i))) return true;
    return false;
}

RC_METTA_OP T *rc_metta_space_match(T *name, T *pattern, T *tmpl) {
    RcMettaSpace *sp = rc_metta_space(name);
    if (!sp) return NULL;
    size_t n = 0, cap = 0;
    T **out = NULL;
    if (!rc_metta_has_placeholder(pattern)) {
        /* a ground pattern: the atoms equal to it, in their order */
        uint64_t h = rc_metta_hash(pattern);
        size_t hits = 0;
        for (size_t j = sp->index_cap ? (size_t)h & (sp->index_cap - 1u) : 0u; sp->index_cap && sp->index[j];
             j = (j + 1u) & (sp->index_cap - 1u)) {
            size_t at = sp->index[j] - 1u;
            if (sp->index_hash[j] == h && sp->atoms[at] && rc_atoms_equal(sp->atoms[at], pattern)) hits++;
        }
        T **all = hits ? (T **)malloc(hits * sizeof *all) : NULL;
        if (hits && !all) abort();
        for (size_t i = 0; i < hits; i++) all[i] = tmpl;
        T *r = rc_metta_expression(NULL, all, (uint32_t)hits);
        free(all);
        return r;
    }
    for (size_t i = 0; i < sp->n; i++) {
        T *b[64] = {0};
        if (!rc_metta_match_atom(pattern, sp->atoms[i], b)) continue;
        if (n == cap) {
            cap = cap ? 2u * cap : 8u;
            T **g = (T **)realloc(out, cap * sizeof *g);
            if (!g) abort();
            out = g;
        }
        out[n++] = rc_metta_instantiate(tmpl, b);
    }
    T *r = rc_metta_expression(NULL, out, (uint32_t)n);
    free(out);
    return r;
}

/* ---- a nested run of the module's entry ---- */

/* X, made of terms of another heap, copied into the current one (what is static, an immediate or
 * foreign stays as it is; a part shared stays shared) */
static T *rc_metta_copy_in(T *x, RcPtrMap *seen) {
    if (!RC_IS_HEAP(x) || x->space == RC_SPACE_STATIC) return x;
    T *done = (T *)rc_ptr_get(seen, x);
    if (done) return done;
    T *y;
    if (x->flags & RC_FLAG_BYTES) {
        /* an empty one too is an object of its own, tagged as X is (rc_atoms_bytes) */
        y = rc_atoms_bytes(x->tag, rc_bytes(x), x->n);
        y->tag = x->tag;
        y->flags = x->flags & (uint8_t)~RC_FLAG_FWD;
    } else {
        y = rc_mk(x->tag, x->n);
        y->flags = x->flags & (uint8_t)~RC_FLAG_FWD;
        for (uint32_t i = 0; i < x->n; i++) y->k[i] = rc_metta_copy_in(x->k[i], seen);
    }
    rc_ptr_put(seen, x, y);
    return y;
}

#define RC_METTA_NEST_MAX 256
static RC_HEAP_LOCAL RcHeap rc_metta_nest_heaps[RC_METTA_NEST_MAX];
static RC_HEAP_LOCAL size_t rc_metta_nest_depth;

RC_METTA_OP T *rc_metta_nested_entry(T *entry, T *config) {
    const char *s;
    size_t n;
    char name[160];
    if (!rc_bridge_str_of(entry, &s, &n) || n >= sizeof name) return NULL;
    memcpy(name, s, n);
    name[n] = '\0';
    /* the entry's judgment and its result's head, kept per entry (one entry in a module, usually) */
    static RC_HEAP_LOCAL struct { const T *name; int j; T *wrap; } known[4];
    int j = -1;
    T *wrap = NULL;
    for (int i = 0; i < 4 && !wrap; i++)
        if (known[i].name == entry) { j = known[i].j; wrap = known[i].wrap; }
    if (!wrap) {
        j = rc_bridge_judgment_of(name);
        char w[192];
        snprintf(w, sizeof w, "gslt:result:%s", name);
        wrap = rc_bridge_mk_sym(w);
        if (RC_IS_HEAP(entry) && entry->space == RC_SPACE_STATIC) {
            for (int i = 3; i > 0; i--) known[i] = known[i - 1];
            known[0].name = entry; known[0].j = j; known[0].wrap = wrap;
        }
    }
    if (j < 0 || rc_metta_nest_depth >= RC_METTA_NEST_MAX) return NULL;
    if (rc_safepoint_judgment < 0 || !rc_safepoint_reach[j]) {
        /* a run that cannot reach the module's safepoint (none in the module, or none its judgment
         * reaches) collects nothing the caller holds: it runs in the caller's heap, nothing copied in
         * or out */
        T *args0[1] = {config};
        T *v0 = rc_call(j, args0);
        if (!v0 || v0 == RC_STOPPED) return rc_bridge_empty_expr();
        T *one0[2] = {wrap, v0};
        T *answer0 = rc_metta_expression(NULL, one0, 2u);
        return rc_metta_expression(NULL, &answer0, 1u);
    }
    RcHeap *h = &rc_metta_nest_heaps[rc_metta_nest_depth++];
    bool (*stop)(void) = rc_stop_hook;
    void (*no_value)(int, int, T *const *) = rc_no_value_hook;
    rc_heap_swap(h);   /* the nested heap current, the caller's in *h */
    rc_stop_hook = stop;
    rc_no_value_hook = no_value;
    rc_runtime_init(0);
    RcPtrMap seen = {0};
    T *args[1] = {rc_metta_copy_in(config, &seen)};
    rc_ptr_clear(&seen);
    T *v = rc_call(j, args);
    rc_heap_swap(h);   /* the caller's heap current again, the nested one in *h */
    T *result = NULL;
    if (v && v != RC_STOPPED) {
        T *copy = rc_metta_copy_in(v, &seen);
        rc_ptr_clear(&seen);
        T *one[2] = {wrap, copy};
        T *answer = rc_metta_expression(NULL, one, 2u);
        result = rc_metta_expression(NULL, &answer, 1u);
    } else result = rc_bridge_empty_expr();
    /* the nested heap emptied for the next run at this depth (its chunks kept) */
    rc_heap_swap(h);
    rc_runtime_reset();
    rc_heap_swap(h);
    rc_metta_nest_depth--;
    return result;
}

/* ---- CeTTa's native library operations ---- */

static T *rc_metta_native_library(T *head, T *const *args, uint32_t n) {
    SymbolId sym;
    if (!rc_bridge_sym_of(head, &sym)) return NULL;
    ArenaMark mark;
    Arena *a = rc_metta_scratch(&mark);
    Atom *atoms[3];
    for (uint32_t i = 0u; i < n; i++) atoms[i] = rc_bridge_to_atom(a, args[i]);
    CettaCallOutcome out = {0};
    T *result = NULL;
    if (cetta_library_call_sessionless(a, atom_symbol_id(a, sym), atoms, n, &out) && out.kind == CETTA_CALL_VALUE && out.term)
        result = rc_metta_from_atom(out.term);
    arena_reset(a, mark);
    return result;
}
RC_METTA_OP T *rc_metta_native_library_0(T *head) { return rc_metta_native_library(head, NULL, 0u); }
RC_METTA_OP T *rc_metta_native_library_1(T *head, T *a) { T *k[1] = {a}; return rc_metta_native_library(head, k, 1u); }
RC_METTA_OP T *rc_metta_native_library_2(T *head, T *a, T *b) { T *k[2] = {a, b}; return rc_metta_native_library(head, k, 2u); }
RC_METTA_OP T *rc_metta_native_library_3(T *head, T *a, T *b, T *c) { T *k[3] = {a, b, c}; return rc_metta_native_library(head, k, 3u); }

/* ---- a diagnosis ----
 * With RC_METTA_DIAGNOSE set, a capability that has no value is printed on standard error: its
 * judgment and its arguments (as atoms), the place a compiled program and its PeTTa reading part. */
static void rc_metta_diagnose_no_value(int judgment, int n, T *const *args) {
    ArenaMark mk;
    Arena *sa = rc_metta_scratch(&mk);
    fprintf(stderr, "no value: %s", rc_ctor_name(judgment));
    for (int i = 0; i < n; i++) {
        char *txt = atom_to_string(sa, rc_bridge_to_atom(sa, args[i]));
        fprintf(stderr, " | %.400s", txt ? txt : "?");
    }
    fputc('\n', stderr);
    arena_reset(sa, mk);
}

/* ---- a new run ---- */

RC_METTA_OP void rc_metta_effects_reset(void) {
    rc_no_value_hook = getenv("RC_METTA_DIAGNOSE") ? rc_metta_diagnose_no_value : NULL;
    free(rc_metta_states);
    rc_metta_states = NULL;
    rc_metta_nstates = rc_metta_capstates = 0;
    for (size_t i = 0; i < rc_metta_nspaces; i++) {
        free(rc_metta_spaces[i].atoms);
        free(rc_metta_spaces[i].index);
        free(rc_metta_spaces[i].index_hash);
    }
    free(rc_metta_spaces);
    rc_metta_spaces = NULL;
    rc_metta_nspaces = rc_metta_capspaces = 0;
    rc_ptr_clear(&rc_metta_lifted);
    rc_ptr_clear(&rc_metta_lowered);
    rc_free_statics();
    rc_metta_state_init_judgment = -2;
}

#endif /* RC_METTA_EFFECTS_H */
