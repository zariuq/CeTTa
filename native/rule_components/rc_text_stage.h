/* rc_text_stage.h - A text stage: a rulec stage whose answers are texts, hosted in CeTTa.  A
 * lowering to C is one (a module's code objects lowered to ISO C11 one at a time, in the order the
 * lowering meets them, each once).
 *
 * What a unit becomes is the stage's: its rules and the functions they ask give its text as a
 * tree.  The stage names its words by its function text-stage:vocabulary (no arguments), which
 * answers (text:words BEGIN UNIT FINISH OUT NIL CONST PRE SPAN NESTED DECL FN CONS END CAT
 * UNIT-FORM STATE), each a term of the constructor it means, the last the state a module's lowering
 * begins in:
 *   the stage's entry applied to BEGIN gives the module's declarations' text; to (UNIT X STATE), for
 *   each unit X, (OUT TEXT STATE'); to (FINISH FNS) the text after them, FNS the functions the texts
 *   named, a list of CONS and END;
 *   a text is a tree written out in order: strings as they are, integers in decimal, (CONST X) the
 *   index of X in the module's constant table, (PRE X) X entered in that table (no text), so the
 *   constants are numbered in the order the stage asks for them, (SPAN X) the index of X in the
 *   module's span table, (NESTED X) no text, the unit X lowered after this one, (DECL T) the text T
 *   among the declarations, (FN ...) no text, a function the finish names, NIL nothing, and an
 *   expression, or a constructor of CAT's name of any arity, the texts of its elements in order;
 *   a unit is a term of UNIT-FORM's constructor (the module's code is one).
 * This host writes the trees out, numbers the constants and spans the text names into the module's
 * tables (each atom once), and keeps the queue of units still to lower.  The code is read as module
 * data with every node made anew and the atom it was made from remembered, so a constant names the
 * module's own atom.  The host keeps its terms across the stage's calls: the stage has no safepoint,
 * and each call is a region (rc_region_begin / rc_region_end) that moves only what the call made, so
 * none of them moves.
 *
 * Included by a stage's instance after its generated C, rc_cetta_bridge.h, rc_metta_ops.h and
 * rc_stage.h; RC_TEXT_STAGE_ENTRY names the function it defines. */
#ifndef RC_TEXT_STAGE_H
#define RC_TEXT_STAGE_H

#include "native/rule_components/rc_lowered_module.h"
#include "src/string_ops.h"
#include "src/symbol.h"
#include "src/u64_index.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* the stage's words, as constructors */
typedef struct {
    int begin, unit, finish, out, nil, konst, pre, span, nested, decl, fn, cons, end, unit_form;
    T *state;    /* the state a module's lowering begins in */
    bool *cat;   /* by constructor: CAT's of some arity */
} RcTextWords;

static bool rc_text_words(RcTextWords *w) {
    int j = rc_bridge_judgment_of("text-stage:vocabulary#0");
    T *v = j >= 0 ? rc_call(j, NULL) : NULL;
    if (!v || v == RC_STOPPED || !RC_IS_HEAP(v) || v->n != 16u) return false;
    int *slots[15] = {&w->begin, &w->unit, &w->finish, &w->out, &w->nil, &w->konst, &w->pre, &w->span,
                      &w->nested, &w->decl, &w->fn, &w->cons, &w->end, NULL, &w->unit_form};
    for (int i = 0; i < 15; i++) {
        T *x = v->k[i];
        if (!RC_IS_HEAP(x) || (x->flags & RC_FLAG_BYTES)) return false;
        if (slots[i]) *slots[i] = x->tag;
    }
    w->state = v->k[15];
    /* CAT's name, the constructors (NAME N) of every arity */
    const char *cat = rc_ctor_name(v->k[13]->tag);
    const char *sp = strrchr(cat, ' ');
    size_t plen = sp ? (size_t)(sp - cat) + 1u : strlen(cat);
    w->cat = (bool *)calloc((size_t)rc_nctors + 1u, sizeof(bool));
    if (!w->cat) abort();
    for (int k = 0; k < rc_nctors; k++) {   /* a name starting with CAT's PLEN bytes (most differ at the first) */
        const char *n = rc_ctor_name(k);
        size_t i = 0;
        while (i < plen && n[i] == cat[i]) i++;
        w->cat[k] = i == plen;
    }
    return true;
}

/* ── Pointer maps ───────────────────────────────────────────────────────── */
typedef struct {
    CettaU64Index index;
    void **values;
    uint32_t len, cap;
} RcTextMap;

static bool rc_text_map_get(const RcTextMap *m, const void *key, void **val) {
    uint32_t at;
    if (!cetta_u64_index_find(&m->index, (uint64_t)(uintptr_t)key, &at)) return false;
    *val = m->values[at];
    return true;
}

/* the position of KEY, VAL put there when KEY is new */
static uint32_t rc_text_map_put(RcTextMap *m, const void *key, void *val, bool *added) {
    if (m->len == m->cap) {
        uint32_t cap = m->cap ? m->cap * 2u : 64u;
        void **more = (void **)realloc(m->values, (size_t)cap * sizeof(void *));
        if (!more) abort();
        m->values = more;
        m->cap = cap;
    }
    uint32_t at = m->len;
    switch (cetta_u64_index_insert(&m->index, (uint64_t)(uintptr_t)key, at)) {
    case CETTA_GSLT_U32_INDEX_INSERTED_V1:
        m->values[m->len++] = val;
        *added = true;
        return at;
    case CETTA_GSLT_U32_INDEX_DUPLICATE_V1:
        if (!cetta_u64_index_find(&m->index, (uint64_t)(uintptr_t)key, &at)) abort();
        *added = false;
        return at;
    default:
        abort();
    }
}

static void rc_text_map_free(RcTextMap *m) {
    cetta_u64_index_free(&m->index);
    free(m->values);
    *m = (RcTextMap){0};
}

/* ── The code as module data, each node new and its atom remembered ─────── */
typedef struct {
    RcTextMap atom_of;   /* a node made here -> the atom it was made from */
    RcTextMap imm_atom;  /* an immediate (a value, no node) -> the first atom read as it */
} RcTextRead;

static T *rc_text_note(RcTextRead *rd, T *x, Atom *a) {
    bool added;
    if (RC_IS_HEAP(x)) (void)rc_text_map_put(&rd->atom_of, x, a, &added);
    else if (RC_IS_IMM(x)) (void)rc_text_map_put(&rd->imm_atom, x, a, &added);
    return x;
}

static T *rc_text_leaf(RcTextRead *rd, Atom *a) {
    switch (a->kind) {
    case ATOM_SYMBOL: {
        int c = rc_bridge_lookup(atom_symbol_current_id(a), 0u, 0u);
        if (c >= 0) return rc_text_note(rd, rc_mk((uint16_t)c, 0u), a);
        const char *b = symbol_bytes(g_symbols, atom_symbol_current_id(a));
        return rc_text_note(rd, rc_atoms_bytes((uint16_t)rc_bridge_c_symbol, (const uint8_t *)b, symbol_len(g_symbols, atom_symbol_current_id(a))), a);
    }
    case ATOM_GROUNDED:
        switch (a->ground.gkind) {
        case GV_INT: return rc_text_note(rd, rc_bridge_mk_int(a->ground.ival), a);
        case GV_FLOAT: return rc_text_note(rd, rc_bridge_mk_float(a->ground.fval), a);
        case GV_BOOL: return rc_bridge_mk_bool(a->ground.bval);
        case GV_STRING:
            return rc_text_note(rd, rc_atoms_bytes((uint16_t)rc_bridge_c_string, (const uint8_t *)a->ground.sval, a->ground.slen), a);
        case GV_BIGINT: {
            const char *cs = atom_bigint_cstr(a);
            return rc_text_note(rd, rc_bridge_mk_bigint_cstr(cs ? cs : "0"), a);
        }
        default: return NULL;
        }
    default: return NULL;
    }
}

/* an expression of N elements whose last is already made (LAST): its node */
static T *rc_text_expr(RcTextRead *rd, Atom *a, T *last);

/* A, made: a chain through last elements made without recursion along it */
static T *rc_text_read(RcTextRead *rd, Atom *a) {
    Atom *stack_chain[64];
    Atom **chain = stack_chain;
    size_t n = 0u, cap = 64u;
    Atom *cur = a;
    while (cur->kind == ATOM_EXPR && cur->expr.len > 0u) {
        if (n == cap) {
            Atom **more = (Atom **)malloc(2u * cap * sizeof(Atom *));
            if (!more) abort();
            memcpy(more, chain, n * sizeof(Atom *));
            if (chain != stack_chain) free(chain);
            chain = more;
            cap *= 2u;
        }
        chain[n++] = cur;
        cur = cur->expr.elems[cur->expr.len - 1u];
    }
    T *acc = cur->kind == ATOM_EXPR ? rc_text_note(rd, rc_mk((uint16_t)rc_bridge_c_expression, 0u), cur) : rc_text_leaf(rd, cur);
    for (size_t k = n; acc && k-- > 0u;) acc = rc_text_expr(rd, chain[k], acc);
    if (chain != stack_chain) free(chain);
    return acc;
}

static T *rc_text_expr(RcTextRead *rd, Atom *a, T *last) {
    uint32_t len = (uint32_t)a->expr.len;
    Atom *const *e = a->expr.elems;
    int c = e[0]->kind == ATOM_SYMBOL ? rc_bridge_lookup(atom_symbol_current_id(e[0]), len - 1u, 1u) : -1;
    if (c >= 0 && len == 1u) return rc_text_note(rd, rc_mk((uint16_t)c, 0u), a);   /* LAST was its head */
    uint32_t first = c >= 0 ? 1u : 0u, nk = len - first;
    T *stack_k[16];
    T **k = nk <= 16u ? stack_k : (T **)malloc((size_t)nk * sizeof(T *));
    if (!k) abort();
    bool ok = true;
    for (uint32_t i = first; i + 1u < len && ok; i++) ok = (k[i - first] = rc_text_read(rd, e[i])) != NULL;
    k[nk - 1u] = last;
    T *x = ok ? rc_text_note(rd, rc_mkv((uint16_t)(c >= 0 ? c : rc_bridge_c_expression), nk, k), a) : NULL;
    if (k != stack_k) free(k);
    return x;
}

/* the atom a node was made from, or an immediate was first read as; a node
 * made nowhere here (a shared value) has none */
static Atom *rc_text_atom(RcTextRead *rd, T *x) {
    void *a;
    if (RC_IS_HEAP(x)) return rc_text_map_get(&rd->atom_of, x, &a) ? (Atom *)a : NULL;
    return RC_IS_IMM(x) && rc_text_map_get(&rd->imm_atom, x, &a) ? (Atom *)a : NULL;
}

/* whether A is a unit: a term of UNIT-FORM's constructor */
static bool rc_text_is_unit(const RcTextWords *w, const Atom *a) {
    return a && a->kind == ATOM_EXPR && a->expr.len >= 1u && a->expr.elems[0]->kind == ATOM_SYMBOL &&
           rc_bridge_lookup(atom_symbol_current_id(a->expr.elems[0]), (uint32_t)(a->expr.len - 1u), 1u) == w->unit_form;
}

/* ── Writing the stage's text out ──────────────────────────────────────── */
typedef struct {
    RcTextWords c;
    RcTextRead rd;
    CettaByteBuffer decls, body;
    RcTextMap consts, spans, seen;   /* atom -> its index; the units met */
    T **queue;                       /* the units to lower, in order */
    size_t qhead, qlen, qcap;
    T **fns;                         /* (FN ...) in order */
    size_t nfns, capfns;
    bool bad;
} RcTextWrite;

static int64_t rc_text_index(RcTextWrite *w, RcTextMap *table, T *x) {
    Atom *a = rc_text_atom(&w->rd, x);
    if (!a) { w->bad = true; return 0; }   /* a value with no atom of the module's own */
    bool added;
    return (int64_t)rc_text_map_put(table, a, a, &added);
}

static void rc_text_put_int(CettaByteBuffer *b, int64_t v) {
    char digits[24];
    size_t n = 0u;
    uint64_t u = v < 0 ? (uint64_t)0 - (uint64_t)v : (uint64_t)v;
    do digits[sizeof digits - 1u - n++] = (char)('0' + u % 10u); while ((u /= 10u) != 0u);
    if (v < 0) digits[sizeof digits - 1u - n++] = '-';
    cetta_byte_buffer_put(b, digits + sizeof digits - n, n);
}

/* the text tree X written to OUT */
static void rc_text_write(RcTextWrite *w, T *x, CettaByteBuffer *out) {
    T *stack_items[256];
    T **st = stack_items;
    size_t sp = 0u, cap = 256u;
    st[sp++] = x;
    while (sp && !w->bad) {
        T *t = st[--sp];
        int64_t iv;
        const char *s;
        size_t n;
        if (rc_atoms_int_of(t, (uint16_t)rc_bridge_c_int, &iv)) { rc_text_put_int(out, iv); continue; }
        if (rc_bridge_str_of(t, &s, &n)) { cetta_byte_buffer_put(out, s, n); continue; }
        if (!RC_IS_HEAP(t) || (t->flags & RC_FLAG_BYTES)) { w->bad = true; break; }
        int tag = t->tag;
        if (tag == w->c.nil) continue;
        if (tag == w->c.konst) { rc_text_put_int(out, rc_text_index(w, &w->consts, t->k[0])); continue; }
        if (tag == w->c.pre) { (void)rc_text_index(w, &w->consts, t->k[0]); continue; }
        if (tag == w->c.span) { rc_text_put_int(out, rc_text_index(w, &w->spans, t->k[0])); continue; }
        if (tag == w->c.nested) {
            Atom *a = rc_text_atom(&w->rd, t->k[0]);
            bool added;
            if (!a) { w->bad = true; break; }
            (void)rc_text_map_put(&w->seen, a, a, &added);
            if (!added) continue;
            if (w->qlen == w->qcap) {
                w->qcap = w->qcap ? 2u * w->qcap : 32u;
                w->queue = (T **)realloc(w->queue, w->qcap * sizeof(T *));
                if (!w->queue) abort();
            }
            w->queue[w->qlen++] = t->k[0];
            continue;
        }
        if (tag == w->c.decl) { rc_text_write(w, t->k[0], &w->decls); continue; }
        if (tag == w->c.fn) {
            if (w->nfns == w->capfns) {
                w->capfns = w->capfns ? 2u * w->capfns : 32u;
                w->fns = (T **)realloc(w->fns, w->capfns * sizeof(T *));
                if (!w->fns) abort();
            }
            w->fns[w->nfns++] = t;
            continue;
        }
        /* a sequence: an expression of the texts, or CAT's: its elements in order */
        if (tag != rc_bridge_c_expression && !w->c.cat[tag]) { w->bad = true; break; }
        uint32_t len = tag == rc_bridge_c_expression ? rc_seq_len(t) : t->n;
        if (sp + len > cap) {
            size_t ncap = cap;
            while (sp + len > ncap) ncap *= 2u;
            T **more = (T **)malloc(ncap * sizeof(T *));
            if (!more) abort();
            memcpy(more, st, sp * sizeof(T *));
            if (st != stack_items) free(st);
            st = more;
            cap = ncap;
        }
        if (tag == rc_bridge_c_expression) {
            T *stack_e[16];
            T **e = len <= 16u ? stack_e : (T **)malloc((size_t)len * sizeof(T *));
            if (!e) abort();
            RcSeqIt it;
            T *el;
            uint32_t i = 0u;
            rc_seq_it(&it, t);
            while (rc_seq_next(&it, &el)) e[i++] = el;
            for (uint32_t j = len; j-- > 0u;) st[sp++] = e[j];
            if (e != stack_e) free(e);
        } else {
            for (uint32_t j = len; j-- > 0u;) st[sp++] = t->k[j];
        }
    }
    if (st != stack_items) free(st);
}

/* The stage's entry applied to INPUT, its answer's text written to OUT while the call's region is
 * open; then only what the host keeps leaves the region (the answer's state, when it has one, and
 * the functions its text names), everything else the call made, the text with it, freed.  The
 * answer's state, or NULL when the call failed or left no text. */
static T *rc_text_lower(RcTextWrite *w, T *input, CettaByteBuffer *out, bool stated) {
    RcRegion region = rc_region_begin();
    T *args[1] = {input};
    T *res = rc_call(rc_stage_entry, args);
    T *text = res;
    if (stated) {
        if (!res || !RC_IS_HEAP(res) || res->tag != (uint16_t)w->c.out) return NULL;
        text = res->k[0];
    }
    if (!text) return NULL;
    size_t fn0 = w->nfns;
    rc_text_write(w, text, out);
    uint32_t nkeep = (uint32_t)(w->nfns - fn0) + 1u;
    T *stack_keep[8];
    T **keep = nkeep <= 8u ? stack_keep : (T **)malloc((size_t)nkeep * sizeof(T *));
    if (!keep) abort();
    keep[0] = stated ? res->k[1] : RC_NUL_symbolic(w->c.nil);
    for (uint32_t i = 1u; i < nkeep; i++) keep[i] = w->fns[fn0 + i - 1u];
    T *kept = rc_region_end(&region, rc_mkv((uint16_t)rc_bridge_c_expression, nkeep, keep));
    if (keep != stack_keep) free(keep);
    for (uint32_t i = 1u; i < nkeep; i++) w->fns[fn0 + i - 1u] = kept->k[i];
    return kept->k[0];
}

/* ── The entry: a module's code lowered, its text and tables in *OUT ───── */
bool RC_TEXT_STAGE_ENTRY(Atom *core_code, RcLoweredModule *out) {
    memset(out, 0, sizeof *out);
    rc_stage_init();
    RcTextWrite w = {0};
    if (rc_stage_entry < 0) return false;

    RcHeap h = {0};
    rc_heap_swap(&h);
    rc_runtime_init(RC_STAGE_YOUNG_CHUNK);
    bool ok = rc_text_words(&w.c) && rc_text_is_unit(&w.c, core_code);
    T *module = ok ? rc_text_read(&w.rd, core_code) : NULL;
    ok = module != NULL && rc_text_lower(&w, RC_NUL_symbolic(w.c.begin), &w.decls, false) != NULL;
    bool added;
    if (ok) (void)rc_text_map_put(&w.seen, core_code, core_code, &added);
    T *state = w.c.state;
    T *pending = module;
    while (ok && !w.bad && pending) {
        state = rc_text_lower(&w, rc_mk2((uint16_t)w.c.unit, pending, state), &w.body, true);
        ok = state != NULL;
        pending = w.qhead < w.qlen ? w.queue[w.qhead++] : NULL;
    }
    if (ok && !w.bad) {
        T *fns = RC_NUL_symbolic(w.c.end);
        for (size_t i = w.nfns; i-- > 0u;) fns = rc_mk2((uint16_t)w.c.cons, w.fns[i], fns);
        ok = rc_text_lower(&w, rc_mk1((uint16_t)w.c.finish, fns), &w.body, false) != NULL;
    }
    ok = ok && !w.bad;
    rc_runtime_reset();
    rc_heap_swap(&h);
    rc_heap_free(&h);

    if (ok) {
        size_t total = w.decls.len + w.body.len + 1u;
        char *src = (char *)malloc(total + 1u);
        if (!src) abort();
        memcpy(src, w.decls.bytes, w.decls.len);
        src[w.decls.len] = '\n';
        memcpy(src + w.decls.len + 1u, w.body.bytes, w.body.len);
        src[total] = '\0';
        out->c_source = src;
        out->c_len = total;
        out->consts = (Atom **)malloc((w.consts.len ? w.consts.len : 1u) * sizeof(Atom *));
        out->spans = (Atom **)malloc((w.spans.len ? w.spans.len : 1u) * sizeof(Atom *));
        if (!out->consts || !out->spans) abort();
        for (uint32_t i = 0u; i < w.consts.len; i++) out->consts[i] = (Atom *)w.consts.values[i];
        for (uint32_t i = 0u; i < w.spans.len; i++) out->spans[i] = (Atom *)w.spans.values[i];
        out->consts_len = w.consts.len;
        out->spans_len = w.spans.len;
        out->ok = true;
    }
    cetta_byte_buffer_free(&w.decls);
    cetta_byte_buffer_free(&w.body);
    rc_text_map_free(&w.consts);
    rc_text_map_free(&w.spans);
    rc_text_map_free(&w.seen);
    rc_text_map_free(&w.rd.atom_of);
    rc_text_map_free(&w.rd.imm_atom);
    free(w.c.cat);
    free(w.queue);
    free(w.fns);
    return ok;
}

#endif /* RC_TEXT_STAGE_H */
