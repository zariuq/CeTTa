/* mutstore_metta_ops.h - the heap of native/mutstore as the operations a module compiled from MeTTa
 * functions calls (the host namespace heap: of native/gslt_rulec_direct_v1.c): the operations of the
 * authored heap of the PeTTa lane (langdef/python/host_heap.metta), argument for argument and answer
 * for answer, on the heap's objects (vectors, keyed containers, records, cells, named roots).
 *
 * A heap is a number naming a CettaMutStore of this instance: heap:new makes an empty one, heap:load
 * one from a snapshot.  A value the heap keeps is the module's value as an atom of the heap's arena
 * (rc_metta_lower, rc_metta_effects.h), and a value read is the atom as a static term (rc_metta_lift):
 * a value that goes in and comes out is the same term.  A key only looked up is an atom of a scratch
 * arena, forgotten after the call.  An operation on an id no object has answers as host_heap.metta's
 * does: the default it is given, False, or (Error (OPERATION ID) BadId).
 * Included inside a module instance's translation unit after rc_metta_effects.h.
 * Label: trusted (each operation states host_heap.metta's). */
#ifndef MUTSTORE_METTA_OPS_H
#define MUTSTORE_METTA_OPS_H

#include "native/mutstore/mutstore.h"

/* an operation the module may not call (the closure of its entries decides) */
#define RC_HEAP_OP static __attribute__((unused))

#define RC_HEAPS_MAX 64
static CettaMutStore *rc_heaps[RC_HEAPS_MAX];
static bool rc_heap_owned[RC_HEAPS_MAX];

/* the heap a number names, or NULL */
static inline CettaMutStore *rc_heap_of(T *h) {
    int64_t i;
    if (!rc_atoms_int_of(h, (uint16_t)rc_bridge_c_int, &i) || i < 0 || i >= RC_HEAPS_MAX) return NULL;
    return rc_heaps[i];
}
/* a heap given a number (OWNED: freed with the run's heaps) */
static T *rc_heap_number(CettaMutStore *st, bool owned) {
    for (int i = 0; i < RC_HEAPS_MAX; i++)
        if (!rc_heaps[i]) { rc_heaps[i] = st; rc_heap_owned[i] = owned; return rc_bridge_mk_int(i); }
    return NULL;
}
static CettaMutStore *rc_heaps_closed[RC_HEAPS_MAX];
static __attribute__((unused)) void rc_heaps_reset(void) {
    for (int i = 0; i < RC_HEAPS_MAX; i++) {
        if (rc_heaps[i] && rc_heap_owned[i]) mutstore_free(rc_heaps[i]);
        rc_heaps[i] = NULL;
        rc_heap_owned[i] = false;
        if (rc_heaps_closed[i]) mutstore_free(rc_heaps_closed[i]);
        rc_heaps_closed[i] = NULL;
    }
}

static inline bool rc_heap_id(T *x, uint64_t *id) {
    int64_t v;
    if (!rc_atoms_int_of(x, (uint16_t)rc_bridge_c_int, &v) || v < 0) return false;
    *id = (uint64_t)v;
    return true;
}
static inline T *rc_heap_true(void) { return rc_metta_true(); }
static inline T *rc_heap_false(void) { return rc_metta_false(); }
/* (Error (OPERATION ID) BadId) */
static T *rc_heap_bad_id(const char *op, T *id) {
    T *call[2] = {rc_bridge_mk_sym(op), id};
    T *parts[3] = {rc_bridge_mk_sym("Error"), rc_metta_expression(NULL, call, 2u), rc_bridge_mk_sym("BadId")};
    return rc_metta_expression(NULL, parts, 3u);
}
/* a value kept by the heap, as an atom of its arena */
static inline Atom *rc_heap_keep(CettaMutStore *st, T *v) { return rc_metta_lower(mutstore_arena(st), v); }
static inline T *rc_heap_read(Atom *a) { return rc_metta_lift(a); }

static T *rc_heap_list(Atom *const *items, size_t n) {
    T *stack_buf[16];
    T **buf = n <= 16u ? stack_buf : (T **)malloc(n * sizeof(T *));
    if (!buf) abort();
    for (size_t i = 0; i < n; i++) buf[i] = rc_heap_read(items[i]);
    T *r = rc_metta_expression(NULL, buf, (uint32_t)n);
    if (buf != stack_buf) free(buf);
    return r;
}
/* the elements of a sequence value, kept by the heap: the sequence read once, from its first
 * element on (a cons cell's or a text's element I is reached past the I before it) */
static Atom **rc_heap_keep_items(CettaMutStore *st, T *items, size_t *n) {
    int64_t len = rc_metta_len(items);
    if (len < 0) return NULL;
    Atom **out = (Atom **)malloc((size_t)(len ? len : 1) * sizeof *out);
    T **elems = (T **)malloc((size_t)(len ? len : 1) * sizeof *elems);
    if (!out || !elems) abort();
    if (len) rc_metta_items(items, elems);
    for (int64_t i = 0; i < len; i++) out[i] = rc_heap_keep(st, elems[i]);
    free(elems);
    *n = (size_t)len;
    return out;
}

/* ---- heaps ---- */

RC_HEAP_OP T *rc_host_heap_new_0(void) {
    CettaMutStore *st = mutstore_new();
    return st ? rc_heap_number(st, true) : NULL;
}
RC_HEAP_OP T *rc_host_heap_load_1(T *path) {
    const char *s; size_t n;
    if (!rc_bridge_str_of(path, &s, &n)) return NULL;
    char *p = (char *)malloc(n + 1u);
    if (!p) abort();
    memcpy(p, s, n);
    p[n] = '\0';
    char err[256] = {0};
    CettaMutStore *st = mutstore_load_file(p, err, sizeof err);
    free(p);
    if (st) return rc_heap_number(st, true);
    T *call[2] = {rc_bridge_mk_sym("heap:load"), path};
    T *parts[3] = {rc_bridge_mk_sym("Error"), rc_metta_expression(NULL, call, 2u), rc_bridge_mk_cstr(err)};
    return rc_metta_expression(NULL, parts, 3u);
}
/* the heap H written to the file PATH as a snapshot (mutstore_save_file), True; an (Error ...) when
 * it cannot be (standard output flushed first: PATH may be it) */
RC_HEAP_OP T *rc_host_heap_save_2(T *h, T *path) {
    CettaMutStore *st = rc_heap_of(h);
    const char *s; size_t n;
    if (!st || !rc_bridge_str_of(path, &s, &n)) return NULL;
    char *p = (char *)malloc(n + 1u);
    if (!p) abort();
    memcpy(p, s, n);
    p[n] = '\0';
    fflush(stdout);
    char err[256] = {0};
    bool ok = mutstore_save_file(st, p, err, sizeof err);
    free(p);
    if (ok) return rc_heap_true();
    T *call[2] = {rc_bridge_mk_sym("heap:save"), path};
    T *parts[3] = {rc_bridge_mk_sym("Error"), rc_metta_expression(NULL, call, 2u), rc_bridge_mk_cstr(err[0] ? err : "cannot write")};
    return rc_metta_expression(NULL, parts, 3u);
}
/* a closed heap answers no more operations; its atoms stay until the run's heaps are freed (a value
 * read from it, kept by another heap, is that atom: rc_metta_lower) */
RC_HEAP_OP T *rc_host_heap_close_1(T *h) {
    int64_t i;
    if (rc_atoms_int_of(h, (uint16_t)rc_bridge_c_int, &i) && i >= 0 && i < RC_HEAPS_MAX && rc_heaps[i]) {
        if (rc_heap_owned[i]) {
            for (int c = 0; c < RC_HEAPS_MAX; c++)
                if (!rc_heaps_closed[c]) { rc_heaps_closed[c] = rc_heaps[i]; break; }
        }
        rc_heaps[i] = NULL;
        rc_heap_owned[i] = false;
    }
    return rc_bridge_empty_expr();
}
RC_HEAP_OP T *rc_host_heap_next_id_1(T *h) {
    CettaMutStore *st = rc_heap_of(h);
    return st ? rc_bridge_mk_int((int64_t)mutstore_next_id(st)) : NULL;
}

/* ---- roots ---- */

RC_HEAP_OP T *rc_host_heap_root_get_3(T *h, T *name, T *dflt) {
    CettaMutStore *st = rc_heap_of(h);
    SymbolId sym;
    if (!st || !rc_bridge_sym_of(name, &sym)) return NULL;
    Atom *v = mutstore_root_get_sym(st, sym);
    return v ? rc_heap_read(v) : dflt;
}
RC_HEAP_OP T *rc_host_heap_root_set_3(T *h, T *name, T *v) {
    CettaMutStore *st = rc_heap_of(h);
    SymbolId sym;
    if (!st || !rc_bridge_sym_of(name, &sym)) return NULL;
    mutstore_root_set_sym(st, sym, rc_heap_keep(st, v));
    return rc_heap_true();
}

/* ---- vectors ---- */

RC_HEAP_OP T *rc_host_heap_vec_filled_3(T *h, T *n, T *v) {
    CettaMutStore *st = rc_heap_of(h);
    int64_t len;
    uint64_t id;
    if (!st || !rc_atoms_int_of(n, (uint16_t)rc_bridge_c_int, &len) || len < 0) return NULL;
    if (!mutstore_vec_filled(st, (size_t)len, rc_heap_keep(st, v), &id)) return NULL;
    return rc_bridge_mk_int((int64_t)id);
}
RC_HEAP_OP T *rc_host_heap_vec_from_list_2(T *h, T *items) {
    CettaMutStore *st = rc_heap_of(h);
    size_t n = 0;
    uint64_t id;
    if (!st) return NULL;
    Atom **xs = rc_heap_keep_items(st, items, &n);
    if (!xs) return NULL;
    bool ok = mutstore_vec_from_items(st, xs, n, &id);
    free(xs);
    return ok ? rc_bridge_mk_int((int64_t)id) : NULL;
}
RC_HEAP_OP T *rc_host_heap_vec_len_2(T *h, T *idv) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    size_t n;
    if (!st || !rc_heap_id(idv, &id) || !mutstore_vec_len(st, id, &n)) return st ? rc_heap_bad_id("heap:vec-len", idv) : NULL;
    return rc_bridge_mk_int((int64_t)n);
}
RC_HEAP_OP T *rc_host_heap_vec_get_4(T *h, T *idv, T *iv, T *dflt) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    int64_t i;
    Atom *v;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !rc_atoms_int_of(iv, (uint16_t)rc_bridge_c_int, &i) || i < 0 ||
        !mutstore_vec_get(st, id, (size_t)i, &v))
        return dflt;
    return rc_heap_read(v);
}
RC_HEAP_OP T *rc_host_heap_vec_set_4(T *h, T *idv, T *iv, T *v) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    int64_t i;
    size_t n;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !rc_atoms_int_of(iv, (uint16_t)rc_bridge_c_int, &i) || i < 0 ||
        !mutstore_vec_len(st, id, &n) || (size_t)i >= n)
        return rc_heap_false();
    return mutstore_vec_set(st, id, (size_t)i, rc_heap_keep(st, v)) ? rc_heap_true() : rc_heap_false();
}
RC_HEAP_OP T *rc_host_heap_vec_push_3(T *h, T *idv, T *v) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    size_t n;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !mutstore_vec_push(st, id, rc_heap_keep(st, v), &n)) return rc_heap_bad_id("heap:vec-push", idv);
    return rc_bridge_mk_int((int64_t)n);
}
RC_HEAP_OP T *rc_host_heap_vec_pop_3(T *h, T *idv, T *dflt) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    Atom *v;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !mutstore_vec_pop(st, id, &v)) return dflt;
    return rc_heap_read(v);
}
RC_HEAP_OP T *rc_host_heap_vec_reset_3(T *h, T *idv, T *items) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    size_t n = 0, len;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !mutstore_vec_len(st, id, &len)) return rc_heap_bad_id("heap:vec-reset", idv);
    Atom **xs = rc_heap_keep_items(st, items, &n);
    if (!xs) return NULL;
    bool ok = mutstore_vec_reset(st, id, xs, n);
    free(xs);
    return ok ? rc_bridge_mk_int((int64_t)n) : rc_heap_bad_id("heap:vec-reset", idv);
}
RC_HEAP_OP T *rc_host_heap_vec_to_list_2(T *h, T *idv) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    Atom *const *items;
    size_t n;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !mutstore_vec_raw(st, id, &items, &n)) return rc_heap_bad_id("heap:vec-to-list", idv);
    return rc_heap_list(items, n);
}

/* ---- keyed containers ---- */

RC_HEAP_OP T *rc_host_heap_omap_new_1(T *h) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    return st && mutstore_omap_new(st, &id) ? rc_bridge_mk_int((int64_t)id) : NULL;
}
RC_HEAP_OP T *rc_host_heap_omap_len_2(T *h, T *idv) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    size_t n;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !mutstore_omap_len(st, id, &n)) return rc_heap_bad_id("heap:omap-len", idv);
    return rc_bridge_mk_int((int64_t)n);
}
/* a key only looked up: an atom of the scratch arena (a container loaded from an image reads its atoms
 * at its first lookup by key, which an integer's lookup without an atom would not do) */
static bool rc_heap_lookup(CettaMutStore *st, uint64_t id, T *key, bool orig, Atom **out) {
    ArenaMark mark;
    Arena *a = rc_metta_scratch(&mark);
    Atom *ka = rc_metta_lower(a, key);
    bool found = orig ? mutstore_omap_get_orig(st, id, ka, out) : mutstore_omap_get(st, id, ka, out);
    arena_reset(a, mark);
    return found;
}
RC_HEAP_OP T *rc_host_heap_omap_get_4(T *h, T *idv, T *key, T *dflt) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    Atom *v;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !rc_heap_lookup(st, id, key, false, &v)) return dflt;
    return rc_heap_read(v);
}
RC_HEAP_OP T *rc_host_heap_omap_get_orig_4(T *h, T *idv, T *key, T *dflt) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    Atom *v;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !rc_heap_lookup(st, id, key, true, &v)) return dflt;
    return rc_heap_read(v);
}
RC_HEAP_OP T *rc_host_heap_omap_put_5(T *h, T *idv, T *key, T *orig, T *v) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    if (!st || !rc_heap_id(idv, &id)) return NULL;
    Atom *ka = rc_heap_keep(st, key);
    (void)mutstore_omap_put(st, id, ka, orig == key ? ka : rc_heap_keep(st, orig), rc_heap_keep(st, v));
    return rc_heap_true();
}
RC_HEAP_OP T *rc_host_heap_omap_set_4(T *h, T *idv, T *key, T *v) { return rc_host_heap_omap_put_5(h, idv, key, key, v); }
RC_HEAP_OP T *rc_host_heap_omap_del_3(T *h, T *idv, T *key) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    size_t n;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !mutstore_omap_len(st, id, &n)) return rc_heap_bad_id("heap:omap-del", idv);
    ArenaMark mark;
    Arena *a = rc_metta_scratch(&mark);
    bool removed = false;
    bool ok = mutstore_omap_del(st, id, rc_metta_lower(a, key), &removed);
    arena_reset(a, mark);
    return ok && removed ? rc_heap_true() : rc_heap_false();
}
RC_HEAP_OP T *rc_host_heap_omap_clear_2(T *h, T *idv) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    if (!st) return NULL;
    return rc_heap_id(idv, &id) && mutstore_omap_clear(st, id) ? rc_heap_true() : rc_heap_false();
}
/* the entries in order: WHICH 0 (HEAD ORIGINAL VALUE), 1 ORIGINAL, 2 VALUE */
static T *rc_heap_entries(CettaMutStore *st, T *idv, int which, T *head, const char *op) {
    uint64_t id;
    size_t n, live;
    /* the positions in order, a removed entry's a hole */
    if (!rc_heap_id(idv, &id) || !mutstore_omap_raw(st, id, &n, &live)) return rc_heap_bad_id(op, idv);
    T **buf = (T **)malloc((n ? n : 1u) * sizeof(T *));
    if (!buf) abort();
    size_t m = 0;
    for (size_t i = 0; i < n; i++) {
        Atom *k, *o, *v;
        if (!mutstore_omap_entry_at(st, id, i, &k, &o, &v)) continue;
        if (which == 1) buf[m++] = rc_heap_read(o);
        else if (which == 2) buf[m++] = rc_heap_read(v);
        else { T *elems[3] = {head, rc_heap_read(o), rc_heap_read(v)}; buf[m++] = rc_metta_expression(NULL, elems, 3u); }
    }
    T *r = rc_metta_expression(NULL, buf, (uint32_t)m);
    free(buf);
    return r;
}
RC_HEAP_OP T *rc_host_heap_omap_entries_3(T *h, T *idv, T *head) {
    CettaMutStore *st = rc_heap_of(h);
    return st ? rc_heap_entries(st, idv, 0, head, "heap:omap-entries") : NULL;
}
RC_HEAP_OP T *rc_host_heap_omap_keys_2(T *h, T *idv) {
    CettaMutStore *st = rc_heap_of(h);
    return st ? rc_heap_entries(st, idv, 1, NULL, "heap:omap-keys") : NULL;
}
RC_HEAP_OP T *rc_host_heap_omap_values_2(T *h, T *idv) {
    CettaMutStore *st = rc_heap_of(h);
    return st ? rc_heap_entries(st, idv, 2, NULL, "heap:omap-values") : NULL;
}
RC_HEAP_OP T *rc_host_heap_omap_pop_last_4(T *h, T *idv, T *dflt, T *head) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    Atom *o, *v;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !mutstore_omap_pop_last(st, id, &o, &v)) return dflt;
    T *elems[3] = {head, rc_heap_read(o), rc_heap_read(v)};
    return rc_metta_expression(NULL, elems, 3u);
}
/* the keys (HEAD ARG1 X), in order */
RC_HEAP_OP T *rc_host_heap_omap_bucket_4(T *h, T *idv, T *head, T *arg1) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    SymbolId hs;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !rc_bridge_sym_of(head, &hs)) return rc_heap_bad_id("heap:omap-bucket", idv);
    ArenaMark mark;
    Arena *a = rc_metta_scratch(&mark);
    const int32_t *ix = NULL;
    size_t n = 0;
    bool ok = mutstore_omap_bucket_raw(st, id, hs, rc_metta_lower(a, arg1), &ix, &n);
    arena_reset(a, mark);
    if (!ok) return rc_heap_bad_id("heap:omap-bucket", idv);
    T **buf = (T **)malloc((n ? n : 1u) * sizeof(T *));
    if (!buf) abort();
    size_t m = 0;
    for (size_t i = 0; i < n; i++) {
        Atom *k, *o, *v;
        if (mutstore_omap_entry_at(st, id, (size_t)ix[i], &k, &o, &v)) buf[m++] = rc_heap_read(k);
    }
    T *r = rc_metta_expression(NULL, buf, (uint32_t)m);
    free(buf);
    return r;
}

/* ---- records ---- */

RC_HEAP_OP T *rc_host_heap_rec_new_1(T *h) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    return st && mutstore_rec_new(st, &id) ? rc_bridge_mk_int((int64_t)id) : NULL;
}
RC_HEAP_OP T *rc_host_heap_rec_get_4(T *h, T *idv, T *field, T *dflt) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    SymbolId fs;
    Atom *v;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !rc_bridge_sym_of(field, &fs) || !mutstore_rec_get_sym(st, id, fs, &v)) return dflt;
    return rc_heap_read(v);
}
RC_HEAP_OP T *rc_host_heap_rec_set_4(T *h, T *idv, T *field, T *v) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    SymbolId fs;
    if (!st || !rc_heap_id(idv, &id) || !rc_bridge_sym_of(field, &fs)) return NULL;
    (void)mutstore_rec_set_sym(st, id, fs, rc_heap_keep(st, v));
    return rc_heap_true();
}
RC_HEAP_OP T *rc_host_heap_rec_del_3(T *h, T *idv, T *field) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    SymbolId fs;
    bool removed = false;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !rc_bridge_sym_of(field, &fs) || !mutstore_rec_del_sym(st, id, fs, &removed)) return rc_heap_false();
    return removed ? rc_heap_true() : rc_heap_false();
}

/* ---- cells ---- */

RC_HEAP_OP T *rc_host_heap_cell_new_2(T *h, T *v) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    return st && mutstore_cell_new(st, rc_heap_keep(st, v), &id) ? rc_bridge_mk_int((int64_t)id) : NULL;
}
RC_HEAP_OP T *rc_host_heap_cell_get_3(T *h, T *idv, T *dflt) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    Atom *v;
    if (!st) return NULL;
    if (!rc_heap_id(idv, &id) || !mutstore_cell_get(st, id, &v)) return dflt;
    return rc_heap_read(v);
}
RC_HEAP_OP T *rc_host_heap_cell_set_3(T *h, T *idv, T *v) {
    CettaMutStore *st = rc_heap_of(h);
    uint64_t id;
    if (!st || !rc_heap_id(idv, &id)) return NULL;
    (void)mutstore_cell_set(st, id, rc_heap_keep(st, v));
    return rc_heap_true();
}

#endif /* MUTSTORE_METTA_OPS_H */
