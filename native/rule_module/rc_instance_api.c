/* rc_instance_api.c - the table of entry points of one compiled module's instance (rc_instance_api.h).
 * Included last in the instance's translation unit, after the runtime, the components and the
 * generated code, with RC_INSTANCE_API defined as the table's (unprefixed) name. */
#include "rc_instance_api.h"

#ifndef RC_INSTANCE_API
#error "define RC_INSTANCE_API, the name of the instance's table"
#endif

_Static_assert(RC_STOPPED_VALUE_BITS == RC_STOPPED_BITS, "the instance table's stopped value is the runtime's");

#ifndef RC_INSTANCE_YOUNG_CHUNK
#define RC_INSTANCE_YOUNG_CHUNK 0
#endif

static bool rci_ready;
static void rci_init(void) {
    if (rci_ready) return;
    rc_runtime_init(RC_INSTANCE_YOUNG_CHUNK);
    rc_components_init();
    rci_ready = true;
}
static int rci_ctor_named(const char *name) {
    for (int c = 0; c < rc_nctors; c++) if (!strcmp(rc_ctor_name(c), name)) return c;
    return -1;
}
static int rci_sort_named(const char *name) {
    for (int s = 0; s < rc_nsorts; s++) if (!strcmp(rc_sort_name(s), name)) return s;
    return -1;
}
static int rci_ctor_arity(int c) { return c >= 0 && c < rc_nctors ? rc_ctor_arity[c] : -1; }
static int rci_ctor_sort(int c) { return c >= 0 && c < rc_nctors ? rc_ctor_sort[c] : -1; }
static int rci_ctor_arg_sort(int c, int i) {
    return c >= 0 && c < rc_nctors && i >= 0 && i < rc_ctor_arity[c] ? rc_ctor_asort[rc_ctor_asort_off[c] + i] : -1;
}
static void rci_run_begin(void) {
    rci_init();
    rc_runtime_reset();
    rc_intern_begin();
}
static void rci_run_end(void) {
    rc_runtime_reset();
    rc_intern_end();
}
static void rci_free_store(void) { rc_intern_free(); }
static void rci_set_fail_hook(void (*hook)(const char *what)) { rc_fail_hook = hook; }
static void rci_set_stop_hook(bool (*hook)(void)) { rc_stop_hook = hook; }
static T *rci_root(int i) { return i >= 0 && i < 8 ? rc_roots[i] : NULL; }
static size_t rci_stop_mark(void) { return rc_stop_mark; }
static void rci_pend_drop(size_t depth) { if (depth < rc_pend_depth) rc_pend_depth = depth; }
static size_t rci_pend_u64_2(size_t from, int w, int s0, int s1, uint64_t *out0, uint64_t *out1, size_t cap) {
    size_t n = 0;
    uint8_t r0 = (s0 >= 0 && s0 < rc_nsorts) ? rc_sort_rep[s0] : 0;
    uint8_t r1 = (s1 >= 0 && s1 < rc_nsorts) ? rc_sort_rep[s1] : 0;
    bool imm0 = (r0 == RC_REP_BINARY || r0 == RC_REP_NAT || r0 == RC_REP_UNARY || r0 == RC_REP_WORD);
    bool imm1 = (r1 == RC_REP_BINARY || r1 == RC_REP_NAT || r1 == RC_REP_UNARY || r1 == RC_REP_WORD);
    for (size_t fr = from; fr < rc_pend_depth && n < cap; fr++) {
        const RcPend *pf = &rc_pend[fr];
        if (__builtin_expect(pf->w != (uint16_t)w || pf->n < 2, 0)) break;
        uint64_t v0 = 0, v1 = 0;
        if (__builtin_expect(imm0 && RC_IS_IMM(pf->a[0]), 1)) v0 = RC_IMM_VAL(pf->a[0]);
        else if (!rc_value_u64(s0, pf->a[0], &v0)) break;
        if (__builtin_expect(imm1 && RC_IS_IMM(pf->a[1]), 1)) v1 = RC_IMM_VAL(pf->a[1]);
        else if (!rc_value_u64(s1, pf->a[1], &v1)) break;
        out0[n] = v0;
        out1[n] = v1;
        n++;
    }
    return n;
}

static RC_COLD __attribute__((noinline)) size_t rci_list_u64_2_slow(
    int list_sort, T **cur, int cons_ctor, int s0, int s1,
    uint64_t *out0, uint64_t *out1, size_t n, size_t cap) {
    if (list_sort < 0 || list_sort >= rc_nsorts || rc_sort_rep[list_sort] != RC_REP_SYMBOLIC) {
        T *k[3];
        while (n < cap && rc_view(list_sort, *cur, k) == cons_ctor) {
            uint64_t v0 = 0, v1 = 0;
            if (!rc_value_u64(s0, k[0], &v0) || !rc_value_u64(s1, k[1], &v1)) break;
            out0[n] = v0; out1[n] = v1; n++;
            *cur = k[2];
        }
        return n;
    }
    T *p = *cur;
    while (n < cap && RC_IS_HEAP(p) && !(p->flags & RC_FLAG_BYTES) && p->tag == (uint16_t)cons_ctor && p->n == 3) {
        uint64_t v0 = 0, v1 = 0;
        if (!rc_value_u64(s0, p->k[0], &v0) || !rc_value_u64(s1, p->k[1], &v1)) break;
        out0[n] = v0; out1[n] = v1; n++;
        p = p->k[2];
    }
    *cur = p;
    return n;
}

static size_t rci_list_u64_2(int list_sort, T **cur, int cons_ctor, int s0, int s1,
                             uint64_t *out0, uint64_t *out1, size_t cap) {
    if (__builtin_expect(!cur || !*cur, 0)) return 0;
    if (__builtin_expect(list_sort < 0 || list_sort >= rc_nsorts || rc_sort_rep[list_sort] != RC_REP_SYMBOLIC, 0))
        return rci_list_u64_2_slow(list_sort, cur, cons_ctor, s0, s1, out0, out1, 0, cap);
    uint8_t r0 = (s0 >= 0 && s0 < rc_nsorts) ? rc_sort_rep[s0] : 0;
    uint8_t r1 = (s1 >= 0 && s1 < rc_nsorts) ? rc_sort_rep[s1] : 0;
    bool imm0 = (r0 == RC_REP_BINARY || r0 == RC_REP_NAT || r0 == RC_REP_UNARY || r0 == RC_REP_WORD);
    bool imm1 = (r1 == RC_REP_BINARY || r1 == RC_REP_NAT || r1 == RC_REP_UNARY || r1 == RC_REP_WORD);
    if (__builtin_expect(!(imm0 && imm1), 0))
        return rci_list_u64_2_slow(list_sort, cur, cons_ctor, s0, s1, out0, out1, 0, cap);
    size_t n = 0;
    T *p = *cur;
    uint16_t want = (uint16_t)cons_ctor;
    while (n < cap && p && (((uintptr_t)p & 7u) == 0u) && p->tag == want && p->n == 3u && !(p->flags & RC_FLAG_BYTES)) {
        uintptr_t k0 = (uintptr_t)p->k[0], k1 = (uintptr_t)p->k[1];
        if (__builtin_expect(((k0 & k1) & 1u) != 0u, 1)) {
            out0[n] = (uint64_t)(k0 >> 1);
            out1[n] = (uint64_t)(k1 >> 1);
            n++;
            p = p->k[2];
        } else {
            *cur = p;
            return rci_list_u64_2_slow(list_sort, cur, cons_ctor, s0, s1, out0, out1, n, cap);
        }
    }
    *cur = p;
    return n;
}

static size_t rci_list_u64_1(int list_sort, T **cur, int cons_ctor, int s0,
                             uint64_t *out0, size_t cap) {
    size_t n = 0;
    if (!cur || !*cur) return 0;
    if (list_sort < 0 || list_sort >= rc_nsorts || rc_sort_rep[list_sort] != RC_REP_SYMBOLIC) {
        T *k[2];
        while (n < cap && rc_view(list_sort, *cur, k) == cons_ctor) {
            uint64_t v0 = 0;
            if (!rc_value_u64(s0, k[0], &v0)) break;
            out0[n++] = v0;
            *cur = k[1];
        }
        return n;
    }
    uint8_t r0 = (s0 >= 0 && s0 < rc_nsorts) ? rc_sort_rep[s0] : 0;
    bool imm0 = (r0 == RC_REP_BINARY || r0 == RC_REP_NAT || r0 == RC_REP_UNARY || r0 == RC_REP_WORD);
    T *p = *cur;
    while (n < cap && RC_IS_HEAP(p) && !(p->flags & RC_FLAG_BYTES) && p->tag == (uint16_t)cons_ctor && p->n == 2) {
        uint64_t v0 = 0;
        if (__builtin_expect(imm0 && RC_IS_IMM(p->k[0]), 1)) v0 = RC_IMM_VAL(p->k[0]);
        else if (!rc_value_u64(s0, p->k[0], &v0)) break;
        out0[n++] = v0;
        p = p->k[1];
    }
    *cur = p;
    return n;
}

const RcInstanceApi RC_INSTANCE_API = {
    .module = RC_INSTANCE_MODULE, .theory = RC_INSTANCE_THEORY,
    .init = rci_init, .ctor_named = rci_ctor_named, .sort_named = rci_sort_named, .ctor_arity = rci_ctor_arity,
    .ctor_sort = rci_ctor_sort, .ctor_arg_sort = rci_ctor_arg_sort,
    .run_begin = rci_run_begin, .run_end = rci_run_end, .reset = rc_runtime_reset, .free_store = rci_free_store, .retain = rc_runtime_retain,
    .call = rc_call, .start = rc_start, .view = rc_view, .value_u64 = rc_value_u64, .value_of_u64 = rc_value_of_u64, .value_bytes = rc_value_bytes, .bytes_input = rc_bytes_input,
    .value_items = rc_value_items, .list_items = rc_list_items,
    .set_fail_hook = rci_set_fail_hook, .set_stop_hook = rci_set_stop_hook, .resume = rc_resume, .root = rci_root,
    .stop_mark = rci_stop_mark, .frames = &rc_pend, .depth = &rc_pend_depth,
    .pend_drop = rci_pend_drop, .pend_apply = rc_pend_apply, .pend_u64_2 = rci_pend_u64_2, .list_u64_2 = rci_list_u64_2, .list_u64_1 = rci_list_u64_1,
};
