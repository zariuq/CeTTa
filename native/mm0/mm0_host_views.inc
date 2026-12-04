/* mm0_host_views.inc - zero-copy host views binding MM0Kernel.module's
 * read-only declaration streams (MbTy/MbTyList, UCmd/UCmdList, PCmd/PCmdList),
 * declaration entries (TermEntry, ThmEntry), sort modifiers (SortMods),
 * compact axiom/hole deps (IdSet, Deps, HoleTrie), allocation-sensitive
 * expressions (MbExpr/MbExprList), and zero-alloc tagged cells (MbSlot,
 * UHeapEntry, Cell) directly onto native/mm0's arenas and immediates.
 *
 * Included by native/rule_module/rc_kernel_instance.inc right before mm0k_module.c.
 * Zero native MM0 verification rules are called here: only arena allocation,
 * immediate bit packing, and structural field reads.
 */
#ifndef MM0_HOST_VIEWS_INC
#define MM0_HOST_VIEWS_INC

#include "mm0_internal.h"

#include <stdlib.h>

_Static_assert(sizeof(uintptr_t) == 8u, "MM0 host views require 64-bit pointers");

typedef struct Mm0MbExpr Mm0MbExpr;
struct Mm0MbExpr {
    uint64_t type;       /* deps (0..54) | sort (56..62) | bound (63) */
    uint32_t alloc_id;   /* monotonic allocation id (1-to-1 with pointer identity) */
    uint32_t id;         /* term index (app=1) or binder/heap index (app=0) */
    uint16_t nargs;
    uint8_t app;
    Mm0MbExpr *args[];   /* nargs + 1 entries; args[nargs] == NULL sentinel */
};

_Static_assert(sizeof(Mm0MbExpr) % 8u == 0u, "Mm0MbExpr args[] must be 8-byte aligned");

typedef struct {
    uint32_t nargs;
    uint8_t is_def;
    uint8_t is_local;
    T *ret_ty;
    T *arg_tys;
    T *ucmds;
} Mm0TermEntryView;

typedef struct Mm0ThmEntryView Mm0ThmEntryView;
struct Mm0ThmEntryView {
    uint32_t nargs;
    uint8_t auth_tag;    /* 0=axiom, 1=hole, 2=thm */
    uint8_t is_local;
    T *arg_tys;
    T *ucmds;
    T *deps;
};

typedef struct Mm0ThmInodeNode Mm0ThmInodeNode;
struct Mm0ThmInodeNode {
    T *deps;
    Mm0ThmInodeNode *next;
};

/* Compact stream sentinels:
 *   MbTyList (uint32_t stream): bit 0 = 0 => compact 1-word (bound<<31 | sort<<24 | deps<<1, deps < 2^23);
 *     1u = end-of-list sentinel (mts.nil); 3u followed by 2 uint32_t words = full 64-bit MMB type word.
 *   UCmdList (uint16_t stream): 0u = end-of-list sentinel (ucs.nil);
 *     (w & 7u) != 0 => compact 1-word ((data<<3) | tag3, data < 8192);
 *     0x8000u followed by 2 uint16_t words = full 32-bit ((data<<3) | tag3). */
#define MMK_TY_SENTINEL32  1u
#define MMK_TY_ESCAPE32    3u
#define MMK_UCMD_ESCAPE16  0x8000u

static const uint32_t g_mmk_empty_tys[1] = { MMK_TY_SENTINEL32 };
static const uint16_t g_mmk_empty_ucmds[1] = { 0u };
static const uint64_t g_mmk_empty_pcmds[1] = { 0u };

typedef struct Mm0DeclChunk Mm0DeclChunk;
struct Mm0DeclChunk {
    Mm0DeclChunk *prev;
    size_t size;
    max_align_t data[];
};

typedef struct {
    Mm0DeclChunk *chunk;
    char *cur;
    char *end;
    size_t held;
} Mm0DeclStore;

typedef struct {
    Mm0DeclChunk *chunk;
    char *cur;
} Mm0DeclMark;

#define MMK_DECL_CHUNK_FIRST ((size_t)16 << 10)
#define MMK_DECL_CHUNK_NEXT  ((size_t)32 << 10)

static inline void mmk_decl_store_init(Mm0DeclStore *s) {
    *s = (Mm0DeclStore){0};
}

static inline void mmk_decl_store_free(Mm0DeclStore *s) {
    for (Mm0DeclChunk *c = s->chunk; c;) {
        Mm0DeclChunk *prev = c->prev;
        free(c);
        c = prev;
    }
    *s = (Mm0DeclStore){0};
}

static inline Mm0DeclMark mmk_decl_store_mark(const Mm0DeclStore *s) {
    return (Mm0DeclMark){s->chunk, s->cur};
}

static inline void mmk_decl_store_reset(Mm0DeclStore *s, Mm0DeclMark m) {
    while (s->chunk != m.chunk) {
        Mm0DeclChunk *c = s->chunk;
        s->chunk = c->prev;
        s->held -= c->size;
        free(c);
    }
    s->cur = m.cur;
    s->end = s->chunk ? (char *)s->chunk->data + s->chunk->size : NULL;
}

static void *mmk_decl_store_alloc_slow(Mm0DeclStore *s, size_t bytes) {
    size_t want = s->chunk ? MMK_DECL_CHUNK_NEXT : MMK_DECL_CHUNK_FIRST;
    if (want < bytes) want = bytes;
    if (want > SIZE_MAX - sizeof(Mm0DeclChunk)) return NULL;
    Mm0DeclChunk *c = (Mm0DeclChunk *)malloc(sizeof(Mm0DeclChunk) + want);
    if (!c) return NULL;
    c->prev = s->chunk;
    c->size = want;
    s->chunk = c;
    s->held += want;
    s->cur = (char *)c->data + bytes;
    s->end = (char *)c->data + want;
    return c->data;
}

static inline void *mmk_decl_store_alloc(Mm0DeclStore *s, size_t bytes, size_t align) {
    uintptr_t mask = align - 1u;
    uintptr_t p = ((uintptr_t)s->cur + mask) & ~mask;
    if (__builtin_expect(s->cur != NULL && p <= (uintptr_t)s->end &&
                         (size_t)((uintptr_t)s->end - p) >= bytes, 1)) {
        s->cur = (char *)(p + bytes);
        return (void *)p;
    }
    return mmk_decl_store_alloc_slow(s, bytes);
}

static Mm0Arena *g_mmk_store = NULL;       /* per-statement MbExpr store */
static Mm0DeclStore *g_mmk_decl_store = NULL;  /* declaration-lifetime store (bounded chunks) */
static Mm0ThmInodeNode **g_mmk_thm_inode_head = NULL; /* GC root list for hole-mode Deps */

RC_HOT_INLINE Mm0Arena *mmk_store(void) {
    if (__builtin_expect(!g_mmk_store, 0))
        rc_refinement_fail("MM0 host view called without active expression store");
    return g_mmk_store;
}

static inline Mm0DeclStore *mmk_decl_store(void) {
    if (__builtin_expect(!g_mmk_decl_store, 0))
        rc_refinement_fail("MM0 host view called without active declaration store");
    return g_mmk_decl_store;
}

RC_HOT_INLINE uint64_t mmk_deps_to_u64(T *x) {
    if (__builtin_expect(RC_IS_IMM(x), 1)) {
        uint64_t v = RC_IMM_VAL(x);
        if (__builtin_expect((v & ~MMB_TYPE_DEPS_MASK) != 0u, 0))
            rc_refinement_fail("MMB dependency mask exceeds 55 bits");
        return v;
    }
    rc_refinement_fail("MMB dependency mask exceeds 55 bits");
}

RC_HOT_INLINE uint64_t mmk_ptr_tag(const void *p, uint64_t tag3) {
    uintptr_t u = (uintptr_t)p;
    if (__builtin_expect((u & 7u) != 0u || (u >> 60) != 0u, 0))
        rc_refinement_fail("unaligned or out-of-range host pointer");
    return (uint64_t)u | tag3;
}

RC_HOT_INLINE void *mmk_ptr_untag(uint64_t v) {
    return (void *)(uintptr_t)(v & ~UINT64_C(7));
}

/* ── SortMods: 4-bit immediate (pure<<3 | strict<<2 | provable<<1 | free) ── */
static inline T *mmk_sortmods_mk4(uint16_t c, T *p, T *s, T *pr, T *fr) {
    (void)c;
    uint64_t v = ((RC_TAG_symbolic(p) == C_bool_t) ? 8u : 0u)
               | ((RC_TAG_symbolic(s) == C_bool_t) ? 4u : 0u)
               | ((RC_TAG_symbolic(pr) == C_bool_t) ? 2u : 0u)
               | ((RC_TAG_symbolic(fr) == C_bool_t) ? 1u : 0u);
    return RC_IMM(v);
}

static inline T *mmk_sortmods_kid(T *x, int i) {
    uint64_t bit = (RC_IMM_VAL(x) >> (3 - i)) & 1u;
    return RC_NUL_symbolic(bit ? C_bool_t : C_bool_f);
}

#define RC_HOST_VIEW_SortMods 1
#define RC_VIEW_ACCEPTS_SortMods(x)         RC_IS_IMM(x)
#define RC_TAG_s_SortMods(x)                ((void)(x), (uint16_t)C_sm)
#define RC_KID_s_SortMods(x, i)             mmk_sortmods_kid((x), (i))
#define RC_MK4_s_SortMods(c, p, s, pr, fr)  mmk_sortmods_mk4((uint16_t)(c), (p), (s), (pr), (fr))
#define RC_SLOT_s_SortMods(x, i)            rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_SortMods(x, b)         ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_SortMods(x, b)         ((void)(x), (void)(b))
#define RC_WORTHY_s_SortMods(x, h)          ((void)(x), (void)(h), false)
#define RC_DIAG_s_SortMods(x)               ((void)(x), false)
#define RC_EQ_s_SortMods(a, b)              ((a) == (b))

/* ── IdSet: static nullary ns.nil (zero interning in strict mode), interned ns.node */
#define RC_HOST_VIEW_IdSet 1
#define RC_VIEW_ACCEPTS_IdSet(x)            ((x) == RC_NUL_symbolic(C_ns_nil) || (RC_IS_INODE(x) && RC_INODE(x)->ctor == C_ns_node && RC_INODE(x)->n == 3u))
#define RC_TAG_s_IdSet(x)                   (RC_IS_INODE(x) ? (uint16_t)C_ns_node : (uint16_t)C_ns_nil)
#define RC_KID_s_IdSet(x, i)                RC_KID_intern((x), (i))
#define RC_NUL_s_IdSet(c)                   RC_NUL_symbolic(c)
#define RC_MK3_s_IdSet(c, a, b, d)          RC_MK3_intern((c), (a), (b), (d))
#define RC_SLOT_s_IdSet(x, i)               rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_IdSet(x, b)            ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_IdSet(x, b)            ((void)(x), (void)(b))
#define RC_WORTHY_s_IdSet(x, h)             ((void)(x), (void)(h), false)
#define RC_DIAG_s_IdSet(x)                  ((void)(x), false)
#define RC_EQ_s_IdSet(a, b)                 ((a) == (b))

/* ── Deps: zero-alloc IdSet directly when hs == ns.nil (C_ns_node != C_deps, ns.nil static),
 *    interned C_deps node only when hs is non-empty (hole mode). */
RC_HOT_INLINE T *mmk_deps_kid(T *x, int i) {
    if (__builtin_expect(RC_IS_INODE(x) && RC_TAG_intern(x) == C_deps, 0))
        return RC_KID_intern(x, i);
    return i == 0 ? x : RC_NUL_symbolic(C_ns_nil);
}

RC_HOT_INLINE T *mmk_deps_mk2(uint16_t c, T *axs, T *hs) {
    if (__builtin_expect(hs == RC_NUL_symbolic(C_ns_nil), 1))
        return axs;
    return RC_MK2_intern(c, axs, hs);
}

#define RC_HOST_VIEW_Deps 1
#define RC_VIEW_ACCEPTS_Deps(x)             ((x) == RC_NUL_symbolic(C_ns_nil) || (RC_IS_INODE(x) && ((RC_INODE(x)->ctor == C_ns_node && RC_INODE(x)->n == 3u) || (RC_INODE(x)->ctor == C_deps && RC_INODE(x)->n == 2u))))
#define RC_TAG_s_Deps(x)                    ((void)(x), (uint16_t)C_deps)
#define RC_KID_s_Deps(x, i)                 mmk_deps_kid((x), (i))
#define RC_MK2_s_Deps(c, a, b)              mmk_deps_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_Deps(x, i)                rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_Deps(x, b)             ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_Deps(x, b)             ((void)(x), (void)(b))
#define RC_WORTHY_s_Deps(x, h)              ((void)(x), (void)(h), false)
#define RC_DIAG_s_Deps(x)                   ((void)(x), false)
#define RC_EQ_s_Deps(a, b)                  ((a) == (b))

/* ── HoleTrie: static nullary ht.nil (zero interning in strict mode), interned ht.node */
#define RC_HOST_VIEW_HoleTrie 1
#define RC_VIEW_ACCEPTS_HoleTrie(x)         ((x) == RC_NUL_symbolic(C_ht_nil) || (RC_IS_INODE(x) && RC_INODE(x)->ctor == C_ht_node && RC_INODE(x)->n == 3u))
#define RC_TAG_s_HoleTrie(x)                (RC_IS_INODE(x) ? (uint16_t)C_ht_node : (uint16_t)C_ht_nil)
#define RC_KID_s_HoleTrie(x, i)             RC_KID_intern((x), (i))
#define RC_NUL_s_HoleTrie(c)                RC_NUL_symbolic(c)
#define RC_MK3_s_HoleTrie(c, a, b, d)       RC_MK3_intern((c), (a), (b), (d))
#define RC_SLOT_s_HoleTrie(x, i)            rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_HoleTrie(x, b)         ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_HoleTrie(x, b)         ((void)(x), (void)(b))
#define RC_WORTHY_s_HoleTrie(x, h)          ((void)(x), (void)(h), false)
#define RC_DIAG_s_HoleTrie(x)               ((void)(x), false)
#define RC_EQ_s_HoleTrie(a, b)              ((a) == (b))

/* ── MbTy & MbTyList: compact uint32_t stream (1 word when deps < 2^23, 3 words escape) */
RC_HOT_INLINE uint64_t mmk_mbty_decode(const uint32_t *p) {
    uint32_t w = *p;
    if (__builtin_expect((w & 1u) == 0u, 1)) {
        uint64_t bnd  = (uint64_t)(w >> 31) << 63;
        uint64_t sort = (uint64_t)((w >> 24) & 0x7Fu) << 56;
        uint64_t deps = (uint64_t)((w >> 1) & 0x7FFFFFu);
        return bnd | sort | deps;
    }
    return (uint64_t)p[1] | ((uint64_t)p[2] << 32);
}

static inline size_t mmk_mbty_write(uint32_t *dst, uint64_t raw) {
    uint64_t deps = raw & MMB_TYPE_DEPS_MASK;
    if (__builtin_expect(deps < (UINT64_C(1) << 23), 1)) {
        uint32_t bnd  = (raw & MMB_TYPE_BOUND_BIT) ? (UINT32_C(1) << 31) : 0u;
        uint32_t sort = (uint32_t)(MMB_TYPE_SORT(raw) & 0x7Fu) << 24;
        dst[0] = bnd | sort | ((uint32_t)deps << 1);
        return 1u;
    }
    dst[0] = MMK_TY_ESCAPE32;
    dst[1] = (uint32_t)raw;
    dst[2] = (uint32_t)(raw >> 32);
    return 3u;
}

RC_HOT_INLINE T *mmk_mbty_kid(T *x, int i) {
    const uint32_t *p = (const uint32_t *)(uintptr_t)RC_IMM_VAL(x);
    uint32_t w0 = *p;
    if (__builtin_expect((w0 & 1u) == 0u, 1)) {
        switch (i) {
        case 0: return (w0 & (UINT32_C(1) << 31)) ? RC_NUL_symbolic(C_bool_t) : RC_NUL_symbolic(C_bool_f);
        case 1: return RC_IMM((uint64_t)((w0 >> 24) & 0x7Fu));
        case 2: return RC_IMM((uint64_t)((w0 >> 1) & 0x7FFFFFu));
        default: rc_refinement_fail("bad MbTy kid");
        }
    }
    uint64_t w = (uint64_t)p[1] | ((uint64_t)p[2] << 32);
    switch (i) {
    case 0: return (w & MMB_TYPE_BOUND_BIT) ? RC_NUL_symbolic(C_bool_t) : RC_NUL_symbolic(C_bool_f);
    case 1: return RC_IMM(MMB_TYPE_SORT(w));
    case 2: return RC_IMM(w & MMB_TYPE_DEPS_MASK);
    default: rc_refinement_fail("bad MbTy kid");
    }
}

static inline T *mmk_mbty_mk3(uint16_t c, T *b, T *s, T *d) {
    (void)c;
    uint64_t bnd = (RC_TAG_symbolic(b) == C_bool_t) ? MMB_TYPE_BOUND_BIT : 0u;
    uint64_t sort = RC_IMM_VAL(s) & 0x7Fu;
    uint64_t deps = mmk_deps_to_u64(d);
    uint64_t raw = bnd | (sort << 56) | deps;
    size_t nw = deps < (UINT64_C(1) << 23) ? 1u : 3u;
    uint32_t *slot = (uint32_t *)mmk_decl_store_alloc(mmk_decl_store(), nw * sizeof(uint32_t), sizeof(uint32_t));
    if (__builtin_expect(!slot, 0))
        rc_refinement_fail("out of memory in MM0 declaration store");
    mmk_mbty_write(slot, raw);
    return RC_IMM((uintptr_t)slot);
}

#define RC_HOST_VIEW_MbTy 1
#define RC_VIEW_ACCEPTS_MbTy(x)             RC_IS_IMM(x)
#define RC_TAG_s_MbTy(x)                    ((void)(x), (uint16_t)C_mt)
#define RC_KID_s_MbTy(x, i)                 mmk_mbty_kid((x), (i))
#define RC_MK3_s_MbTy(c, b, s, d)           mmk_mbty_mk3((uint16_t)(c), (b), (s), (d))
#define RC_SLOT_s_MbTy(x, i)                rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_MbTy(x, b)             ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_MbTy(x, b)             ((void)(x), (void)(b))
#define RC_WORTHY_s_MbTy(x, h)              ((void)(x), (void)(h), false)
#define RC_DIAG_s_MbTy(x)                   ((void)(x), false)
#define RC_EQ_s_MbTy(a, b)                  ((a) == (b))

RC_HOT_INLINE uint16_t mmk_mbtylist_tag(T *x) {
    const uint32_t *p = (const uint32_t *)(uintptr_t)RC_IMM_VAL(x);
    return (*p == MMK_TY_SENTINEL32) ? (uint16_t)C_mts_nil : (uint16_t)C_mts_cons;
}

RC_HOT_INLINE T *mmk_mbtylist_kid(T *x, int i) {
    if (i == 0) return x;
    const uint32_t *p = (const uint32_t *)(uintptr_t)RC_IMM_VAL(x);
    return RC_IMM((uintptr_t)(p + ((*p & 1u) == 0u ? 1 : 3)));
}

static inline T *mmk_mbtylist_mk2(uint16_t c, T *h, T *rest) {
    (void)c; (void)h; (void)rest;
    rc_refinement_fail("MbTyList is a read-only host view");
}

#define RC_HOST_VIEW_MbTyList 1
#define RC_VIEW_ACCEPTS_MbTyList(x)         RC_IS_IMM(x)
#define RC_TAG_s_MbTyList(x)                mmk_mbtylist_tag(x)
#define RC_KID_s_MbTyList(x, i)             mmk_mbtylist_kid((x), (i))
#define RC_NUL_s_MbTyList(c)                ((void)(c), RC_IMM((uintptr_t)g_mmk_empty_tys))
#define RC_MK2_s_MbTyList(c, a, b)          mmk_mbtylist_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_MbTyList(x, i)            rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_MbTyList(x, b)         ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_MbTyList(x, b)         ((void)(x), (void)(b))
#define RC_WORTHY_s_MbTyList(x, h)          ((void)(x), (void)(h), false)
#define RC_DIAG_s_MbTyList(x)               ((void)(x), false)
#define RC_EQ_s_MbTyList(a, b)              ((a) == (b))

/* ── UCmd & UCmdList: compact 16-bit stream (1 word for data < 8192, 3 words escape, 0 = nil) */
static inline uint32_t mmk_pack_ucmd32(uint16_t ctor, uint64_t data) {
    uint32_t t;
    if (ctor == C_uc_term)           t = 1u;
    else if (ctor == C_uc_term_save) t = 2u;
    else if (ctor == C_uc_ref)       t = 3u;
    else if (ctor == C_uc_dummy)     t = 4u;
    else if (ctor == C_uc_hyp)       t = 5u;
    else if (ctor == C_uc_bad)       t = 6u;
    else                             t = 7u;
    if (__builtin_expect(data >= (UINT64_C(1) << 29), 0))
        data = (UINT64_C(1) << 29) - 1u;
    return ((uint32_t)data << 3) | t;
}

static inline size_t mmk_ucmd_write16(uint16_t *dst, uint32_t packed32) {
    if (__builtin_expect(packed32 <= 0xFFFFu && (packed32 & 7u) != 0u, 1)) {
        dst[0] = (uint16_t)packed32;
        return 1u;
    }
    dst[0] = MMK_UCMD_ESCAPE16;
    dst[1] = (uint16_t)(packed32 & 0xFFFFu);
    dst[2] = (uint16_t)(packed32 >> 16);
    return 3u;
}

RC_HOT_INLINE uint16_t mmk_ucmd_tag(T *x) {
    uint64_t t = RC_IMM_VAL(x) & 7u;
#if (C_uc_term_save == C_uc_term + 1) && (C_uc_ref == C_uc_term + 2) && \
    (C_uc_dummy == C_uc_term + 3) && (C_uc_hyp == C_uc_term + 4) && \
    (C_uc_bad == C_uc_term + 5) && (C_uc_err == C_uc_term + 6)
    return __builtin_expect(t != 0u, 1) ? (uint16_t)(C_uc_term - 1u + t) : (uint16_t)C_uc_err;
#else
    static const uint16_t map[8] = {
        C_uc_err, C_uc_term, C_uc_term_save, C_uc_ref,
        C_uc_dummy, C_uc_hyp, C_uc_bad, C_uc_err
    };
    return map[t];
#endif
}

#define RC_HOST_VIEW_UCmd 1
#define RC_VIEW_ACCEPTS_UCmd(x)             RC_IS_IMM(x)
#define RC_TAG_s_UCmd(x)                    mmk_ucmd_tag(x)
#define RC_KID_s_UCmd(x, i)                 ((void)(i), RC_IMM(RC_IMM_VAL(x) >> 3))
#define RC_NUL_s_UCmd(c)                    RC_IMM(mmk_pack_ucmd32((uint16_t)(c), 0u))
#define RC_MK1_s_UCmd(c, a)                 RC_IMM(mmk_pack_ucmd32((uint16_t)(c), RC_IMM_VAL(a)))
#define RC_SLOT_s_UCmd(x, i)                rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_UCmd(x, b)             ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_UCmd(x, b)             ((void)(x), (void)(b))
#define RC_WORTHY_s_UCmd(x, h)              ((void)(x), (void)(h), false)
#define RC_DIAG_s_UCmd(x)                   ((void)(x), false)
#define RC_EQ_s_UCmd(a, b)                  ((a) == (b))

RC_HOT_INLINE uint16_t mmk_ucmdlist_tag(T *x) {
    const uint16_t *p = (const uint16_t *)(uintptr_t)RC_IMM_VAL(x);
    return (*p == 0u) ? (uint16_t)C_ucs_nil : (uint16_t)C_ucs_cons;
}

RC_HOT_INLINE T *mmk_ucmdlist_kid(T *x, int i) {
    const uint16_t *p = (const uint16_t *)(uintptr_t)RC_IMM_VAL(x);
    uint16_t w = *p;
    if (__builtin_expect((w & 7u) != 0u, 1))
        return i == 0 ? RC_IMM((uint64_t)w) : RC_IMM((uintptr_t)(p + 1));
    if (i == 0)
        return RC_IMM((uint64_t)((uint32_t)p[1] | ((uint32_t)p[2] << 16)));
    return RC_IMM((uintptr_t)(p + 3));
}

static inline T *mmk_ucmdlist_mk2(uint16_t c, T *h, T *rest) {
    (void)c; (void)h; (void)rest;
    rc_refinement_fail("UCmdList is a read-only host view");
}

#define RC_HOST_VIEW_UCmdList 1
#define RC_VIEW_ACCEPTS_UCmdList(x)         RC_IS_IMM(x)
#define RC_TAG_s_UCmdList(x)                mmk_ucmdlist_tag(x)
#define RC_KID_s_UCmdList(x, i)             mmk_ucmdlist_kid((x), (i))
#define RC_NUL_s_UCmdList(c)                ((void)(c), RC_IMM((uintptr_t)g_mmk_empty_ucmds))
#define RC_MK2_s_UCmdList(c, a, b)          mmk_ucmdlist_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_UCmdList(x, i)            rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_UCmdList(x, b)         ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_UCmdList(x, b)         ((void)(x), (void)(b))
#define RC_WORTHY_s_UCmdList(x, h)          ((void)(x), (void)(h), false)
#define RC_DIAG_s_UCmdList(x)               ((void)(x), false)
#define RC_EQ_s_UCmdList(a, b)              ((a) == (b))

/* ── PCmd & PCmdList: 48-bit immediate ((data << 16) | (ctor + 1)), stack uint64_t array */
static inline uint64_t mmk_pack_cmd(uint16_t ctor, uint64_t data) {
    return (data << 16) | ((uint64_t)ctor + 1u);
}

#define RC_HOST_VIEW_PCmd 1
#define RC_VIEW_ACCEPTS_PCmd(x)             RC_IS_IMM(x)
#define RC_TAG_s_PCmd(x)                    ((uint16_t)((RC_IMM_VAL(x) & 0xFFFFu) - 1u))
#define RC_KID_s_PCmd(x, i)                 ((void)(i), RC_IMM(RC_IMM_VAL(x) >> 16))
#define RC_NUL_s_PCmd(c)                    RC_IMM((uint64_t)(c) + 1u)
#define RC_MK1_s_PCmd(c, a)                 RC_IMM(mmk_pack_cmd((uint16_t)(c), RC_IMM_VAL(a)))
#define RC_SLOT_s_PCmd(x, i)                rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_PCmd(x, b)             ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_PCmd(x, b)             ((void)(x), (void)(b))
#define RC_WORTHY_s_PCmd(x, h)              ((void)(x), (void)(h), false)
#define RC_DIAG_s_PCmd(x)                   ((void)(x), false)
#define RC_EQ_s_PCmd(a, b)                  ((a) == (b))

RC_HOT_INLINE uint16_t mmk_pcmdlist_tag(T *x) {
    const uint64_t *p = (const uint64_t *)RC_HOST_PTR(x);
    return (*p == 0u) ? (uint16_t)C_pcs_nil : (uint16_t)C_pcs_cons;
}

RC_HOT_INLINE T *mmk_pcmdlist_kid(T *x, int i) {
    const uint64_t *p = (const uint64_t *)RC_HOST_PTR(x);
    return i == 0 ? RC_IMM(*p) : RC_HOST_VAL((void *)(p + 1));
}

static inline T *mmk_pcmdlist_mk2(uint16_t c, T *h, T *rest) {
    (void)c; (void)h; (void)rest;
    rc_refinement_fail("PCmdList is a read-only host view");
}

#define RC_HOST_VIEW_PCmdList 1
#define RC_TAG_s_PCmdList(x)                mmk_pcmdlist_tag(x)
#define RC_KID_s_PCmdList(x, i)             mmk_pcmdlist_kid((x), (i))
#define RC_NUL_s_PCmdList(c)                ((void)(c), RC_HOST_VAL((void *)g_mmk_empty_pcmds))
#define RC_MK2_s_PCmdList(c, a, b)          mmk_pcmdlist_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_PCmdList(x, i)            rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_PCmdList(x, b)         ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_PCmdList(x, b)         ((void)(x), (void)(b))
#define RC_WORTHY_s_PCmdList(x, h)          ((void)(x), (void)(h), false)
#define RC_DIAG_s_PCmdList(x)               ((void)(x), false)
#define RC_EQ_s_PCmdList(a, b)              ((a) == (b))

/* ── TermEntry & ThmEntry: compact structs in decl_store (Phase A) + interned
 *    te.sem / ke.sem nodes (Phase B) + static te.absent / ke.absent. ────────── */
RC_HOT_INLINE uint16_t mmk_termentry_tag(T *x) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) return (uint16_t)C_te_entry;
    if (RC_IS_INODE(x)) return (uint16_t)C_te_sem;
    return (uint16_t)C_te_absent;
}

RC_HOT_INLINE T *mmk_termentry_kid(T *x, int i) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        const Mm0TermEntryView *v = (const Mm0TermEntryView *)RC_HOST_PTR(x);
        switch (i) {
        case 0: return RC_IMM(v->nargs);
        case 1: return RC_NUL_symbolic(v->is_def ? C_bool_t : C_bool_f);
        case 2: return v->ret_ty;
        case 3: return v->arg_tys;
        case 4: return v->ucmds;
        case 5: return RC_NUL_symbolic(v->is_local ? C_bool_t : C_bool_f);
        default: rc_refinement_fail("bad TermEntry kid");
        }
    }
    if (RC_IS_INODE(x)) return RC_KID_intern(x, i);
    rc_refinement_fail("bad TermEntry kid");
}

static inline T *mmk_termentry_mk6(uint16_t c, T *a0, T *a1, T *a2, T *a3, T *a4, T *a5) {
    (void)c;
    Mm0TermEntryView *v = (Mm0TermEntryView *)mmk_decl_store_alloc(mmk_decl_store(), sizeof *v, 8u);
    if (__builtin_expect(!v, 0))
        rc_refinement_fail("out of memory in MM0 declaration store");
    v->nargs = (uint32_t)RC_IMM_VAL(a0);
    v->is_def = (RC_TAG_symbolic(a1) == C_bool_t) ? 1u : 0u;
    v->is_local = (RC_TAG_symbolic(a5) == C_bool_t) ? 1u : 0u;
    v->ret_ty = a2;
    v->arg_tys = a3;
    v->ucmds = a4;
    return RC_HOST_VAL(v);
}

#define RC_HOST_VIEW_TermEntry 1
#define RC_VIEW_ACCEPTS_TermEntry(x)        (RC_IS_HOST(x) || RC_IS_INODE(x) || RC_IS_HEAP(x))
#define RC_TAG_s_TermEntry(x)               mmk_termentry_tag(x)
#define RC_KID_s_TermEntry(x, i)            mmk_termentry_kid((x), (i))
#define RC_NUL_s_TermEntry(c)               RC_NUL_symbolic(c)
#define RC_MK5_s_TermEntry(c,a,b,d,e,f)     RC_MK5_intern((c),(a),(b),(d),(e),(f))
#define RC_MK6_s_TermEntry(c,a,b,d,e,f,g)   mmk_termentry_mk6((uint16_t)(c),(a),(b),(d),(e),(f),(g))
#define RC_SLOT_s_TermEntry(x, i)           rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_TermEntry(x, b)        ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_TermEntry(x, b)        ((void)(x), (void)(b))
#define RC_WORTHY_s_TermEntry(x, h)         ((void)(x), (void)(h), false)
#define RC_DIAG_s_TermEntry(x)              ((void)(x), false)
#define RC_EQ_s_TermEntry(a, b)             ((a) == (b))

RC_HOT_INLINE uint16_t mmk_thmentry_tag(T *x) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) return (uint16_t)C_ke_entry;
    if (RC_IS_INODE(x)) return (uint16_t)C_ke_sem;
    return (uint16_t)C_ke_absent;
}

RC_HOT_INLINE T *mmk_thmentry_kid(T *x, int i) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        const Mm0ThmEntryView *v = (const Mm0ThmEntryView *)RC_HOST_PTR(x);
        switch (i) {
        case 0: return RC_IMM(v->nargs);
        case 1: return v->arg_tys;
        case 2: return v->ucmds;
        case 3: return RC_NUL_symbolic(v->auth_tag == 0u ? C_ka_axiom : (v->auth_tag == 1u ? C_ka_hole : C_ka_thm));
        case 4: return v->deps;
        case 5: return RC_NUL_symbolic(v->is_local ? C_bool_t : C_bool_f);
        default: rc_refinement_fail("bad ThmEntry kid");
        }
    }
    if (RC_IS_INODE(x)) return RC_KID_intern(x, i);
    rc_refinement_fail("bad ThmEntry kid");
}

static inline T *mmk_thmentry_mk6(uint16_t c, T *a0, T *a1, T *a2, T *a3, T *a4, T *a5) {
    if (c == C_ke_sem)
        return RC_MK6_intern(c, a0, a1, a2, a3, a4, a5);
    Mm0ThmEntryView *v = (Mm0ThmEntryView *)mmk_decl_store_alloc(mmk_decl_store(), sizeof *v, 8u);
    if (__builtin_expect(!v, 0))
        rc_refinement_fail("out of memory in MM0 declaration store");
    v->nargs = (uint32_t)RC_IMM_VAL(a0);
    uint16_t atag = RC_TAG_symbolic(a3);
    v->auth_tag = (atag == C_ka_axiom) ? 0u : (atag == C_ka_hole ? 1u : 2u);
    v->is_local = (RC_TAG_symbolic(a5) == C_bool_t) ? 1u : 0u;
    v->arg_tys = a1;
    v->ucmds = a2;
    v->deps = a4;
    if (__builtin_expect(RC_IS_INODE(a4) && g_mmk_thm_inode_head != NULL, 0)) {
        Mm0ThmInodeNode *nd = (Mm0ThmInodeNode *)mmk_decl_store_alloc(mmk_decl_store(), sizeof *nd, 8u);
        if (__builtin_expect(!nd, 0))
            rc_refinement_fail("out of memory in MM0 declaration store");
        nd->deps = a4;
        nd->next = *g_mmk_thm_inode_head;
        *g_mmk_thm_inode_head = nd;
    }
    return RC_HOST_VAL(v);
}

#define RC_HOST_VIEW_ThmEntry 1
#define RC_VIEW_ACCEPTS_ThmEntry(x)         (RC_IS_HOST(x) || RC_IS_INODE(x) || RC_IS_HEAP(x))
#define RC_TAG_s_ThmEntry(x)                mmk_thmentry_tag(x)
#define RC_KID_s_ThmEntry(x, i)             mmk_thmentry_kid((x), (i))
#define RC_NUL_s_ThmEntry(c)                RC_NUL_symbolic(c)
#define RC_MK6_s_ThmEntry(c,a,b,d,e,f,g)    mmk_thmentry_mk6((uint16_t)(c),(a),(b),(d),(e),(f),(g))
#define RC_SLOT_s_ThmEntry(x, i)            rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_ThmEntry(x, b)         ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_ThmEntry(x, b)         ((void)(x), (void)(b))
#define RC_WORTHY_s_ThmEntry(x, h)          ((void)(x), (void)(h), false)
#define RC_DIAG_s_ThmEntry(x)               ((void)(x), false)
#define RC_EQ_s_ThmEntry(a, b)              ((a) == (b))

/* ── MbSlot: zero-alloc RC_HOST_VAL(e) for sl.expr(e); young heap for 2-ary slots */
#define RC_HOST_VIEW_MbSlot 1
#define RC_VIEW_ACCEPTS_MbSlot(x)           (RC_IS_HOST(x) || RC_IS_HEAP(x))
#define RC_TAG_s_MbSlot(x)                  (RC_IS_HOST(x) ? (uint16_t)C_sl_expr : (x)->tag)
#define RC_KID_s_MbSlot(x, i)               (RC_IS_HOST(x) ? (x) : (x)->k[(i)])
#define RC_MK1_s_MbSlot(c, a)               ((void)(c), (a))
#define RC_MK2_s_MbSlot(c, a, b)            rc_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_MbSlot(x, i)              rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_MbSlot(x, b)           ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_MbSlot(x, b)           ((void)(x), (void)(b))
#define RC_WORTHY_s_MbSlot(x, h)            ((void)(x), (void)(h), false)
#define RC_DIAG_s_MbSlot(x)                 ((void)(x), false)
#define RC_EQ_s_MbSlot(a, b)                ((a) == (b))

/* ── UHeapEntry: zero-alloc RC_HOST_VAL(e) for uh.arg(e), RC_IMM(p) for uh.saved(e) */
RC_HOT_INLINE T *mmk_uheap_mk1(uint16_t c, T *e) {
    if (c == C_uh_arg) return e;
    return RC_IMM(mmk_ptr_tag(RC_HOST_PTR(e), 0u));
}

RC_HOT_INLINE T *mmk_uheap_kid(T *x, int i) {
    (void)i;
    if (RC_IS_HOST(x)) return x;
    return RC_HOST_VAL(mmk_ptr_untag(RC_IMM_VAL(x)));
}

#define RC_HOST_VIEW_UHeapEntry 1
#define RC_VIEW_ACCEPTS_UHeapEntry(x)       (RC_IS_HOST(x) || RC_IS_IMM(x))
#define RC_TAG_s_UHeapEntry(x)              (RC_IS_HOST(x) ? (uint16_t)C_uh_arg : (uint16_t)C_uh_saved)
#define RC_KID_s_UHeapEntry(x, i)           mmk_uheap_kid((x), (i))
#define RC_MK1_s_UHeapEntry(c, a)           mmk_uheap_mk1((uint16_t)(c), (a))
#define RC_SLOT_s_UHeapEntry(x, i)          rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_UHeapEntry(x, b)       ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_UHeapEntry(x, b)       ((void)(x), (void)(b))
#define RC_WORTHY_s_UHeapEntry(x, h)        ((void)(x), (void)(h), false)
#define RC_DIAG_s_UHeapEntry(x)             ((void)(x), false)
#define RC_EQ_s_UHeapEntry(a, b)            ((a) == (b))

/* ── Cell: zero-alloc tagged RC_IMM for c.sort (0), c.slot(sl.expr) (1),
 *    c.uheap(uh.arg) (2), c.uheap(uh.saved) (3), c.term(te.entry) (4),
 *    c.thm(ke.entry) (5), c.thm(ke.absent) (6); static for c.none;
 *    interned RC_MK1_intern for c.term(te.sem/te.absent) and c.thm(ke.sem) so
 *    semantic entries survive rc_runtime_reset() and are GC-traced by rc_table_mark;
 *    young rc_mk1 only for c.slot(proof/conv/coconv). */
RC_HOT_INLINE uint16_t mmk_cell_tag(T *x) {
    if (__builtin_expect(RC_IS_IMM(x), 1)) {
        uint64_t t = RC_IMM_VAL(x) & 7u;
        if (t == 2u || t == 3u) return (uint16_t)C_c_uheap;
        if (t == 1u) return (uint16_t)C_c_slot;
        if (t == 4u) return (uint16_t)C_c_term;
        if (t == 5u || t == 6u) return (uint16_t)C_c_thm;
        return t == 0u ? (uint16_t)C_c_sort : (uint16_t)C_c_none;
    }
    if (RC_IS_INODE(x)) return RC_TAG_intern(x);
    return x->tag;
}

RC_HOT_INLINE T *mmk_cell_kid(T *x, int i) {
    (void)i;
    if (__builtin_expect(RC_IS_IMM(x), 1)) {
        uint64_t v = RC_IMM_VAL(x);
        uint64_t t = v & 7u;
        /* cases 1 (sl.expr), 2 (uh.arg), 4 (TermEntry), 5 (ThmEntry) share the exact host-ptr encoding */
        if (__builtin_expect(((1u << t) & 0x36u) != 0u, 1))
            return RC_HOST_VAL(mmk_ptr_untag(v));
        if (t == 3u) return RC_IMM(v & ~UINT64_C(7));               /* uh.saved(e) */
        if (t == 0u) return RC_IMM(v >> 3);                         /* SortMods */
        if (t == 6u) return RC_NUL_symbolic(C_ke_absent);           /* ThmEntry ke.absent */
        rc_refinement_fail("bad Cell tag");
    }
    if (RC_IS_INODE(x)) return RC_KID_intern(x, 0);
    return x->k[0];
}

static RC_COLD __attribute__((noinline)) T *mmk_cell_mk1_intern_cold(uint16_t c, T *a) {
    return RC_MK1_intern(c, a);
}

RC_HOT_INLINE T *mmk_cell_mk1(uint16_t c, T *a) {
    if (c == C_c_slot) {
        if (__builtin_expect(RC_IS_HOST(a), 1))
            return RC_IMM(mmk_ptr_tag(RC_HOST_PTR(a), 1u));
        return rc_mk1(c, a);
    }
    if (c == C_c_uheap) {
        if (__builtin_expect(RC_IS_HOST(a), 1))
            return RC_IMM(mmk_ptr_tag(RC_HOST_PTR(a), 2u));
        return RC_IMM((RC_IMM_VAL(a) & ~UINT64_C(7)) | 3u);
    }
    if (c == C_c_sort) return RC_IMM((RC_IMM_VAL(a) << 3) | 0u);
    if (c == C_c_term) {
        if (__builtin_expect(RC_IS_HOST(a), 1))
            return RC_IMM(mmk_ptr_tag(RC_HOST_PTR(a), 4u));
        return mmk_cell_mk1_intern_cold(c, a);
    }
    if (c == C_c_thm) {
        if (__builtin_expect(RC_IS_HOST(a), 1))
            return RC_IMM(mmk_ptr_tag(RC_HOST_PTR(a), 5u));
        if (RC_IS_INODE(a))
            return mmk_cell_mk1_intern_cold(c, a);
        return RC_IMM(6u);
    }
    return rc_mk1(c, a);
}

#define RC_HOST_VIEW_Cell 1
#define RC_VIEW_ACCEPTS_Cell(x)             (RC_IS_IMM(x) || RC_IS_INODE(x) || RC_IS_HEAP(x))
#define RC_TAG_s_Cell(x)                    mmk_cell_tag(x)
#define RC_KID_s_Cell(x, i)                 mmk_cell_kid((x), (i))
#define RC_NUL_s_Cell(c)                    RC_NUL_symbolic(c)
#define RC_MK1_s_Cell(c, a)                 mmk_cell_mk1((uint16_t)(c), (a))
#define RC_SLOT_s_Cell(x, i)                rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_Cell(x, b)             ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_Cell(x, b)             ((void)(x), (void)(b))
#define RC_WORTHY_s_Cell(x, h)              ((void)(x), (void)(h), false)
#define RC_DIAG_s_Cell(x)                   ((void)(x), false)
#define RC_EQ_s_Cell(a, b)                  ((a) == (b))

/* ── MbExprList: hybrid zero-copy view onto NULL-terminated &e->args[i] slices
 *    plus young-heap rc_mk2 cons cells for dynamically built lists (ustack/hyps/args). */
RC_HOT_INLINE uint16_t mmk_mbelist_tag(T *x) {
    if (RC_IS_HOST(x)) {
        Mm0MbExpr *const *p = (Mm0MbExpr *const *)RC_HOST_PTR(x);
        return *p ? (uint16_t)C_mbe_cons : (uint16_t)C_mbe_nil;
    }
    return x->tag;
}

RC_HOT_INLINE T *mmk_mbelist_kid(T *x, int i) {
    if (RC_IS_HOST(x)) {
        Mm0MbExpr *const *p = (Mm0MbExpr *const *)RC_HOST_PTR(x);
        return i == 0 ? RC_HOST_VAL((void *)p[0]) : RC_HOST_VAL((void *)(p + 1));
    }
    return x->k[i];
}

#define RC_HOST_VIEW_MbExprList 1
#define RC_VIEW_ACCEPTS_MbExprList(x)       (RC_IS_HOST(x) || RC_IS_HEAP(x))
#define RC_TAG_s_MbExprList(x)              mmk_mbelist_tag(x)
#define RC_KID_s_MbExprList(x, i)           mmk_mbelist_kid((x), (i))
#define RC_NUL_s_MbExprList(c)              RC_NUL_symbolic(c)
#define RC_MK2_s_MbExprList(c, a, b)        rc_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_MbExprList(x, i)          rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_MbExprList(x, b)       ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_MbExprList(x, b)       ((void)(x), (void)(b))
#define RC_WORTHY_s_MbExprList(x, h)        ((void)(x), (void)(h), false)
#define RC_DIAG_s_MbExprList(x)             ((void)(x), false)
#define RC_EQ_s_MbExprList(a, b)            ((a) == (b))

/* ── MbExpr: direct zero-copy view of Mm0MbExpr* in Mm0Arena (allocation identity) */
RC_HOT_INLINE uint16_t mmk_mbexpr_tag(T *x) {
    const Mm0MbExpr *e = (const Mm0MbExpr *)RC_HOST_PTR(x);
    return e->app ? (uint16_t)C_mb_app : (uint16_t)C_mb_var;
}

RC_HOT_INLINE T *mmk_mbexpr_kid(T *x, int i) {
    const Mm0MbExpr *e = (const Mm0MbExpr *)RC_HOST_PTR(x);
    if (i == 0) return RC_IMM(e->alloc_id);
    if (i == 1) return RC_IMM(e->id);
    if (!e->app) {
        switch (i) {
        case 2: return (e->type & MMB_TYPE_BOUND_BIT) ? RC_NUL_symbolic(C_bool_t) : RC_NUL_symbolic(C_bool_f);
        case 3: return RC_IMM(MMB_TYPE_SORT(e->type));
        case 4: return RC_IMM(e->type & MMB_TYPE_DEPS_MASK);
        default: rc_refinement_fail("bad MbExpr var kid");
        }
    } else {
        switch (i) {
        case 2: return RC_IMM(MMB_TYPE_SORT(e->type));
        case 3: return RC_IMM(e->type & MMB_TYPE_DEPS_MASK);
        case 4: return RC_HOST_VAL((void *)&e->args[0]);
        default: rc_refinement_fail("bad MbExpr app kid");
        }
    }
}

static RC_COLD __attribute__((noinline)) T *mmk_mbexpr_mk_app_many(
    Mm0Arena *arena, T *a0, T *a1, T *a2, T *a3,
    Mm0MbExpr *s0, Mm0MbExpr *s1, Mm0MbExpr *s2, Mm0MbExpr *s3, T *rest) {
    size_t n = 4u;
    for (T *p = rest; mmk_mbelist_tag(p) == C_mbe_cons; p = mmk_mbelist_kid(p, 1))
        ++n;
    if (n > UINT16_MAX)
        rc_refinement_fail("MMB term arity exceeds 65535");
    Mm0MbExpr *e = (Mm0MbExpr *)mm0_arena_alloc(arena, sizeof(Mm0MbExpr) + (n + 1u) * sizeof(Mm0MbExpr *));
    if (__builtin_expect(!e, 0))
        rc_refinement_fail("out of memory in MM0 expression store");
    uint64_t sort = RC_IMM_VAL(a2);
    uint64_t deps = mmk_deps_to_u64(a3);
    e->type = ((sort & 0x7Fu) << 56) | deps;
    e->alloc_id = (uint32_t)RC_IMM_VAL(a0);
    e->id = (uint32_t)RC_IMM_VAL(a1);
    e->nargs = (uint16_t)n;
    e->app = 1;
    e->args[0] = s0; e->args[1] = s1; e->args[2] = s2; e->args[3] = s3;
    size_t idx = 4u;
    for (T *p = rest; mmk_mbelist_tag(p) == C_mbe_cons; p = mmk_mbelist_kid(p, 1))
        e->args[idx++] = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(p, 0));
    e->args[n] = NULL;
    return RC_HOST_VAL(e);
}

static inline T *mmk_mbexpr_mk_app(T *a0, T *a1, T *a2, T *a3, T *a4) {
    Mm0Arena *arena = mmk_store();
    Mm0MbExpr *s0 = NULL, *s1 = NULL, *s2 = NULL, *s3 = NULL;
    size_t n = 0;
    T *cur = a4;
    if (__builtin_expect(!RC_IS_HOST(cur), 1)) {
        if (cur->tag == C_mbe_cons) {
            s0 = (Mm0MbExpr *)RC_HOST_PTR(cur->k[0]);
            cur = cur->k[1];
            n = 1u;
            if (__builtin_expect(!RC_IS_HOST(cur), 1) && cur->tag == C_mbe_cons) {
                s1 = (Mm0MbExpr *)RC_HOST_PTR(cur->k[0]);
                cur = cur->k[1];
                n = 2u;
                if (__builtin_expect(mmk_mbelist_tag(cur) == C_mbe_cons, 0)) {
                    s2 = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(cur, 0));
                    cur = mmk_mbelist_kid(cur, 1);
                    n = 3u;
                    if (mmk_mbelist_tag(cur) == C_mbe_cons) {
                        s3 = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(cur, 0));
                        cur = mmk_mbelist_kid(cur, 1);
                        n = 4u;
                        if (__builtin_expect(mmk_mbelist_tag(cur) == C_mbe_cons, 0))
                            return mmk_mbexpr_mk_app_many(arena, a0, a1, a2, a3, s0, s1, s2, s3, cur);
                    }
                }
            } else if (__builtin_expect(RC_IS_HOST(cur) && mmk_mbelist_tag(cur) == C_mbe_cons, 0)) {
                s1 = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(cur, 0));
                cur = mmk_mbelist_kid(cur, 1);
                n = 2u;
                if (mmk_mbelist_tag(cur) == C_mbe_cons) {
                    s2 = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(cur, 0));
                    cur = mmk_mbelist_kid(cur, 1);
                    n = 3u;
                    if (mmk_mbelist_tag(cur) == C_mbe_cons) {
                        s3 = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(cur, 0));
                        cur = mmk_mbelist_kid(cur, 1);
                        n = 4u;
                        if (mmk_mbelist_tag(cur) == C_mbe_cons)
                            return mmk_mbexpr_mk_app_many(arena, a0, a1, a2, a3, s0, s1, s2, s3, cur);
                    }
                }
            }
        }
    } else if (mmk_mbelist_tag(cur) == C_mbe_cons) {
        s0 = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(cur, 0));
        cur = mmk_mbelist_kid(cur, 1);
        n = 1u;
        if (mmk_mbelist_tag(cur) == C_mbe_cons) {
            s1 = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(cur, 0));
            cur = mmk_mbelist_kid(cur, 1);
            n = 2u;
            if (mmk_mbelist_tag(cur) == C_mbe_cons) {
                s2 = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(cur, 0));
                cur = mmk_mbelist_kid(cur, 1);
                n = 3u;
                if (mmk_mbelist_tag(cur) == C_mbe_cons) {
                    s3 = (Mm0MbExpr *)RC_HOST_PTR(mmk_mbelist_kid(cur, 0));
                    cur = mmk_mbelist_kid(cur, 1);
                    n = 4u;
                    if (mmk_mbelist_tag(cur) == C_mbe_cons)
                        return mmk_mbexpr_mk_app_many(arena, a0, a1, a2, a3, s0, s1, s2, s3, cur);
                }
            }
        }
    }
    Mm0MbExpr *e = (Mm0MbExpr *)mm0_arena_alloc(arena, sizeof(Mm0MbExpr) + (n + 1u) * sizeof(Mm0MbExpr *));
    if (__builtin_expect(!e, 0))
        rc_refinement_fail("out of memory in MM0 expression store");
    uint64_t sort = RC_IMM_VAL(a2);
    uint64_t deps = mmk_deps_to_u64(a3);
    e->type = ((sort & 0x7Fu) << 56) | deps;
    e->alloc_id = (uint32_t)RC_IMM_VAL(a0);
    e->id = (uint32_t)RC_IMM_VAL(a1);
    e->nargs = (uint16_t)n;
    e->app = 1;
    switch (n) {
    case 4u: e->args[3] = s3; /* fallthrough */
    case 3u: e->args[2] = s2; /* fallthrough */
    case 2u: e->args[1] = s1; /* fallthrough */
    case 1u: e->args[0] = s0; /* fallthrough */
    default: break;
    }
    e->args[n] = NULL;
    return RC_HOST_VAL(e);
}

static inline T *mmk_mbexpr_mk_var(T *a0, T *a1, T *a2, T *a3, T *a4) {
    Mm0Arena *arena = mmk_store();
    Mm0MbExpr *e = (Mm0MbExpr *)mm0_arena_alloc(arena, sizeof(Mm0MbExpr) + sizeof(Mm0MbExpr *));
    if (__builtin_expect(!e, 0))
        rc_refinement_fail("out of memory in MM0 expression store");
    uint64_t sort = RC_IMM_VAL(a3);
    uint64_t deps = mmk_deps_to_u64(a4);
    uint64_t bnd = (RC_TAG_symbolic(a2) == C_bool_t) ? MMB_TYPE_BOUND_BIT : 0u;
    e->type = bnd | ((sort & 0x7Fu) << 56) | deps;
    e->alloc_id = (uint32_t)RC_IMM_VAL(a0);
    e->id = (uint32_t)RC_IMM_VAL(a1);
    e->nargs = 0;
    e->app = 0;
    e->args[0] = NULL;
    return RC_HOST_VAL(e);
}

RC_HOT_INLINE T *mmk_mbexpr_mk5(uint16_t c, T *a0, T *a1, T *a2, T *a3, T *a4) {
    if (c == C_mb_app) return mmk_mbexpr_mk_app(a0, a1, a2, a3, a4);
    if (c == C_mb_var) return mmk_mbexpr_mk_var(a0, a1, a2, a3, a4);
    rc_refinement_fail("bad MbExpr constructor");
}

#define RC_HOST_VIEW_MbExpr 1
#define RC_TAG_s_MbExpr(x)                  mmk_mbexpr_tag(x)
#define RC_KID_s_MbExpr(x, i)               mmk_mbexpr_kid((x), (i))
#define RC_MK5_s_MbExpr(c,a,b,d,e,f)        mmk_mbexpr_mk5((uint16_t)(c),(a),(b),(d),(e),(f))
#define RC_SLOT_s_MbExpr(x, i)              rc_intern_slot((x), (i))
#define RC_LAW_HAS_s_MbExpr(x, b)           ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_MbExpr(x, b)           ((void)(x), (void)(b))
#define RC_WORTHY_s_MbExpr(x, h)            ((void)(x), (void)(h), false)
#define RC_DIAG_s_MbExpr(x)                 ((void)(x), false)
#define RC_EQ_s_MbExpr(a, b)                ((a) == (b))

#endif /* MM0_HOST_VIEWS_INC */
