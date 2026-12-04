/* rc_rt.c - runtime of procedures compiled by rulec (see rc_rt.h). */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "rc_rt.h"
#include "src/utf8.h"

#include <stdio.h>
#include <stdlib.h>
#include <time.h>

RC_HEAP_LOCAL char *rc_hp, *rc_hlim;
RC_HEAP_LOCAL RcStats rc_stats;
RC_HEAP_LOCAL RcBudget rc_budget;
RC_HEAP_LOCAL uint32_t rc_memo_rec_depth, rc_memo_rec_work;

_Noreturn void rc_budget_fail_exhausted(void) {
    *rc_budget.used = rc_budget.limit;
    rc_refinement_fail("budget exhausted");
}
void rc_budget_poll_slow(uint64_t raw) {
    if (rc_budget.raw_limit && raw > rc_budget.raw_limit)
        rc_refinement_fail("budget exhausted");
    if ((raw & 1023u) == 0u && rc_budget.interrupt_hook != NULL) {
        if (rc_budget.interrupt_hook())
            rc_refinement_fail("budget interrupted");
    }
}
__attribute__((noinline)) void rc_rule_watched(uint16_t r) {
    uint64_t *used = rc_budget.used;
    if (used != (uint64_t *)0) {
        uint64_t w = rc_budget.weight ? (uint64_t)rc_budget.weight[r] : UINT64_C(1);
        if (w) {
            uint64_t u = *used;
            uint64_t lim = rc_budget.limit;
            if (__builtin_expect(lim && (u >= lim || w > lim - u), 0))
                rc_budget_fail_exhausted();
            *used = u + w;
        }
        uint64_t raw = ++rc_budget.raw;
        if (__builtin_expect((raw & 1023u) == 0u || (rc_budget.raw_limit && raw > rc_budget.raw_limit), 0))
            rc_budget_poll_slow(raw);
    }
    if (rc_trace_on) rc_trace_push(r);
}
RC_HEAP_LOCAL T *rc_roots[8];
TH rc_empty_bytes = {0, RC_SPACE_STATIC, RC_FLAG_BYTES, 0};
#ifdef RC_PROFILE
uint64_t rc_prof_objects;
#endif

/* --------------------------------------------------------------------- chunks */
typedef struct Chunk { struct Chunk *next; char *start, *end, *top; } Chunk;

static Chunk *chunk_new(size_t bytes) {
    Chunk *c = malloc(sizeof *c);
    if (!c) { fputs("rc: out of memory (chunk)\n", stderr); exit(3); }
    c->start = aligned_alloc(64, (bytes + 63) & ~(size_t)63);
    if (!c->start) { fputs("rc: out of memory (chunk)\n", stderr); exit(3); }
    c->end = c->start + bytes;
    c->top = c->start;
    c->next = NULL;
    return c;
}
static void chunks_free(Chunk *c) {
    while (c) { Chunk *n = c->next; RC_ASAN_UNPOISON(c->start, (size_t)(c->end - c->start)); free(c->start); free(c); c = n; }
}

static size_t young_chunk_bytes = (size_t)8 << 20;
static RC_HEAP_LOCAL Chunk *young_first, *young_cur;
/* the young chunks after the first are kept for the next run (or the next fill after a minor
 * collection) up to this many bytes in all, so that a run that fills as much as an earlier one
 * writes memory already mapped instead of faulting in fresh pages; the rest is freed */
static size_t young_retain_bytes = (size_t)256 << 20;
void rc_runtime_retain(size_t bytes) { young_retain_bytes = bytes; }
static void young_rewind(void) {
    size_t kept = (size_t)(young_first->end - young_first->start);
    Chunk *c = young_first;
    while (c->next && kept + (size_t)(c->next->end - c->next->start) <= young_retain_bytes) {
        c = c->next;
        kept += (size_t)(c->end - c->start);
    }
    chunks_free(c->next);
    c->next = NULL;
    young_cur = young_first;
    rc_hp = young_first->start;
    rc_hlim = young_first->end;
}
static RC_HEAP_LOCAL Chunk *old_first, *old_cur;
static RC_HEAP_LOCAL char *old_hp;
static RC_HEAP_LOCAL uint8_t cur_old = RC_SPACE_OLD0;
static RC_HEAP_LOCAL uint64_t old_bytes_in_use, old_live_after_major;
static RC_HEAP_LOCAL uint64_t major_threshold = (uint64_t)64 << 20;

void rc_runtime_init(size_t young_chunk) {
    if (young_chunk) young_chunk_bytes = young_chunk;
    if (!young_first) {
        young_first = young_cur = chunk_new(young_chunk_bytes);
        rc_hp = young_cur->start;
        rc_hlim = young_cur->end;
    }
}

void rc_heap_swap(RcHeap *h) {
    RcHeap cur = {young_first, young_cur, old_first, old_cur, rc_hp, rc_hlim, old_hp, cur_old,
                  old_bytes_in_use, old_live_after_major, major_threshold,
                  {0}, rc_pend, rc_pend_depth, rc_pend_cap, rc_stop_mark, rc_root_slots, rc_root_nslots, rc_tc};
    memcpy(cur.roots, rc_roots, sizeof cur.roots);
    if (young_cur) young_cur->top = rc_hp;
    young_first = h->young_first; young_cur = h->young_cur;
    old_first = h->old_first; old_cur = h->old_cur;
    rc_hp = h->hp; rc_hlim = h->hlim; old_hp = h->old_hp;
    cur_old = h->cur_old ? h->cur_old : RC_SPACE_OLD0;
    old_bytes_in_use = h->old_bytes_in_use; old_live_after_major = h->old_live_after_major;
    major_threshold = h->major_threshold ? h->major_threshold : (uint64_t)64 << 20;
    memcpy(rc_roots, h->roots, sizeof cur.roots);
    rc_pend = h->pend; rc_pend_depth = h->pend_depth; rc_pend_cap = h->pend_cap;
    rc_stop_mark = h->stop_mark;
    rc_root_slots = h->root_slots; rc_root_nslots = h->root_nslots;
    rc_tc = h->tc;
    *h = cur;
}
void rc_heap_free(RcHeap *h) {
    chunks_free(h->young_first);
    chunks_free(h->old_first);
    free(h->pend);
    *h = (RcHeap){0};
}

uint64_t rc_young_in_use(void) {
    uint64_t n = 0;
    for (Chunk *c = young_first; c; c = c->next) {
        if (c == young_cur) { n += (uint64_t)(rc_hp - c->start); break; }
        n += (uint64_t)(c->top - c->start);
    }
    return n;
}
uint64_t rc_old_in_use(void) { return old_bytes_in_use; }

T *rc_alloc_slow(size_t b) {
    if (!young_cur) {   /* an empty heap: its first young chunk */
        young_first = young_cur = chunk_new(b > young_chunk_bytes ? b : young_chunk_bytes);
        young_cur->top = young_cur->start;
        rc_hp = young_cur->start + b;
        rc_hlim = young_cur->end;
        return (T *)young_cur->start;
    }
    young_cur->top = rc_hp;
    if (young_cur->next && (size_t)(young_cur->next->end - young_cur->next->start) >= b) {
        young_cur = young_cur->next;
    } else {
        Chunk *c = chunk_new(b > young_chunk_bytes ? b : young_chunk_bytes);
        c->next = young_cur->next;
        young_cur->next = c;
        young_cur = c;
    }
    young_cur->top = young_cur->start;
    rc_hp = young_cur->start + b;
    rc_hlim = young_cur->end;
    RC_ASAN_UNPOISON(young_cur->start, b);
    return (T *)young_cur->start;
}

static inline size_t obj_size(const T *x) {
    if (x->flags & RC_FLAG_BYTES) {
        size_t pay = ((size_t)x->n + 7u) & ~(size_t)7u;
        return sizeof(TH) + (pay < 8 ? 8 : pay);
    }
    return sizeof(TH) + (size_t)(x->n ? x->n : 1u) * sizeof(T *);
}

T *rc_bytes_new(const uint8_t *b, size_t n) {
    if (n == 0) return (T *)&rc_empty_bytes;
    if (n > UINT32_MAX) rc_refinement_fail("byte string too long");
    size_t pay = (n + 7u) & ~(size_t)7u;
    T *t = rc_alloc_bytes(sizeof(TH) + (pay < 8 ? 8 : pay));
    t->tag = 0; t->space = RC_SPACE_YOUNG; t->flags = RC_FLAG_BYTES; t->n = (uint32_t)n;
    if (b) memcpy(t->k, b, n);
    RC_PROF_OBJ();
    return t;
}

#include <sys/mman.h>
void *rc_alloc_table(size_t bytes) {
    size_t huge = (size_t)2 << 20;
    if (bytes < huge) return calloc(1, bytes ? bytes : 1);
    size_t rounded = (bytes + huge - 1) & ~(huge - 1);
    void *t = aligned_alloc(huge, rounded);
    if (!t) return NULL;
#ifdef MADV_HUGEPAGE
    madvise(t, rounded, MADV_HUGEPAGE);
#endif
    memset(t, 0, bytes);
    return t;
}

void (*rc_fail_hook)(const char *what);
_Noreturn void rc_refinement_fail(const char *what) {
    if (rc_fail_hook) rc_fail_hook(what);
    fprintf(stderr, "rc: refinement violation: %s\n", what);
    exit(5);
}

/* --------------------------------------------------------------- old space */
static RC_HEAP_LOCAL Chunk *to_first, *to_cur;  /* the space being filled during a copy */
static RC_HEAP_LOCAL char *to_hp;

static T *to_alloc(size_t b) {
    if (!to_cur || (size_t)(to_cur->end - to_hp) < b) {
        if (to_cur) to_cur->top = to_hp;
        size_t want = (size_t)32 << 20;
        Chunk *c = chunk_new(b > want ? b : want);
        if (to_cur) to_cur->next = c; else to_first = c;
        to_cur = c;
        to_hp = c->start;
    }
    T *r = (T *)to_hp;
    to_hp += b;
    return r;
}

static RC_HEAP_LOCAL uint8_t to_space_id;
static RC_HEAP_LOCAL uint64_t copied_bytes;

static inline T *evacuate(T *x, bool major) {
    if (!RC_IS_HEAP(x)) return x;                         /* immediate or foreign */
    if (x->space == RC_SPACE_STATIC) return x;
    if (!major && x->space != RC_SPACE_YOUNG) return x;  /* old: no old term points to a young one */
    if (major && x->space == to_space_id) return x;
    if (x->flags & RC_FLAG_FWD) return x->k[0];
    size_t sz = obj_size(x);
    T *y = to_alloc(sz);
    memcpy(y, x, sz);
    y->space = to_space_id;
    x->flags |= RC_FLAG_FWD;
    x->k[0] = y;
    copied_bytes += sz;
    return y;
}

/* Cheney scan from (chunk, pointer) to the end of the to-space */
static void scan_from(Chunk *c, char *p, bool major) {
    for (;;) {
        char *lim = c == to_cur ? to_hp : c->top;
        while (p < lim) {
            T *y = (T *)p;
            if (!(y->flags & RC_FLAG_BYTES))
                for (uint32_t i = 0; i < y->n; i++) y->k[i] = evacuate(y->k[i], major);
            p += obj_size(y);
            lim = c == to_cur ? to_hp : c->top;
        }
        if (c == to_cur) break;
        c = c->next;
        p = c->start;
    }
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

void (*rc_extra_roots_hook)(int major, T *(*evac)(T *x));
RC_HEAP_LOCAL T **rc_root_slots;
RC_HEAP_LOCAL size_t rc_root_nslots;
static T *evac_minor_fn(T *x) { return evacuate(x, false); }
static T *evac_major_fn(T *x) { return evacuate(x, true); }

static void minor(int nroots) {
    /* promote into the current old space: continue its last chunk */
    to_first = old_first; to_cur = old_cur; to_hp = old_hp; to_space_id = cur_old;
    Chunk *scan_c = to_cur; char *scan_p = to_hp;
    copied_bytes = 0;
    for (int i = 0; i < nroots; i++) rc_roots[i] = evacuate(rc_roots[i], false);
    for (size_t f = 0; f < rc_pend_depth; f++)
        for (uint8_t i = 0; i < rc_pend[f].n; i++) if (i != rc_pend[f].k) rc_pend[f].a[i] = evacuate(rc_pend[f].a[i], false);
    for (size_t i = 0; i < rc_root_nslots; i++) rc_root_slots[i] = evacuate(rc_root_slots[i], false);
    if (rc_extra_roots_hook) rc_extra_roots_hook(0, evac_minor_fn);
    if (!scan_c) { scan_c = to_first; scan_p = scan_c ? scan_c->start : NULL; }
    if (scan_c) scan_from(scan_c, scan_p, false);
    old_first = to_first; old_cur = to_cur; old_hp = to_hp;
    old_bytes_in_use += copied_bytes;
    rc_stats.promoted_bytes += copied_bytes;
    rc_stats.minor_gcs++;
    /* reset the young space (its chunks kept up to the retention bound) */
    young_rewind();
}

static void major(int nroots) {
    Chunk *from = old_first;
    to_first = to_cur = NULL; to_hp = NULL;
    to_space_id = cur_old == RC_SPACE_OLD0 ? RC_SPACE_OLD1 : RC_SPACE_OLD0;
    copied_bytes = 0;
    for (int i = 0; i < nroots; i++) rc_roots[i] = evacuate(rc_roots[i], true);
    for (size_t f = 0; f < rc_pend_depth; f++)
        for (uint8_t i = 0; i < rc_pend[f].n; i++) if (i != rc_pend[f].k) rc_pend[f].a[i] = evacuate(rc_pend[f].a[i], true);
    for (size_t i = 0; i < rc_root_nslots; i++) rc_root_slots[i] = evacuate(rc_root_slots[i], true);
    if (rc_extra_roots_hook) rc_extra_roots_hook(1, evac_major_fn);
    if (to_first) scan_from(to_first, to_first->start, true);
    chunks_free(from);
    old_first = to_first; old_cur = to_cur; old_hp = to_hp;
    cur_old = to_space_id;
    old_bytes_in_use = copied_bytes;
    old_live_after_major = copied_bytes;
    rc_stats.major_copied_bytes += copied_bytes;
    rc_stats.major_gcs++;
    major_threshold = 2 * old_live_after_major > ((uint64_t)64 << 20) ? 2 * old_live_after_major : ((uint64_t)64 << 20);
}

/* a safepoint collects the young space once it holds this much: small enough that the young space
 * stays in the processor's second-level cache (measured: 0.5 to 2 MiB about 4% fewer cycles than
 * 4 MiB on the HOL Light module and its reader, 16 MiB 15% more) */
#ifndef RC_YOUNG_GC_KB
#define RC_YOUNG_GC_KB 1024
#endif
static uint64_t young_gc_threshold = (uint64_t)RC_YOUNG_GC_KB << 10;

void (*rc_foreign_hook)(int nroots);

RC_HEAP_LOCAL bool (*rc_stop_hook)(void);
RC_HEAP_LOCAL size_t rc_stop_mark;
static __attribute__((noinline)) void safepoint_gc(int nroots, uint64_t used) {
    uint64_t t0 = now_ns();
    rc_stats.young_bytes += used;
    if (used > rc_stats.young_peak) rc_stats.young_peak = used;
    minor(nroots);
    if (old_bytes_in_use > rc_stats.old_live_peak) rc_stats.old_live_peak = old_bytes_in_use;
    if (old_bytes_in_use > major_threshold) major(nroots);
    rc_stats.gc_ns += now_ns() - t0;
}

bool rc_safepoint(int nroots) {
    if (__builtin_expect(rc_trace_on, 0)) rc_trace_push(RC_EV_RECORD);
    uint64_t used = __builtin_expect(young_first != NULL && young_cur == young_first, 1)
        ? (uint64_t)(rc_hp - young_first->start)
        : rc_young_in_use();
    if (__builtin_expect(used >= young_gc_threshold, 0)) safepoint_gc(nroots, used);
    if (rc_foreign_hook) rc_foreign_hook(nroots);
    return rc_stop_hook && rc_stop_hook();
}

void rc_major_now(int nroots) {
    uint64_t t0 = now_ns();
    uint64_t used = rc_young_in_use();
    rc_stats.young_bytes += used;
    if (used > rc_stats.young_peak) rc_stats.young_peak = used;
    minor(nroots);
    if (old_bytes_in_use > rc_stats.old_live_peak) rc_stats.old_live_peak = old_bytes_in_use;
    major(nroots);
    rc_stats.gc_ns += now_ns() - t0;
}

/* ---------------------------------------------------------------------- regions */
RcRegion rc_region_begin(void) { return (RcRegion){young_cur, rc_hp}; }
RC_HEAP_LOCAL void (*rc_no_value_hook)(int judgment, int n, T *const *args);

/* the young space allocated since a region began, as address ranges in chunk order */
typedef struct { char *lo, *hi; } RcRange;
static RC_HEAP_LOCAL RcRange *rg_ranges;
static RC_HEAP_LOCAL size_t rg_nranges, rg_cap_ranges;
static RC_HEAP_LOCAL char *rg_buf;          /* the survivors, before they go back */
static RC_HEAP_LOCAL size_t rg_used, rg_cap;

static inline bool rg_in(const T *x) {
    const char *p = (const char *)x;
    for (size_t i = 0; i < rg_nranges; i++) if (p >= rg_ranges[i].lo && p < rg_ranges[i].hi) return true;
    return false;
}

/* The constructor of the module's sequence nodes, when its values have them (rc_cetta_bridge.h sets
 * it): a compaction then keeps a chain of cons cells (32 bytes an element) as one flat node of the
 * sequence's elements (8 bytes an element).  A cell inside the chain that something else holds
 * stands for a suffix of it: it is forwarded lazily (RC_FLAG_SEQ_LAZY with RC_FLAG_FWD: k[0] the flat
 * node, k[1] the suffix's offset, k[2] its length as before), made a slice of the flat node when it
 * is reached.  A sequence has the same elements in every spelling, and a cons cell is never the
 * spelling of a constructor's application (cons-atom copies those), nor is any of its suffixes. */
static int rc_seq_ctor = -1;
/* the atoms representation's strings (their constructor) and its one-character ASCII strings: a
 * chain of the latter is kept as a text (the bridge sets them) */
static int rc_text_ctor = -1;
static T *const *rc_text_ascii;
#define RC_FLAG_SEQ_LAZY 4u
static inline bool rg_seq_cons(const T *x) {
    return x->tag == (uint16_t)rc_seq_ctor && !(x->flags & RC_FLAG_BYTES) && (x->flags & RC_FLAG_SEQ_CONS);
}
/* the bytes of a one-character string term (its code point's, 1 to 4 of them as the atoms
 * representation's texts read them), or 0 when E is no such term */
static inline uint32_t rg_char_bytes(const T *e) {
    if (!RC_IS_HEAP(e) || e->tag != (uint16_t)rc_text_ctor || !(e->flags & RC_FLAG_BYTES) || e->n == 0u || e->n > 4u)
        return 0u;
    const uint8_t *b = (const uint8_t *)e->k;
    if (b[0] < 128u) return e->n == 1u ? 1u : 0u;
    uint32_t scalar = 0, w = 0;
    if (!cetta_utf8_decode_one_in(b, e->n, 0u, &scalar, &w, true)) return 0u;
    return w == e->n ? w : 0u;
}
/* the elements of a sequence node no compaction has moved, into OUT (LEN of them) */
static bool rg_seq_items(const T *x, T **out, uint32_t len) {
    if (x->tag != (uint16_t)rc_seq_ctor || (x->flags & (RC_FLAG_BYTES | RC_FLAG_FWD))) return false;
    if (x->flags & RC_FLAG_SEQ_STR) {
        /* a text of ASCII characters: its elements the one-character strings */
        const T *str = x->k[0];
        uint64_t off = (uint64_t)((int64_t)(intptr_t)x->k[1] >> 1);
        if (!rc_text_ascii || !RC_IS_HEAP(str) || !(str->flags & RC_FLAG_BYTES) ||
            (uint64_t)((int64_t)(intptr_t)x->k[2] >> 1) != len || off + len > str->n)
            return false;
        const uint8_t *b = (const uint8_t *)str->k + off;
        for (uint32_t i = 0; i < len; i++) {
            if (b[i] >= 128u || !rc_text_ascii[b[i]]) return false;   /* (a non-ASCII element would be made) */
            out[i] = rc_text_ascii[b[i]];
        }
        return true;
    }
    if (x->flags & RC_FLAG_SEQ_CONS) return false;
    if (x->flags & RC_FLAG_SEQ_SLICE) {
        const T *b = x->k[0];
        if (!RC_IS_HEAP(b) || (b->flags & (RC_FLAG_BYTES | RC_FLAG_FWD))) return false;
        uint32_t off = (uint32_t)((int64_t)(intptr_t)x->k[1] >> 1);
        if ((uint32_t)((int64_t)(intptr_t)x->k[2] >> 1) != len) return false;
        memcpy(out, b->k + off, (size_t)len * sizeof(T *));
        return true;
    }
    if (x->n != len) return false;
    memcpy(out, x->k, (size_t)len * sizeof(T *));
    return true;
}
static T *rg_alloc_copy(size_t sz) { T *y = (T *)(rg_buf + rg_used); rg_used += sz; return y; }
/* a cons chain from X as one flat node, or NULL when its tail is no sequence it can read in place */
static T *rg_flatten(T *x) {
    uint32_t n = (uint32_t)((int64_t)(intptr_t)x->k[2] >> 1), cells = 0;
    const T *c = x;
    while (cells < n && RC_IS_HEAP(c) && c->space == RC_SPACE_YOUNG && rg_seq_cons(c) && !(c->flags & RC_FLAG_FWD) && rg_in(c)) {
        cells++;
        c = c->k[1];
    }
    if (cells < 2) return NULL;
    uint32_t rest = n - cells;
    /* a chain of one-character strings, 64 of them or more, on a text or on nothing: a text of their
     * bytes (a string built a character at a time keeps the size of its text) */
    if (rc_text_ctor >= 0 && n >= 64u) {
        size_t bytes = 0;
        const T *cl = x;
        uint32_t i = 0;
        for (; i < cells; i++, cl = cl->k[1]) {
            uint32_t w = rg_char_bytes(cl->k[0]);
            if (!w) break;
            bytes += w;
        }
        /* the rest: a text, or a flat node or a slice of one-character strings */
        const T *rstr = NULL;
        T *const *ritems = NULL;
        uint64_t roff = 0, rbytes = 0;
        bool ok = i == cells;
        if (ok && rest) {
            ok = RC_IS_HEAP(c) && c->tag == (uint16_t)rc_seq_ctor && !(c->flags & (RC_FLAG_FWD | RC_FLAG_BYTES | RC_FLAG_SEQ_CONS));
            if (ok && (c->flags & RC_FLAG_SEQ_STR)) {
                rstr = c->k[0];
                roff = (uint64_t)((int64_t)(intptr_t)c->k[1] >> 1);
                ok = (uint32_t)((int64_t)(intptr_t)c->k[2] >> 1) == rest && RC_IS_HEAP(rstr) && (rstr->flags & RC_FLAG_BYTES) &&
                     roff <= rstr->n;
                rbytes = ok ? rstr->n - roff : 0;
            } else if (ok) {
                const T *base = c;
                uint32_t from = 0;
                if (c->flags & RC_FLAG_SEQ_SLICE) {
                    base = c->k[0];
                    from = (uint32_t)((int64_t)(intptr_t)c->k[1] >> 1);
                    ok = RC_IS_HEAP(base) && !(base->flags & (RC_FLAG_BYTES | RC_FLAG_FWD | RC_FLAG_SEQ)) &&
                         (uint32_t)((int64_t)(intptr_t)c->k[2] >> 1) == rest;
                } else ok = c->n == rest;
                if (ok) {
                    ritems = base->k + from;
                    for (uint32_t k = 0; ok && k < rest; k++) {
                        uint32_t w = rg_char_bytes(ritems[k]);
                        ok = w != 0u;
                        rbytes += w;
                    }
                }
            }
        }
        if (ok && bytes + rbytes <= UINT32_MAX) {
            uint32_t total = (uint32_t)(bytes + rbytes);
            size_t pay = ((size_t)total + 7u) & ~(size_t)7u;
            T *str = rg_alloc_copy(sizeof(TH) + (pay < 8 ? 8 : pay));
            *(TH *)str = (TH){(uint16_t)rc_text_ctor, RC_SPACE_YOUNG, RC_FLAG_BYTES, total};
            uint8_t *dst = (uint8_t *)str->k;
            size_t at = 0;
            cl = x;
            for (uint32_t k = 0; k < cells; k++, cl = cl->k[1]) {
                uint32_t w = (uint32_t)cl->k[0]->n;
                memcpy(dst + at, cl->k[0]->k, w);
                at += w;
            }
            if (rstr && rbytes) memcpy(dst + at, (const uint8_t *)rstr->k + roff, (size_t)rbytes);
            else if (ritems)
                for (uint32_t k = 0; k < rest; k++) {
                    memcpy(dst + at, ritems[k]->k, ritems[k]->n);
                    at += ritems[k]->n;
                }
            T *node = rg_alloc_copy(sizeof(TH) + 3 * sizeof(T *));
            *(TH *)node = (TH){(uint16_t)rc_seq_ctor, RC_SPACE_YOUNG, RC_FLAG_SEQ_STR, 3};
            node->k[0] = str;
            node->k[1] = (T *)(uintptr_t)1u;   /* from its byte 0 */
            node->k[2] = (T *)(uintptr_t)(((uint64_t)n << 1) | 1u);
            /* each cell now the text from its character's byte on */
            T *cell = x;
            size_t off = 0;
            for (uint32_t k = 0; k < cells; k++) {
                T *next = cell->k[1];
                uint32_t w = (uint32_t)cell->k[0]->n;
                if (k == 0) { cell->flags |= RC_FLAG_FWD; cell->k[0] = node; }
                else { cell->flags |= RC_FLAG_FWD | RC_FLAG_SEQ_LAZY; cell->k[0] = node; cell->k[1] = (T *)(uintptr_t)(((uint64_t)off << 1) | 1u); }
                off += w;
                cell = next;
            }
            return node;
        }
    }
    size_t fsz = sizeof(TH) + (size_t)n * sizeof(T *);
    T *f = rg_alloc_copy(fsz);
    *(TH *)f = (TH){(uint16_t)rc_seq_ctor, RC_SPACE_YOUNG, 0, n};
    if (rest && !(RC_IS_HEAP(c) && rg_seq_items(c, f->k + cells, rest))) { rg_used -= fsz; return NULL; }
    T *cell = x;
    for (uint32_t i = 0; i < cells; i++) {
        T *next = cell->k[1];
        f->k[i] = cell->k[0];
        if (i == 0) { cell->flags |= RC_FLAG_FWD; cell->k[0] = f; }
        else { cell->flags |= RC_FLAG_FWD | RC_FLAG_SEQ_LAZY; cell->k[0] = f; cell->k[1] = (T *)(uintptr_t)(((uint64_t)i << 1) | 1u); }
        cell = next;
    }
    return f;
}
/* a cell inside a chain kept flat: the slice of the flat node it stands for (or of the text, from
 * its character's byte on), made once */
static T *rg_lazy_slice(T *x) {
    T *f = x->k[0];
    T *s = rg_alloc_copy(sizeof(TH) + 3 * sizeof(T *));
    if (f->flags & RC_FLAG_SEQ_STR) {
        /* the text's characters from the cell's on (one byte each) */
        *(TH *)s = (TH){(uint16_t)rc_seq_ctor, RC_SPACE_YOUNG, RC_FLAG_SEQ_STR, 3};
        s->k[0] = f->k[0];
        s->k[1] = x->k[1];
    } else {
        *(TH *)s = (TH){(uint16_t)rc_seq_ctor, RC_SPACE_YOUNG, RC_FLAG_SEQ_SLICE, 3};
        s->k[0] = f;
        s->k[1] = x->k[1];
    }
    s->k[2] = x->k[2];
    x->flags = (uint8_t)((x->flags & ~RC_FLAG_SEQ_LAZY) | RC_FLAG_FWD);
    x->k[0] = s;
    return s;
}
static T *rg_copy(T *x) {
    if (!RC_IS_HEAP(x) || x->space != RC_SPACE_YOUNG || !rg_in(x)) return x;
    if (x->flags & RC_FLAG_FWD) return (x->flags & RC_FLAG_SEQ_LAZY) && !(x->flags & RC_FLAG_BYTES) ? rg_lazy_slice(x) : x->k[0];
    if (rc_seq_ctor >= 0 && rg_seq_cons(x)) {
        T *f = rg_flatten(x);
        if (f) return f;
    }
    size_t sz = obj_size(x);
    T *y = (T *)(rg_buf + rg_used);
    rg_used += sz;
    memcpy(y, x, sz);
    x->flags |= RC_FLAG_FWD;
    x->k[0] = y;
    return y;
}

/* the young space from (FIRST, START) to the allocation point: its ranges, and the bytes in them; 0
 * when memory runs out (nothing is collected then) */
static size_t rg_ranges_from(Chunk *first, char *start) {
    young_cur->top = rc_hp;
    rg_nranges = 0;
    size_t used = 0;
    for (Chunk *c = first;; c = c->next) {
        char *lo = c == first ? start : c->start, *hi = c->top;
        if (hi > lo) {
            if (rg_nranges == rg_cap_ranges) {
                size_t cap = rg_cap_ranges ? 2 * rg_cap_ranges : 16;
                RcRange *r = realloc(rg_ranges, cap * sizeof *r);
                if (!r) return 0;
                rg_ranges = r;
                rg_cap_ranges = cap;
            }
            rg_ranges[rg_nranges++] = (RcRange){lo, hi};
            used += (size_t)(hi - lo);
        }
        if (c == young_cur) break;
    }
    return used;
}

/* What ROOTS (N of them, updated) reach of the young space from (FIRST, START), USED bytes in the
 * ranges rg_ranges_from found, copied back to START (in the order they are reached), the rest freed:
 * the young space is put back to START, the survivors after it.  The bytes kept, or -1 when memory
 * runs out (nothing moved). */
static long rg_compact(Chunk *first, char *start, size_t used, T **roots, int n) {
    if (used > rg_cap) {
        size_t cap = rg_cap ? rg_cap : (size_t)64 << 10;
        while (cap < used) cap *= 2;
        free(rg_buf);   /* (empty between compactions: nothing is kept in it) */
        rg_buf = malloc(cap);
        rg_cap = rg_buf ? cap : 0;
        if (!rg_buf) return -1;
    }
    /* the roots' young part, by a Cheney scan of the copies */
    rg_used = 0;
    for (int i = 0; i < n; i++) if (roots[i]) roots[i] = rg_copy(roots[i]);
    for (size_t p = 0; p < rg_used;) {
        T *y = (T *)(rg_buf + p);
        if (!(y->flags & RC_FLAG_BYTES))
            for (uint32_t i = 0; i < y->n; i++) y->k[i] = rg_copy(y->k[i]);
        p += obj_size(y);
    }
    /* the young space back to the beginning, the survivors after it: in what is left of the first
     * chunk when they fit there, else in a chunk of their own right after it (a free one big enough,
     * or a new one); the chunks after that are free, kept up to the retention bound */
    young_cur = first;
    rc_hp = start;
    rc_hlim = first->end;
    rc_stats.young_bytes += used - rg_used;
#ifdef RC_ASAN
    /* what the collection read is free now: poisoned, and the survivors go to a chunk of their own */
    for (size_t i = 0; i < rg_nranges; i++) RC_ASAN_POISON(rg_ranges[i].lo, (size_t)(rg_ranges[i].hi - rg_ranges[i].lo));
    bool fits = false;
#else
    bool fits = (size_t)(first->end - start) >= rg_used;
#endif
    if (!rg_used) return 0;
    if (!fits) {
        first->top = start;
        Chunk *prev = first, *c = first->next, *fit = NULL, *fit_prev = NULL;
#ifndef RC_ASAN
        for (; c; prev = c, c = c->next)
            if ((size_t)(c->end - c->start) >= rg_used) { fit = c; fit_prev = prev; break; }
        if (fit) fit_prev->next = fit->next;
        else fit = chunk_new(rg_used > young_chunk_bytes ? rg_used : young_chunk_bytes);
#else
        (void)prev; (void)c; (void)fit_prev;
        fit = chunk_new(rg_used);
#endif
        fit->next = first->next;
        first->next = fit;
        fit->top = fit->start;
        size_t kept = 0;
        Chunk *last = fit;
        while (last->next && kept + (size_t)(last->next->end - last->next->start) <= young_retain_bytes) {
            last = last->next;
            kept += (size_t)(last->end - last->start);
        }
        chunks_free(last->next);
        last->next = NULL;
        young_cur = fit;
        rc_hp = fit->start;
        rc_hlim = fit->end;
    }
    char *block = (char *)rc_alloc_bytes(rg_used);
    memcpy(block, rg_buf, rg_used);
    ptrdiff_t delta = block - rg_buf;
    for (size_t p = 0; p < rg_used;) {
        T *y = (T *)(block + p);
        if (!(y->flags & RC_FLAG_BYTES))
            for (uint32_t i = 0; i < y->n; i++) {
                char *q = (char *)y->k[i];
                if (RC_IS_HEAP(y->k[i]) && q >= rg_buf && q < rg_buf + rg_used) y->k[i] = (T *)(q + delta);
            }
        p += obj_size(y);
    }
    for (int i = 0; i < n; i++) {
        char *q = (char *)roots[i];
        if (RC_IS_HEAP(roots[i]) && q >= rg_buf && q < rg_buf + rg_used) roots[i] = (T *)(q + delta);
    }
    return (long)rg_used;
}

/* the region's allocation, ROOTS (N of them) what is kept of it (updated) */
static void rg_region_end(const RcRegion *region, T **roots, int n) {
    Chunk *first = region->chunk ? (Chunk *)region->chunk : young_first;
    char *start = region->chunk ? region->hp : young_first->start;
    if (first == young_cur && start == rc_hp) return;   /* nothing allocated */
    size_t used = rg_ranges_from(first, start);
    if (!used) return;
    long kept = rg_compact(first, start, used, roots, n);
    if (kept < 0) return;   /* out of memory: the garbage stays */
    rc_stats.regions_kept++;
    rc_stats.region_kept_bytes += (uint64_t)kept;
    rc_stats.region_freed_bytes += used - (size_t)kept;
}
T *rc_region_end(const RcRegion *region, T *value) {
    /* a stopped run keeps its state in the region; a host's slots or a native store's cells may
     * point into it: the region is left as it is */
    if (value == RC_STOPPED || !young_cur || rc_root_nslots || rc_extra_roots_hook) return value;
    T *roots[1] = {value};
    rg_region_end(region, roots, 1);
    return roots[0];
}
void rc_region_end_roots(const RcRegion *region, T **roots, int n) {
    /* (a judgment whose value is returned as fields reaches no safepoint, so the run never stops in
     * it) */
    if (!young_cur || rc_root_nslots || rc_extra_roots_hook) return;
    rg_region_end(region, roots, n);
}

RC_HEAP_LOCAL RcTailMark rc_tc;
RC_HEAP_LOCAL T *rc_tc_args[RC_TC_ARGS];

void rc_tail_collect(int n) {
    /* no mark (a chain no call began), a host's slots or a native store's cells: nothing is collected */
    if (!rc_tc.mark || !young_cur || rc_root_nslots || rc_extra_roots_hook) {
        rc_tc.check = rc_hp;
        rc_tc.left = SIZE_MAX / 4;
        return;
    }
    /* the mark's chunk: the young chunks in order up to the current one */
    Chunk *first = NULL;
    young_cur->top = rc_hp;
    for (Chunk *c = young_first; c; c = c->next) {
        if (rc_tc.mark >= c->start && rc_tc.mark <= c->top) { first = c; break; }
        if (c == young_cur) break;
    }
    if (!first) { rc_tc.check = rc_hp; rc_tc.left = SIZE_MAX / 4; return; }
    size_t used = rg_ranges_from(first, rc_tc.mark);
    if (used < rc_tc.due) {   /* not yet: the next check when the rest is due */
        rc_tc.check = rc_hp;
        rc_tc.left = rc_tc.due - used;
        return;
    }
    long kept = rg_compact(first, rc_tc.mark, used, rc_tc_args, n);
    if (kept < 0) { rc_tc.check = rc_hp; rc_tc.left = rc_tc.due; return; }
    rc_stats.tail_collections++;
    rc_stats.tail_kept_bytes += (uint64_t)kept;
    rc_stats.tail_freed_bytes += used - (size_t)kept;
    size_t again = (size_t)kept > RC_TC_FIRST ? (size_t)kept : RC_TC_FIRST;
    rc_tc.due = (size_t)kept + again;
    rc_tc.check = rc_hp;
    rc_tc.left = again;
}

/* ------------------------------------------------------------- pending wrappers */
RC_HEAP_LOCAL RcPend *rc_pend;
RC_HEAP_LOCAL size_t rc_pend_depth, rc_pend_cap;
void rc_pend_grow(void) {
    size_t n = rc_pend_cap ? 2 * rc_pend_cap : 1024;
    RcPend *p = realloc(rc_pend, n * sizeof *p);
    if (!p) { fputs("rc: out of memory (pending wrappers)\n", stderr); exit(3); }
    rc_pend = p;
    rc_pend_cap = n;
}
/* the frames above mark applied to v, the newest first: each a call of its wrapper (rc_call, which
 * applies whatever that call leaves pending); after a failure the rest are dropped */
T *rc_pend_apply(size_t mark, T *v) {
    while (rc_pend_depth > mark) {
        RcPend f = rc_pend[--rc_pend_depth];
        if (!v) continue;
        f.a[f.k] = v;
        v = rc_call(f.w, f.a);
    }
    return v;
}

/* constants made by rc_make_static: their children are roots of a native store too, and so is a
 * constant that is itself a value of a native store (a foreign value: an interned node) */
static T **statics; static size_t nstatics, capstatics;
static T **static_vals; static size_t nstatic_vals, capstatic_vals;
void rc_free_statics(void) {
    for (size_t s = 0; s < nstatics; s++) free(statics[s]);
    nstatics = 0;
    nstatic_vals = 0;
}

void rc_walk_live(int nroots, void (*fn)(T *child, void *ctx), void *ctx) {
    for (int i = 0; i < nroots; i++) fn(rc_roots[i], ctx);
    for (Chunk *c = old_first; c; c = c->next) {
        char *p = c->start, *lim = c == old_cur ? old_hp : c->top;
        while (p < lim) {
            T *y = (T *)p;
            if (!(y->flags & RC_FLAG_BYTES))
                for (uint32_t i = 0; i < y->n; i++) fn(y->k[i], ctx);
            p += obj_size(y);
        }
    }
    for (size_t s = 0; s < nstatics; s++) {
        T *y = statics[s];
        if (!(y->flags & RC_FLAG_BYTES))
            for (uint32_t i = 0; i < y->n; i++) fn(y->k[i], ctx);
    }
    for (size_t s = 0; s < nstatic_vals; s++) fn(static_vals[s], ctx);
    for (size_t f = 0; f < rc_pend_depth; f++)
        for (uint8_t i = 0; i < rc_pend[f].n; i++) if (i != rc_pend[f].k) fn(rc_pend[f].a[i], ctx);
    for (size_t i = 0; i < rc_root_nslots; i++) fn(rc_root_slots[i], ctx);
}

void rc_runtime_reset(void) {
    rc_memo_rec_depth = 0;
    rc_memo_rec_work = 0;
    if (__builtin_expect(!rc_pend_depth && !old_first && young_first && young_cur == young_first && !young_first->next, 1)) {
        uint64_t used = (uint64_t)(rc_hp - young_first->start);
        rc_stats.young_bytes += used;
        if (used > rc_stats.young_peak) rc_stats.young_peak = used;
        rc_hp = young_first->start;
        return;
    }
    if (!rc_pend_depth && !old_first && !young_first)
        return;
    rc_pend_depth = 0;   /* a stopped run may leave frames */
    rc_tc = (RcTailMark){0};
    uint64_t used = rc_young_in_use();
    rc_stats.young_bytes += used;
    if (used > rc_stats.young_peak) rc_stats.young_peak = used;
    if (young_first) young_rewind();
    chunks_free(old_first);
    old_first = old_cur = NULL;
    old_hp = NULL;
    old_bytes_in_use = 0;
    old_live_after_major = 0;
    major_threshold = (uint64_t)64 << 20;
}

/* ----------------------------------------------------------------------- trace */
RC_HEAP_LOCAL RcWatch rc_watch;
#ifdef RC_THREAD_HEAP
uint32_t rc_watching;
static RC_HEAP_LOCAL bool rc_watch_counted;
void rc_watch_sync(void) {
    bool on = rc_watch.any != 0u;
    if (on == rc_watch_counted) return;
    rc_watch_counted = on;
    if (on) __atomic_add_fetch(&rc_watching, 1u, __ATOMIC_RELAXED);
    else __atomic_sub_fetch(&rc_watching, 1u, __ATOMIC_RELAXED);
}
#endif
RC_HEAP_LOCAL uint16_t *rc_trace_buf;
RC_HEAP_LOCAL size_t rc_trace_len, rc_trace_cap;
static RC_HEAP_LOCAL RcTraceSink trace_sink;
static RC_HEAP_LOCAL void *trace_ctx;

void rc_trace_set_sink(RcTraceSink sink, void *ctx) { trace_sink = sink; trace_ctx = ctx; }
RC_HEAP_LOCAL int rc_trace_hold;
bool (*rc_relation_hook)(int rel, int n, T *const *args);
void rc_trace_flush(void) {
    if (rc_trace_hold) {
        /* a trial is open: its events may still be dropped, so the buffer grows instead */
        size_t cap = 2 * rc_trace_cap;
        uint16_t *b = realloc(rc_trace_buf, cap * sizeof(uint16_t));
        if (!b) { fputs("rc: out of memory (trace)\n", stderr); exit(3); }
        rc_trace_buf = b; rc_trace_cap = cap;
        return;
    }
    if (trace_sink) trace_sink(rc_trace_buf, rc_trace_len, trace_ctx);
    rc_stats.trace_events += rc_trace_len;
    rc_stats.trace_flushes++;
    rc_trace_len = 0;
}
__attribute__((noinline)) void rc_trace_push(uint16_t e) {
    if (rc_trace_len == rc_trace_cap) rc_trace_flush();
    rc_trace_buf[rc_trace_len++] = e;
}
void rc_trace_start(size_t buffer_events) {
    if (rc_trace_cap != buffer_events) {
        free(rc_trace_buf);
        rc_trace_buf = malloc(buffer_events * sizeof(uint16_t));
        if (!rc_trace_buf) { fputs("rc: out of memory (trace)\n", stderr); exit(3); }
        rc_trace_cap = buffer_events;
    }
    rc_trace_len = 0;
    rc_trace_hold = 0;
    rc_trace_on = 1;
    rc_watch_sync();
}
void rc_trace_stop(void) {
    if (rc_trace_on && rc_trace_len) rc_trace_flush();
    rc_trace_on = 0;
    rc_watch_sync();
}

/* ------------------------------------------------------------------ promises */
RC_HEAP_LOCAL T *(*rc_promise_hook)(uint64_t id);
T *rc_promise_force(T *x) {
    if (!rc_promise_hook) rc_refinement_fail("a promise read with no host to keep it");
    T *v = rc_promise_hook(RC_PROMISE_ID(x));
    if (!v || RC_IS_PROMISE(v)) rc_refinement_fail("a promise the host does not keep");
    return v;
}

/* ------------------------------------------------------------- term equality */
bool rc_term_equal(const T *a, const T *b) {
    size_t cap = 256, sp = 0;
    const T **st = malloc(2 * cap * sizeof(T *));
    if (!st) { fputs("rc: out of memory\n", stderr); exit(3); }
    st[sp++] = a; st[sp++] = b;
    bool eq = true;
    while (sp && eq) {
        const T *y = st[--sp], *x = st[--sp];
        if (x == y) continue;
        /* a promise is the term it promises */
        if (RC_IS_PROMISE(x) || RC_IS_PROMISE(y)) {
            x = rc_promised((T *)x); y = rc_promised((T *)y);
            if (x == y) continue;
        }
        /* distinct immediates, or distinct foreign values (their stores intern: different objects are
         * different values) */
        if (!RC_IS_HEAP(x) || !RC_IS_HEAP(y)) { eq = false; break; }
        if ((x->flags & RC_FLAG_BYTES) != (y->flags & RC_FLAG_BYTES) || x->n != y->n) { eq = false; break; }
        if (x->flags & RC_FLAG_BYTES) { if (x->tag != y->tag || memcmp(x->k, y->k, x->n)) eq = false; continue; }
        if (x->tag != y->tag) { eq = false; break; }
        for (uint32_t i = 0; i < x->n; i++) {
            if (sp + 2 > 2 * cap) { cap *= 2; st = realloc(st, 2 * cap * sizeof(T *)); if (!st) { fputs("rc: out of memory\n", stderr); exit(3); } }
            st[sp++] = x->k[i]; st[sp++] = y->k[i];
        }
    }
    free(st);
    return eq;
}

/* ------------------------------------------------------------------ constants */
T *rc_make_static(T *x) {
    if (RC_IS_FOREIGN(x)) {
        if (nstatic_vals == capstatic_vals) {
            capstatic_vals = capstatic_vals ? 2 * capstatic_vals : 64;
            static_vals = realloc(static_vals, capstatic_vals * sizeof(T *));
            if (!static_vals) { fputs("rc: out of memory (constant)\n", stderr); exit(3); }
        }
        static_vals[nstatic_vals++] = x;
        return x;
    }
    if (!RC_IS_HEAP(x) || x->space == RC_SPACE_STATIC) return x;
    size_t sz = obj_size(x);
    T *y = malloc(sz);
    if (!y) { fputs("rc: out of memory (constant)\n", stderr); exit(3); }
    memcpy(y, x, sz);
    y->space = RC_SPACE_STATIC;
    y->flags &= (uint8_t)~RC_FLAG_FWD;
    if (!(y->flags & RC_FLAG_BYTES))
        for (uint32_t i = 0; i < y->n; i++) y->k[i] = rc_make_static(y->k[i]);
    if (nstatics == capstatics) {
        capstatics = capstatics ? 2 * capstatics : 64;
        statics = realloc(statics, capstatics * sizeof(T *));
        if (!statics) { fputs("rc: out of memory (constant)\n", stderr); exit(3); }
    }
    statics[nstatics++] = y;
    return y;
}

/* bytes allocated in the young space since the statistics were cleared, including what no
 * safepoint has collected yet */
uint64_t rc_alloc_total(void) { return rc_stats.young_bytes + rc_young_in_use(); }
