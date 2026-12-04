/* rc_rt.h - runtime of procedures compiled from rule modules by rulec.
 *
 * Terms are the module's constructor data.  A heap term is a header (constructor id, space, flags,
 * number of children) followed by its children; a nullary constructor is one static header per
 * constructor.  A value whose low bit is set is an immediate: the generated code reads it only
 * through the view of a sort that the compiler was told is represented natively (rc_rep.h: the record
 * cursor, native naturals).  Byte strings on the heap are objects whose payload is bytes.
 *
 * Memory: allocation is a bump pointer into the young space.  At a safepoint (the entry of the
 * fold over the records, where the only live terms are the procedure's arguments) the young terms
 * reachable from those arguments are copied to the old space and the young space is reset; the old
 * space is copied when it has doubled since its last copy.  Terms are immutable and a term is
 * always younger than its children, so no old term points to a young one.
 *
 * Trace: when on, one 16-bit event per rule application (the rule's id, in pre-order of the
 * derivation), per native operation, per failure and per record; no trace is ever copied.
 */
#ifndef RC_RT_H
#define RC_RT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "rc_rep.h"
/* The heap's state is one per process, or one per thread where the instance defines RC_THREAD_HEAP
 * (several threads each running a compiled module's procedures, as a reader does on worker
 * threads); a host that keeps several runs alive saves and loads each one's heap (rc_heap_swap). */
#ifdef RC_THREAD_HEAP
#define RC_HEAP_LOCAL _Thread_local
#else
#define RC_HEAP_LOCAL
#endif

typedef struct T { uint16_t tag; uint8_t space; uint8_t flags; uint32_t n; struct T *k[]; } T;
typedef struct { uint16_t tag; uint8_t space; uint8_t flags; uint32_t n; } TH;

enum { RC_SPACE_STATIC = 0, RC_SPACE_YOUNG = 1, RC_SPACE_OLD0 = 2, RC_SPACE_OLD1 = 3 };
#define RC_FLAG_FWD 1u
#define RC_FLAG_BYTES 2u

/* Sequence nodes (the atoms representation's expressions, rc_atoms.h): a flat node holds its elements
 * as its children; a slice (RC_FLAG_SEQ_SLICE) k[1] .. k[1] + k[2] of the flat node k[0]; a cons cell
 * (RC_FLAG_SEQ_CONS) k[0] before the k[2] - 1 elements of the sequence k[1]; a text (RC_FLAG_SEQ_STR)
 * the k[2] code points of the string k[0] from its byte k[1] (the numbers immediates). */
#define RC_FLAG_SEQ_SLICE 32u
#define RC_FLAG_SEQ_CONS 64u
#define RC_FLAG_SEQ_STR 128u
#define RC_FLAG_SEQ (RC_FLAG_SEQ_SLICE | RC_FLAG_SEQ_CONS | RC_FLAG_SEQ_STR)

#define RC_IS_IMM(x) ((((uintptr_t)(x)) & 1u) != 0)
#define RC_IMM_VAL(x) ((uint64_t)(((uintptr_t)(x)) >> 1))
#define RC_IMM(v) ((T *)((((uintptr_t)(v)) << 1) | 1u))
/* A foreign value: a pointer to an object of a native store that a sort is represented by (for
 * example interned terms of a native kernel), tagged in its low bits (2, 4 or 6; the object is
 * 8-byte aligned).  The collector never moves or scans it; the native store keeps it alive (see
 * rc_foreign_hook).  Two foreign values are equal exactly when they are the same pointer, which a
 * representation may use only where its store interns (equal structure gives the same object). */
#define RC_IS_FOREIGN(x) ((((uintptr_t)(x)) & 7u) != 0 && (((uintptr_t)(x)) & 1u) == 0)
#define RC_IS_HEAP(x) ((x) && (((uintptr_t)(x)) & 7u) == 0)
#define RC_FOREIGN_TAG(x) ((unsigned)(((uintptr_t)(x)) & 7u))
#define RC_FOREIGN_PTR(x) ((void *)(((uintptr_t)(x)) & ~(uintptr_t)7u))
#define RC_FOREIGN(p, tag) ((T *)(((uintptr_t)(p)) | (uintptr_t)(tag)))
/* Host-backed interned values (tag 4): a pointer or packed ID owned by a kernel host's native
 * hash-consed store, read and built directly by per-sort host views (RC_HOST_VIEW_<Sort>). */
#define RC_HOST_TAG 4u
#define RC_IS_HOST(x) ((((uintptr_t)(x)) & 7u) == RC_HOST_TAG)
#define RC_HOST_VAL(p) RC_FOREIGN((p), RC_HOST_TAG)
#define RC_HOST_PTR(x) RC_FOREIGN_PTR(x)

#if defined(__GNUC__) || defined(__clang__)
#define RC_HOT_INLINE static inline __attribute__((always_inline))
#define RC_COLD __attribute__((cold))
#else
#define RC_HOT_INLINE static inline
#define RC_COLD
#endif
#ifdef __OPTIMIZE_SIZE__
#define RC_MK_INLINE static inline
#else
#define RC_MK_INLINE RC_HOT_INLINE
#endif

/* ---------------------------------------------------------------- allocation */
/* Under AddressSanitizer, what a region end or a collection at a tail call frees is poisoned (its
 * survivors go to fresh memory), and allocation unpoisons what it hands out: a reference a collection
 * did not root faults where it is read.  Without the sanitizer nothing of this is compiled. */
#if defined(__SANITIZE_ADDRESS__)
#define RC_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define RC_ASAN 1
#endif
#endif
#ifdef RC_ASAN
#include <sanitizer/asan_interface.h>
#define RC_ASAN_UNPOISON(p, n) ASAN_UNPOISON_MEMORY_REGION((p), (n))
#define RC_ASAN_POISON(p, n) ASAN_POISON_MEMORY_REGION((p), (n))
#else
#define RC_ASAN_UNPOISON(p, n) ((void)0)
#define RC_ASAN_POISON(p, n) ((void)0)
#endif
extern RC_HEAP_LOCAL char *rc_hp, *rc_hlim;
RC_COLD T *rc_alloc_slow(size_t bytes);
#ifdef RC_PROFILE
extern uint64_t rc_prof_objects;
#define RC_PROF_OBJ() (rc_prof_objects++)
#else
#define RC_PROF_OBJ() ((void)0)
#endif

RC_MK_INLINE T *rc_alloc_bytes(size_t b) {
    char *p = rc_hp;
    if (__builtin_expect((size_t)(rc_hlim - p) < b, 0)) return rc_alloc_slow(b);
    rc_hp = p + b;
    RC_ASAN_UNPOISON(p, b);
    return (T *)p;
}
/* a term of N children takes room for one at least: a collector's forwarding pointer goes there */
RC_MK_INLINE T *rc_mk(uint16_t c, uint32_t n) {
    T *t = rc_alloc_bytes(sizeof(TH) + (size_t)(n ? n : 1u) * sizeof(T *));
    *(TH *)t = (TH){ c, RC_SPACE_YOUNG, 0, n };
    RC_PROF_OBJ();
    return t;
}
RC_MK_INLINE T *rc_mk1(uint16_t c, T *a) { T *t = rc_mk(c, 1); t->k[0] = a; return t; }
RC_MK_INLINE T *rc_mk2(uint16_t c, T *a, T *b) { T *t = rc_mk(c, 2); t->k[0] = a; t->k[1] = b; return t; }
static inline T *rc_mk3(uint16_t c, T *a, T *b, T *d) { T *t = rc_mk(c, 3); t->k[0] = a; t->k[1] = b; t->k[2] = d; return t; }
static inline T *rc_mk4(uint16_t c, T *a, T *b, T *d, T *e) { T *t = rc_mk(c, 4); t->k[0] = a; t->k[1] = b; t->k[2] = d; t->k[3] = e; return t; }
static inline T *rc_mk5(uint16_t c, T *a, T *b, T *d, T *e, T *f) { T *t = rc_mk(c, 5); t->k[0] = a; t->k[1] = b; t->k[2] = d; t->k[3] = e; t->k[4] = f; return t; }
static inline T *rc_mk6(uint16_t c, T *a, T *b, T *d, T *e, T *f, T *g) { T *t = rc_mk(c, 6); t->k[0] = a; t->k[1] = b; t->k[2] = d; t->k[3] = e; t->k[4] = f; t->k[5] = g; return t; }
static inline T *rc_mk7(uint16_t c, T *a, T *b, T *d, T *e, T *f, T *g, T *h) { T *t = rc_mk(c, 7); t->k[0] = a; t->k[1] = b; t->k[2] = d; t->k[3] = e; t->k[4] = f; t->k[5] = g; t->k[6] = h; return t; }
static inline T *rc_mk8(uint16_t c, T *a, T *b, T *d, T *e, T *f, T *g, T *h, T *i) { T *t = rc_mk(c, 8); t->k[0] = a; t->k[1] = b; t->k[2] = d; t->k[3] = e; t->k[4] = f; t->k[5] = g; t->k[6] = h; t->k[7] = i; return t; }
static inline T *rc_mk9(uint16_t c, T *k0, T *k1, T *k2, T *k3, T *k4, T *k5, T *k6, T *k7, T *k8) { T *t = rc_mk(c, 9); t->k[0]=k0; t->k[1]=k1; t->k[2]=k2; t->k[3]=k3; t->k[4]=k4; t->k[5]=k5; t->k[6]=k6; t->k[7]=k7; t->k[8]=k8; return t; }
static inline T *rc_mk10(uint16_t c, T *k0, T *k1, T *k2, T *k3, T *k4, T *k5, T *k6, T *k7, T *k8, T *k9) { T *t = rc_mk(c, 10); t->k[0]=k0; t->k[1]=k1; t->k[2]=k2; t->k[3]=k3; t->k[4]=k4; t->k[5]=k5; t->k[6]=k6; t->k[7]=k7; t->k[8]=k8; t->k[9]=k9; return t; }
static inline T *rc_mk11(uint16_t c, T *k0, T *k1, T *k2, T *k3, T *k4, T *k5, T *k6, T *k7, T *k8, T *k9, T *k10) { T *t = rc_mk(c, 11); t->k[0]=k0; t->k[1]=k1; t->k[2]=k2; t->k[3]=k3; t->k[4]=k4; t->k[5]=k5; t->k[6]=k6; t->k[7]=k7; t->k[8]=k8; t->k[9]=k9; t->k[10]=k10; return t; }
static inline T *rc_mk12(uint16_t c, T *k0, T *k1, T *k2, T *k3, T *k4, T *k5, T *k6, T *k7, T *k8, T *k9, T *k10, T *k11) { T *t = rc_mk(c, 12); t->k[0]=k0; t->k[1]=k1; t->k[2]=k2; t->k[3]=k3; t->k[4]=k4; t->k[5]=k5; t->k[6]=k6; t->k[7]=k7; t->k[8]=k8; t->k[9]=k9; t->k[10]=k10; t->k[11]=k11; return t; }
static inline T *rc_mk13(uint16_t c, T *k0, T *k1, T *k2, T *k3, T *k4, T *k5, T *k6, T *k7, T *k8, T *k9, T *k10, T *k11, T *k12) { T *t = rc_mk(c, 13); t->k[0]=k0; t->k[1]=k1; t->k[2]=k2; t->k[3]=k3; t->k[4]=k4; t->k[5]=k5; t->k[6]=k6; t->k[7]=k7; t->k[8]=k8; t->k[9]=k9; t->k[10]=k10; t->k[11]=k11; t->k[12]=k12; return t; }
static inline T *rc_mk14(uint16_t c, T *k0, T *k1, T *k2, T *k3, T *k4, T *k5, T *k6, T *k7, T *k8, T *k9, T *k10, T *k11, T *k12, T *k13) { T *t = rc_mk(c, 14); t->k[0]=k0; t->k[1]=k1; t->k[2]=k2; t->k[3]=k3; t->k[4]=k4; t->k[5]=k5; t->k[6]=k6; t->k[7]=k7; t->k[8]=k8; t->k[9]=k9; t->k[10]=k10; t->k[11]=k11; t->k[12]=k12; t->k[13]=k13; return t; }
static inline T *rc_mk15(uint16_t c, T *k0, T *k1, T *k2, T *k3, T *k4, T *k5, T *k6, T *k7, T *k8, T *k9, T *k10, T *k11, T *k12, T *k13, T *k14) { T *t = rc_mk(c, 15); t->k[0]=k0; t->k[1]=k1; t->k[2]=k2; t->k[3]=k3; t->k[4]=k4; t->k[5]=k5; t->k[6]=k6; t->k[7]=k7; t->k[8]=k8; t->k[9]=k9; t->k[10]=k10; t->k[11]=k11; t->k[12]=k12; t->k[13]=k13; t->k[14]=k14; return t; }
static inline T *rc_mk16(uint16_t c, T *k0, T *k1, T *k2, T *k3, T *k4, T *k5, T *k6, T *k7, T *k8, T *k9, T *k10, T *k11, T *k12, T *k13, T *k14, T *k15) { T *t = rc_mk(c, 16); t->k[0]=k0; t->k[1]=k1; t->k[2]=k2; t->k[3]=k3; t->k[4]=k4; t->k[5]=k5; t->k[6]=k6; t->k[7]=k7; t->k[8]=k8; t->k[9]=k9; t->k[10]=k10; t->k[11]=k11; t->k[12]=k12; t->k[13]=k13; t->k[14]=k14; t->k[15]=k15; return t; }
/* any arity, the children in an array */
static inline T *rc_mkv(uint16_t c, uint32_t n, T *const *k) { T *t = rc_mk(c, n); if (n && k) memcpy(t->k, k, (size_t)n * sizeof(T *)); return t; }

/* symbolic representation (the default for every sort) */
extern const TH rc_nul[];
/* constructor c's static nullary term rc_nul[c] is its header (c, the static space, no flags, no children):
 * RC_NULS_<n>(c) are the n of them from c, for the generated table */
#define RC_NULS_1(c) {(uint16_t)(c), RC_SPACE_STATIC, 0, 0}
#define RC_NULS_4(c) RC_NULS_1(c), RC_NULS_1((c) + 1), RC_NULS_1((c) + 2), RC_NULS_1((c) + 3)
#define RC_NULS_16(c) RC_NULS_4(c), RC_NULS_4((c) + 4), RC_NULS_4((c) + 8), RC_NULS_4((c) + 12)
#define RC_NULS_64(c) RC_NULS_16(c), RC_NULS_16((c) + 16), RC_NULS_16((c) + 32), RC_NULS_16((c) + 48)
#define RC_NULS_256(c) RC_NULS_64(c), RC_NULS_64((c) + 64), RC_NULS_64((c) + 128), RC_NULS_64((c) + 192)
#define RC_NULS_1024(c) RC_NULS_256(c), RC_NULS_256((c) + 256), RC_NULS_256((c) + 512), RC_NULS_256((c) + 768)
#define RC_NULS_4096(c) RC_NULS_1024(c), RC_NULS_1024((c) + 1024), RC_NULS_1024((c) + 2048), RC_NULS_1024((c) + 3072)
#define RC_TAG_symbolic(x) ((x)->tag)
#define RC_KID_symbolic(x, i) ((x)->k[(i)])
#define RC_NUL_symbolic(c) ((T *)&rc_nul[(c)])
#define RC_MK1_symbolic(c, a) rc_mk1((c), (a))
#define RC_MK2_symbolic(c, a, b) rc_mk2((c), (a), (b))
#define RC_MK3_symbolic(c, a, b, d) rc_mk3((c), (a), (b), (d))
#define RC_MK4_symbolic(c, a, b, d, e) rc_mk4((c), (a), (b), (d), (e))
#define RC_MK5_symbolic(c, a, b, d, e, f) rc_mk5((c), (a), (b), (d), (e), (f))
#define RC_MK6_symbolic(c, a, b, d, e, f, g) rc_mk6((c), (a), (b), (d), (e), (f), (g))
#define RC_MK7_symbolic(c, a, b, d, e, f, g, h) rc_mk7((c), (a), (b), (d), (e), (f), (g), (h))
#define RC_MK8_symbolic(c, a, b, d, e, f, g, h, i) rc_mk8((c), (a), (b), (d), (e), (f), (g), (h), (i))
#define RC_MK9_symbolic(c, k0, k1, k2, k3, k4, k5, k6, k7, k8) rc_mk9((c), (k0), (k1), (k2), (k3), (k4), (k5), (k6), (k7), (k8))
#define RC_MK10_symbolic(c, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9) rc_mk10((c), (k0), (k1), (k2), (k3), (k4), (k5), (k6), (k7), (k8), (k9))
#define RC_MK11_symbolic(c, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10) rc_mk11((c), (k0), (k1), (k2), (k3), (k4), (k5), (k6), (k7), (k8), (k9), (k10))
#define RC_MK12_symbolic(c, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11) rc_mk12((c), (k0), (k1), (k2), (k3), (k4), (k5), (k6), (k7), (k8), (k9), (k10), (k11))
#define RC_MK13_symbolic(c, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12) rc_mk13((c), (k0), (k1), (k2), (k3), (k4), (k5), (k6), (k7), (k8), (k9), (k10), (k11), (k12))
#define RC_MK14_symbolic(c, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13) rc_mk14((c), (k0), (k1), (k2), (k3), (k4), (k5), (k6), (k7), (k8), (k9), (k10), (k11), (k12), (k13))
#define RC_MK15_symbolic(c, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14) rc_mk15((c), (k0), (k1), (k2), (k3), (k4), (k5), (k6), (k7), (k8), (k9), (k10), (k11), (k12), (k13), (k14))
#define RC_MK16_symbolic(c, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15) rc_mk16((c), (k0), (k1), (k2), (k3), (k4), (k5), (k6), (k7), (k8), (k9), (k10), (k11), (k12), (k13), (k14), (k15))
#define RC_MKV_symbolic(c, n, k) rc_mkv((c), (n), (k))

/* byte strings on the heap (the atoms representation's strings, symbols and wide integers, told
 * apart by their tags): flags RC_FLAG_BYTES, n = length, payload = bytes */
T *rc_bytes_new(const uint8_t *b, size_t n);
static inline const uint8_t *rc_bytes(const T *x) { return (const uint8_t *)x->k; }
extern TH rc_empty_bytes;

/* Promised values, for a sort declared (rep SORT promise): a value is a symbolic term, or a promise, a
 * foreign value (tag 6) holding a number the host gave it.  Reading a promise (its constructor or a
 * child) forces it: rc_promise_hook(number) gives the term, never a promise, and the same module data
 * each time it is asked (the host may build it anew).  A promise holds no term of the spaces, so the
 * collector leaves it as it is; only a host that makes promises sets the hook. */
#define RC_PROMISE_TAG 6u
#define RC_IS_PROMISE(x) ((((uintptr_t)(x)) & 7u) == RC_PROMISE_TAG)
#define RC_PROMISE(id) ((T *)((((uintptr_t)(id)) << 3) | RC_PROMISE_TAG))
#define RC_PROMISE_ID(x) ((uint64_t)(((uintptr_t)(x)) >> 3))
extern RC_HEAP_LOCAL T *(*rc_promise_hook)(uint64_t id);
T *rc_promise_force(T *x);
static inline T *rc_promised(T *x) { return RC_IS_PROMISE(x) ? rc_promise_force(x) : x; }
#define RC_TAG_promise(x) (rc_promised(x)->tag)
#define RC_KID_promise(x, i) (rc_promised(x)->k[(i)])
#define RC_NUL_promise(c) RC_NUL_symbolic(c)
#define RC_MK1_promise RC_MK1_symbolic
#define RC_MK2_promise RC_MK2_symbolic
#define RC_MK3_promise RC_MK3_symbolic
#define RC_MK4_promise RC_MK4_symbolic
#define RC_MK5_promise RC_MK5_symbolic
#define RC_MK6_promise RC_MK6_symbolic
#define RC_MK7_promise RC_MK7_symbolic
#define RC_MK8_promise RC_MK8_symbolic
#define RC_MK9_promise RC_MK9_symbolic
#define RC_MK10_promise RC_MK10_symbolic
#define RC_MK11_promise RC_MK11_symbolic
#define RC_MK12_promise RC_MK12_symbolic
#define RC_MK13_promise RC_MK13_symbolic
#define RC_MK14_promise RC_MK14_symbolic
#define RC_MK15_promise RC_MK15_symbolic
#define RC_MK16_promise RC_MK16_symbolic
#define RC_MKV_promise RC_MKV_symbolic

/* ------------------------------------------------------------------ failures */
#ifdef RC_COUNT
extern RC_HEAP_LOCAL uint64_t *rc_fail_count;
#define RC_COUNT_FAIL(j) (rc_fail_count[(j)]++)
#else
#define RC_COUNT_FAIL(j) ((void)0)
#endif

/* ---------------------------------------------------------------------- trace */
enum { RC_EV_CONST = 0xE000u, RC_EV_MEMO = 0xE800u, RC_EV_NATIVE = 0xF000u, RC_EV_LAW = 0xF800u, RC_EV_NO_ROW = 0xFFFCu, RC_EV_NO_RULE = 0xFFFDu, RC_EV_TARGET = 0xFFFEu, RC_EV_RECORD = 0xFFFFu };
/* A run's instrumentation is one word, rc_watch: its byte trace while a trace is on (rc_trace_on), its
 * budget byte while accounting, a raw limit or an interrupt hook is active.  A rule
 * tests the word once (RC_RULE), an event the trace's byte, and the work is out of line
 * (rc_rule_watched, rc_trace_push).  Like the heap, the trace and the budget are one per thread where
 * the instance defines RC_THREAD_HEAP; there a rule tests a word of the process instead, rc_watching,
 * how many of the instance's threads have their word on (rc_watch_sync counts a thread in and out when
 * its word changes): one load without the thread's base, and rc_rule_watched does for the thread
 * what its own word says, nothing while it is off.  A thread reads the count after its own changes
 * (they are sequenced before its rules), so a thread that watches always calls; another thread's
 * change is seen at its next load or later, which changes no thread's charges or events.  The count is
 * changed and read with relaxed atomic operations.  Both
 * tests are branches taken seldom (RC_SELDOM): the work's call sits apart from the rule's code, with
 * no alignment of its own. */
typedef union { uint32_t any; struct { uint8_t trace, budget; } on; } RcWatch;
extern RC_HEAP_LOCAL RcWatch rc_watch;
#define rc_trace_on (rc_watch.on.trace)
#define RC_SELDOM(c) __builtin_expect_with_probability((c), 1, 0.0001)
#ifdef RC_THREAD_HEAP
extern uint32_t rc_watching;
void rc_watch_sync(void);
#define RC_WATCHING() (__atomic_load_n(&rc_watching, __ATOMIC_RELAXED) != 0u)
#else
#define rc_watch_sync() ((void)0)
#define RC_WATCHING() (rc_watch.any != 0u)
#endif
/* whether this thread's trace is on, for an event's test */
#define RC_TRACE_ON() RC_SELDOM(rc_trace_on != 0)
extern RC_HEAP_LOCAL uint16_t *rc_trace_buf;
extern RC_HEAP_LOCAL size_t rc_trace_len, rc_trace_cap;
void rc_trace_flush(void);
/* an event of the trace (a trace is on) */
__attribute__((noinline)) void rc_trace_push(uint16_t e);
#ifdef RC_COUNT
extern RC_HEAP_LOCAL uint64_t *rc_rule_count;
#define RC_COUNT_RULE(r) (rc_rule_count[(r)]++)
#else
#define RC_COUNT_RULE(r) ((void)0)
#endif
/* Optional generic rule-step budget.  When active, rule r adds
 * rc_budget.weight ? rc_budget.weight[r] : 1 to *rc_budget.used; reaching rc_budget.limit (when > 0)
 * or rc_budget.raw_limit raw rules (when > 0) calls rc_refinement_fail("budget exhausted"), and
 * interrupt_hook is polled every 1024 rules.  It is set only by rc_budget_set. */
typedef struct {
    uint64_t *used;
    uint64_t limit;
    const uint8_t *weight;
    uint64_t raw;
    uint64_t raw_limit;
    bool (*interrupt_hook)(void);
} RcBudget;
extern RC_HEAP_LOCAL RcBudget rc_budget;
extern RC_HEAP_LOCAL uint32_t rc_memo_rec_depth, rc_memo_rec_work;
_Noreturn void rc_refinement_fail(const char *what);
_Noreturn void rc_budget_fail_exhausted(void);
void rc_budget_poll_slow(uint64_t raw);
/* A host may install an interrupt or a raw-rule limit without a work counter. */
static inline void rc_budget_set(RcBudget b) {
    rc_budget = b;
    rc_watch.on.budget = b.used != NULL || b.raw_limit != 0 || b.interrupt_hook != NULL;
    rc_watch_sync();
}
/* rule r's instrumentation while the word is on: the budget charged (as above), then the trace's event */
__attribute__((noinline)) void rc_rule_watched(uint16_t r);
#define RC_RULE(r) do { RC_COUNT_RULE(r); if (RC_SELDOM(RC_WATCHING())) rc_rule_watched((uint16_t)(r)); } while (0)
static inline T *rc_no_rule(int j) { (void)j; RC_COUNT_FAIL(j); if (RC_TRACE_ON()) rc_trace_push(RC_EV_NO_RULE); return (T *)0; }
static inline T *rc_fail_target(int j) { (void)j; RC_COUNT_FAIL(j); if (RC_TRACE_ON()) rc_trace_push(RC_EV_TARGET); return (T *)0; }
static inline T *rc_no_row(int j) { (void)j; RC_COUNT_FAIL(j); if (RC_TRACE_ON()) rc_trace_push(RC_EV_NO_ROW); return (T *)0; }
/* a trial leaf (several pairwise exclusive candidate rules): the rule event is reserved at the start
 * and filled with the rule that applied; while a trial is open the buffer is not flushed (it grows),
 * so the events of a candidate that failed can be dropped */
extern RC_HEAP_LOCAL int rc_trace_hold;
static inline size_t rc_trial_begin(void) { rc_trace_hold++; size_t m = rc_trace_len; rc_trace_push(0); return m; }
static inline void rc_trial_end(size_t m, int rule) { rc_trace_buf[m] = (uint16_t)rule; rc_trace_hold--; }
/* Pending wrappers (tail recursion modulo a wrapper).  A rule whose last two steps are t := J(...)
 * and then the tail call W(..., t, ...) with t nowhere else, J in the rule's own recursion, pushes
 * the frame (W, the position of t, W's other arguments) and tail-calls J, so the recursion needs no C
 * stack.  Whoever called the chain (every call that is not a tail call, and the host's entry rc_call)
 * applies the frames pushed above its mark to the result, the newest first; a failure (no result)
 * drops them.  The frames' values are roots of the collector and of the native stores. */
/* the value a stopped run returns to the host's entry (see rc_safepoint) */
#define RC_STOPPED_BITS 24u
#define RC_STOPPED ((T *)(uintptr_t)RC_STOPPED_BITS)
#define RC_PEND_ARGS 8
typedef struct RcPend { uint16_t w; uint8_t k, n; T *a[RC_PEND_ARGS]; } RcPend;
extern RC_HEAP_LOCAL RcPend *rc_pend;
extern RC_HEAP_LOCAL size_t rc_pend_depth, rc_pend_cap;
void rc_pend_grow(void);
T *rc_pend_apply(size_t mark, T *v);
static inline void rc_pend_push(uint16_t w, uint8_t k, uint8_t n, T *const *a) {
    if (rc_pend_depth == rc_pend_cap) rc_pend_grow();
    RcPend *f = &rc_pend[rc_pend_depth++];
    f->w = w; f->k = k; f->n = n;
    for (uint8_t i = 0; i < n; i++) f->a[i] = a[i];
}
static inline __attribute__((always_inline)) T *rc_pend_unwind(size_t mark, T *v) {
    if (v == RC_STOPPED) return v;   /* a stopped run keeps its frames for rc_resume */
    return rc_pend_depth > mark ? rc_pend_apply(mark, v) : v;
}
/* The module's names (its sorts', constructors', rules', layers', native operations', laws', memo tables'
 * and relations'): each string once in one blob, rc_names (written in pieces of whole names, the members of
 * one struct, so that no string literal is longer than ISO C asks a compiler to take), and a name table an
 * offset into it per entry,
 * so that a name costs no load-time relocation (a pointer in a position-independent binary does);
 * rc_ctor_name(c) is constructor c's name, and so on */
struct RcNames;   /* the module's: its names in pieces, one array of bytes */
extern const struct RcNames rc_names_s;
#define rc_names ((const char *)(const void *)&rc_names_s)
extern const uint32_t rc_sort_name_off[], rc_ctor_name_off[], rc_rule_label_off[], rc_layer_name_off[],
    rc_native_op_name_off[], rc_native_op_block_off[], rc_native_op_label_off[], rc_native_op_justification_off[],
    rc_law_name_off[], rc_law_label_off[], rc_law_justification_off[], rc_memo_name_off[], rc_relation_name_off[];
#define rc_sort_name(s) (rc_names + rc_sort_name_off[(s)])
#define rc_ctor_name(c) (rc_names + rc_ctor_name_off[(c)])
#define rc_rule_label(r) (rc_names + rc_rule_label_off[(r)])
#define rc_layer_name(l) (rc_names + rc_layer_name_off[(l)])
#define rc_native_op_name(i) (rc_names + rc_native_op_name_off[(i)])
#define rc_native_op_block(i) (rc_names + rc_native_op_block_off[(i)])
#define rc_native_op_label(i) (rc_names + rc_native_op_label_off[(i)])
#define rc_native_op_justification(i) (rc_names + rc_native_op_justification_off[(i)])
#define rc_law_name(i) (rc_names + rc_law_name_off[(i)])
#define rc_law_label(i) (rc_names + rc_law_label_off[(i)])
#define rc_law_justification(i) (rc_names + rc_law_justification_off[(i)])
#define rc_memo_name(i) (rc_names + rc_memo_name_off[(i)])
#define rc_relation_name(i) (rc_names + rc_relation_name_off[(i)])
/* relations the rules query: their rows are host data; a query with every argument bound holds when
 * the host has the row (no host: no rows) */
extern const int rc_nrelations;
extern bool (*rc_relation_hook)(int rel, int n, T *const *args);
static inline bool rc_relation_holds(int rel, int n, T *const *args) { return rc_relation_hook && rc_relation_hook(rel, n, args); }

/* A success continuation.  A procedure that may give several results (nondet) passes each result to
 * its continuation k, as k->fn(k, value), and returns 0 when it has given them all; the continuation's
 * own state follows the RcK in the object k points to.  rc_solve (generated) gives every result of any
 * judgment this way. */
typedef struct RcK RcK;
struct RcK { void (*fn)(const RcK *k, T *answer); };

/* Tail calls are guaranteed where GCC's musttail is available (GCC 15; clang's needs identical
 * prototypes, which these calls do not have; sanitizers instrument stack frames in ways that
 * reject musttail).  Without it a tail call is an ordinary call in tail position: the result is
 * the same, only the stack grows with the records. */
#if !defined(RC_NO_MUSTTAIL) && defined(__has_attribute) && !defined(__clang__) && \
    !defined(__SANITIZE_ADDRESS__) && !defined(__SANITIZE_THREAD__)
#if __has_attribute(musttail)
#define RC_TAIL __attribute__((musttail))
#endif
#endif
#ifndef RC_TAIL
#define RC_TAIL
#endif

/* ------------------------------------------------------------------ safepoint */
extern RC_HEAP_LOCAL T *rc_roots[8];
/* the safepoint: a minor collection when the young space has grown, the native store's hook, and the
 * host's stop: when rc_stop_hook says so, the run stops here and returns RC_STOPPED to the host's
 * entry, its state kept (the safepoint's arguments in rc_roots, the pending frames); rc_resume (the
 * generated code) continues it from the safepoint */
bool rc_safepoint(int nroots);
extern RC_HEAP_LOCAL bool (*rc_stop_hook)(void);
extern RC_HEAP_LOCAL size_t rc_stop_mark;   /* the pending depth at the stopped run's entry */
/* Called at the end of every safepoint, after the young space was collected (so the young space is
 * empty and rc_roots hold the live state): a native store can collect here.  rc_major_now copies
 * the old space at once (it then holds exactly the live terms); rc_walk_live calls fn on every
 * child slot of every term in the old space, of every constant made by rc_make_static, on every
 * constant that is itself a foreign value, and on the roots. */
extern void (*rc_foreign_hook)(int nroots);
/* Slots outside the spaces that hold terms (a native representation's cells): called by every
 * copy after the roots, with major = 0 for a young copy (evacuate the slots written since the last
 * one) and 1 for an old copy (evacuate all); evac returns the slot's new value. */
extern void (*rc_extra_roots_hook)(int major, T *(*evac)(T *x));
/* a host's slots that hold values of the module (NULL or a value): roots of every collection, and
 * updated by it, while rc_root_nslots says so */
extern RC_HEAP_LOCAL T **rc_root_slots;
extern RC_HEAP_LOCAL size_t rc_root_nslots;
void rc_major_now(int nroots);
void rc_walk_live(int nroots, void (*fn)(T *child, void *ctx), void *ctx);

/* Regions.  A call of a pure judgment allocates its value and its garbage in the young space after
 * the point where it began; nothing allocated before that point points into what it allocates
 * (terms are immutable and younger than their children), and once the call has returned nothing
 * but its value does (the pending frames it pushed are applied; its callers hold only older terms).
 * rc_region_end keeps of that allocation what the value reaches (copied, in the order it reaches
 * them) and frees the rest: the young space is put back to the region's beginning.  A region whose
 * allocation is small is left as it is (its garbage joins the enclosing region's).  A host holding
 * young terms across a call of the module is safe as long as it began the region after making
 * them. */
typedef struct { void *chunk; char *hp; } RcRegion;
RcRegion rc_region_begin(void);
T *rc_region_end(const RcRegion *region, T *value);
/* the same for a value returned as its constructor and fields, never allocated: ROOTS (N of them,
 * each NULL or a value) are its fields, updated */
void rc_region_end_roots(const RcRegion *region, T **roots, int n);
/* a host's view of a region's call that has no value (JUDGMENT, its N arguments): a diagnosis */
extern RC_HEAP_LOCAL void (*rc_no_value_hook)(int judgment, int n, T *const *args);

/* Collection at tail calls, inside regions.  A call that is not a tail call sets a mark, the point of
 * the young space where it began (RC_TC_CALL), and puts its caller's back when it returns: everything
 * the callers below it hold is older than the mark.  At a tail call nothing of the caller is live but
 * the callee's arguments, so what the chain of tail calls since the mark allocated and those arguments
 * do not reach is garbage: rc_tail_collect keeps what they reach (copied back to the mark) and frees
 * the rest.  The mark stays where it is, and the next collection is due once the chain has allocated
 * as much again as survived (and RC_TC_FIRST at least): every byte allocated is copied a bounded
 * number of times on average, and a loop holds at most about twice what it keeps.  Emitted by rulec in
 * the judgments regions reach (they reach neither the safepoint nor a memo); a host's slots or a native
 * store's cells may point into the young space, so then nothing is collected. */
typedef struct { char *mark, *check; size_t left, due; } RcTailMark;
extern RC_HEAP_LOCAL RcTailMark rc_tc;
#define RC_TC_ARGS 64
extern RC_HEAP_LOCAL T *rc_tc_args[RC_TC_ARGS];
#ifndef RC_TC_FIRST
#define RC_TC_FIRST ((size_t)1 << 20)
#endif
static inline __attribute__((always_inline)) void rc_tc_enter(void) {
    rc_tc.mark = rc_tc.check = rc_hp;
    rc_tc.left = rc_tc.due = RC_TC_FIRST;
}
/* (the call's value a term, or a value returned as its constructor and fields) */
#define RC_TC_CALL(e) ({ RcTailMark rc_tm__ = rc_tc; rc_tc_enter(); __auto_type rc_tv__ = (e); rc_tc = rc_tm__; rc_tv__; })
/* a call under no mark: nothing its tail calls reach collects until a call sets one */
#define RC_TC_NONE(e) ({ RcTailMark rc_tm__ = rc_tc; rc_tc = (RcTailMark){0}; __auto_type rc_tv__ = (e); rc_tc = rc_tm__; rc_tv__; })
/* whether the chain may have allocated enough since its mark (or the last check) to collect */
static inline __attribute__((always_inline)) bool rc_tc_due(void) { return (size_t)(rc_hp - rc_tc.check) >= rc_tc.left; }
/* the chain's garbage since the mark freed, rc_tc_args[0 .. n) its roots (updated), when enough has
 * been allocated since the last collection; else the next check moved on */
void rc_tail_collect(int n);

/* a zeroed table for a component's lookups (freed with free); a large one is backed by large pages
 * where the system has them (random lookups: fewer translation misses).  NULL when out of memory. */
void *rc_alloc_table(size_t bytes);

/* refinement violations (a native representation cannot hold a value the rules built) */
_Noreturn void rc_refinement_fail(const char *what);
/* Where a refinement violation goes: unset, the process stops (exit 5) after printing it; a host that
 * runs the module inside a longer-lived process sets a function that leaves the run (for example by
 * longjmp) and reports the violation as the run's result; if it returns, the process stops. */
extern void (*rc_fail_hook)(const char *what);

/* ------------------------------------------------------------ runtime control */
typedef struct {
    uint64_t young_bytes;        /* allocated in the young space (all of it, summed at safepoints) */
    uint64_t promoted_bytes;     /* copied young -> old */
    uint64_t major_copied_bytes; /* copied old -> old */
    uint64_t minor_gcs, major_gcs;
    uint64_t old_live_peak;      /* old space in use, at most */
    uint64_t young_peak;         /* young space in use at a safepoint, at most */
    uint64_t gc_ns;
    uint64_t trace_events, trace_flushes;
    uint64_t regions_kept, region_kept_bytes, region_freed_bytes;   /* rc_region_end */
    uint64_t tail_collections, tail_kept_bytes, tail_freed_bytes;    /* rc_tail_collect */
} RcStats;
extern RC_HEAP_LOCAL RcStats rc_stats;
void rc_runtime_init(size_t young_chunk);
/* A heap of a run kept alive between calls: its young and old spaces, and what points into them
 * from outside: the safepoint's roots, the pending frames and the stop mark over them, the host's
 * root slots.  rc_heap_swap exchanges the runtime's heap (of this thread, with RC_THREAD_HEAP) with
 * *h: a host keeping several runs loads a run's heap before working in it and saves it after; a
 * collection in one run so never meets another's values, and a stopped run resumes where it was.  The
 * hooks are the host's, not the run's: it sets them before it works in a run.  A zeroed RcHeap is an
 * empty heap; rc_heap_free frees a saved one. */
typedef struct RcHeap {
    void *young_first, *young_cur, *old_first, *old_cur;
    char *hp, *hlim, *old_hp;
    uint8_t cur_old;
    uint64_t old_bytes_in_use, old_live_after_major, major_threshold;
    T *roots[8];
    RcPend *pend;
    size_t pend_depth, pend_cap, stop_mark;
    T **root_slots;
    size_t root_nslots;
    RcTailMark tc;
} RcHeap;
void rc_heap_swap(RcHeap *h);
void rc_heap_free(RcHeap *h);
void rc_runtime_reset(void);       /* frees every term; statics stay */
/* the young space's chunks are kept from run to run up to BYTES in all (default 256 MiB): a run that
 * fills as much as an earlier one writes memory already mapped */
void rc_runtime_retain(size_t bytes);
uint64_t rc_young_in_use(void);
uint64_t rc_old_in_use(void);
uint64_t rc_alloc_total(void);

/* the sink of a full trace buffer; by default the events are counted and digested */
typedef void (*RcTraceSink)(const uint16_t *ev, size_t n, void *ctx);
void rc_trace_set_sink(RcTraceSink sink, void *ctx);
void rc_trace_start(size_t buffer_events);
void rc_trace_stop(void);

/* term utilities */
bool rc_term_equal(const T *a, const T *b);   /* structure; byte strings by their tag and bytes */
/* a deep copy outside the collected spaces (constants); a foreign value (an interned node) is kept as
 * it is and becomes a root of its store; rc_free_statics frees every such copy and forgets those roots
 * (when the constants are recomputed, for example because the native store they point into was
 * replaced) */
RC_COLD T *rc_make_static(T *x);
void rc_free_statics(void);
/* defined by the generated code: forget the cached constants (they are recomputed at their next
 * use), for example when the store their values point into is freed */
void rc_reset_constants(void);
/* defined by the generated code: equality of two values of a sort as module data, through the views */
bool rc_value_equal(int sort, T *a, T *b);
/* defined by the generated code: the host's entry, a judgment called on an argument vector (the
 * frames its run leaves pending are applied before it returns); RC_STOPPED when the run stopped at the
 * safepoint (rc_stop_hook), its frames kept above rc_stop_mark */
T *rc_call(int judgment, T **a);
/* defined by the generated code: as rc_call, but the frames the run leaves pending stay above
 * rc_stop_mark whether it stops or ends (for a host that takes them, as after rc_resume) */
T *rc_start(int judgment, T **a);
/* defined by the generated code: a run stopped at the safepoint continued from its saved state; it may
 * stop again (RC_STOPPED).  When it ends, its value is returned with the frames above rc_stop_mark
 * still pending: the host takes what it wants from them (rc_pend[i]) and applies the rest
 * (rc_pend_apply(rc_stop_mark, v)) */
T *rc_resume(void);
/* one item of a value read in bulk by a host (rc_value_items, rc_list_items of the generated code):
 * ctor >= 0 a constructor with n children, whose items follow; -1 the number v; -2 the n bytes at p */
typedef struct RcItem { const uint8_t *p; uint64_t v; uint32_t n; int32_t ctor; } RcItem;
#endif
