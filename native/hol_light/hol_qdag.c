/* hol_qdag.c - HOLR v2 (Q-DAG) 1-pass static linear validator and streaming
 * checked replay engine over HolKernel.
 *
 * Implements:
 *   - Theorem 2 (Syntactic Slot-Discipline Independence): hol_qdag_validate()
 *     validates framing, stack/bank bounds, KEEP-before-TAKE duplicates, and
 *     end-of-stream cleanliness without running kernel rules.
 *   - Atomic 3-phase record execution (decode/validate -> kernel op -> commit)
 *     preserving HOLR v1's streaming, retryability, multi-branch anchor, and
 *     probe-mode laws.
 *   - Fast generational GC roots via 1-bit-per-64-slots young_words bitset. */
#include "hol_internal.h"
#include "hol_qdag.h"

#include <stdio.h>

static const uint8_t hol2_kernel_sha[32] = {
    0x29, 0x54, 0x4b, 0xe9, 0x2d, 0x9c, 0xc1, 0xe6, 0xb3, 0xb5, 0x9b, 0xa5,
    0xb2, 0x10, 0x60, 0x4b, 0x9a, 0x74, 0x83, 0x66, 0xa6, 0x8b, 0x3b, 0xcd,
    0xc2, 0x61, 0x97, 0x17, 0xd6, 0x8f, 0xd9, 0x8a};

typedef struct {
    void *obj;
    HolName name;
} QdagLabel;

/* Per-bank young-word dirty bitset for O(young) DAG-Gen minor GC root scans. */
typedef struct {
    uint64_t *bits; /* 1 bit per 64 bank slots: 1 = may contain nursery/young ptr */
    uint32_t nwords; /* number of uint64_t words in bits (covers nwords * 4096 slots) */
} YoungDirty;

static void yd_free(YoungDirty *y) {
    free(y->bits);
    y->bits = NULL;
    y->nwords = 0;
}

static bool yd_ensure(YoungDirty *y, uint32_t slot) {
    uint32_t w = slot >> 12; /* 64 slots/bit * 64 bits/word = 4096 slots/word */
    if (HOL_LIKELY(w < y->nwords)) return true;
    uint32_t nw = y->nwords ? y->nwords * 2u : 16u;
    while (nw <= w) nw *= 2u;
    uint64_t *nb = (uint64_t *)realloc(y->bits, (size_t)nw * sizeof(uint64_t));
    if (!nb) return false;
    memset(nb + y->nwords, 0, (size_t)(nw - y->nwords) * sizeof(uint64_t));
    y->bits = nb;
    y->nwords = nw;
    return true;
}

static inline void yd_mark(YoungDirty *y, uint32_t slot) {
    uint32_t w64 = slot >> 6;
    uint32_t w = w64 >> 6;
    if (HOL_LIKELY(w < y->nwords))
        y->bits[w] |= (1ULL << (w64 & 63u));
}

static inline void yd_clear_all(YoungDirty *y) {
    if (y->nwords) memset(y->bits, 0, (size_t)y->nwords * sizeof(uint64_t));
}

struct HolQdagReplay {
    HolKernel *k;
    HolReplayLimits lim;
    CettaQdagFrameReader fr;
    bool header_parsed;
    bool ended;
    bool probe_mode;
    bool use_mru;
    int host_policy;

    HolReplayState state;
    HolStatus status;
    HolReason reason;
    uint64_t records;
    uint64_t failed;
    uint64_t checks;

    HolDecl *env;
    HolName *names;
    size_t nnames, capnames;

    CettaQdagSort s[HOL_QDAG_NSORTS];
    YoungDirty yd[HOL_QDAG_NSORTS];

    HolThm **emit;
    size_t nemit, capemit, delivered;
    QdagLabel *labels;
    size_t nlabels, caplabels;
    HolDecl **axioms;
    size_t naxioms, capaxioms;
    bool last_refused;
};

/* ------------------------------------------------------------------------ */
/* GC & DAG-Gen Minor GC Roots                                               */
/* ------------------------------------------------------------------------ */

static void mark_sort_roots(HolKernel *k, const CettaQdagSort *s, int kind) {
    for (uint32_t i = 0; i < s->sp; i++) {
        void *o = s->stk[i];
        if (!o || o == CETTA_QDAG_FAILED) continue;
        if (kind == HOL_QDAG_SORT_Y) hk_mark_type(k, (HolType *)o);
        else if (kind == HOL_QDAG_SORT_T) hk_mark_term(k, (HolTerm *)o);
        else hk_mark_thm(k, (HolThm *)o);
    }
    uint32_t n = s->next_fresh;
    uint32_t nw0 = (n + 63u) >> 6;
    for (uint32_t w = 0; w < nw0; w++) {
        uint32_t base = w << 6;
        uint32_t rem = n - base;
        uint64_t valid = rem >= 64u ? ~0ULL : ((1ULL << rem) - 1ULL);
        uint64_t occ = (~s->l0[w]) & valid;
        while (occ) {
            unsigned b = cetta_qdag_ctz64(occ);
            occ &= occ - 1u;
            void *o = s->slots[base + b];
            if (!o || o == CETTA_QDAG_FAILED) continue;
            if (kind == HOL_QDAG_SORT_Y) hk_mark_type(k, (HolType *)o);
            else if (kind == HOL_QDAG_SORT_T) hk_mark_term(k, (HolTerm *)o);
            else hk_mark_thm(k, (HolThm *)o);
        }
    }
}

static void qdag_roots(HolKernel *k, void *ctx) {
    HolQdagReplay *r = (HolQdagReplay *)ctx;
    hk_mark_decl(k, r->env);
    mark_sort_roots(k, &r->s[HOL_QDAG_SORT_Y], HOL_QDAG_SORT_Y);
    mark_sort_roots(k, &r->s[HOL_QDAG_SORT_T], HOL_QDAG_SORT_T);
    mark_sort_roots(k, &r->s[HOL_QDAG_SORT_H], HOL_QDAG_SORT_H);
    for (size_t i = r->delivered; i < r->nemit; i++) hk_mark_thm(k, r->emit[i]);
    for (size_t i = 0; i < r->nlabels; i++) hk_mark_thm(k, (HolThm *)r->labels[i].obj);
}

static void promote_sort_young(HolKernel *k, CettaQdagSort *s, const YoungDirty *yd, int kind) {
    for (uint32_t i = 0; i < s->sp && !k->mark_failed; i++) {
        void *o = s->stk[i];
        if (!o || o == CETTA_QDAG_FAILED) continue;
        if (kind == HOL_QDAG_SORT_T) {
            HolTerm *tm = (HolTerm *)o;
            if (tm->flags & HOL_TMF_NURSERY) s->stk[i] = hk_minor_promote_term(k, tm);
        } else if (kind == HOL_QDAG_SORT_H) {
            HolThm *th = (HolThm *)o;
            if (th->flags & HOL_THMF_YOUNG) hk_minor_promote_thm(k, th);
        }
    }
    uint32_t n = s->next_fresh;
    for (uint32_t dw = 0; dw < yd->nwords && !k->mark_failed; dw++) {
        uint64_t dm = yd->bits[dw];
        while (dm && !k->mark_failed) {
            unsigned db = cetta_qdag_ctz64(dm);
            dm &= dm - 1u;
            uint32_t w = (dw << 6) | db;
            uint32_t base = w << 6;
            if (base >= n) break;
            uint32_t rem = n - base;
            uint64_t valid = rem >= 64u ? ~0ULL : ((1ULL << rem) - 1ULL);
            uint64_t occ = (~s->l0[w]) & valid;
            while (occ && !k->mark_failed) {
                unsigned b = cetta_qdag_ctz64(occ);
                occ &= occ - 1u;
                void *o = s->slots[base + b];
                if (!o || o == CETTA_QDAG_FAILED) continue;
                if (kind == HOL_QDAG_SORT_T) {
                    HolTerm *tm = (HolTerm *)o;
                    if (tm->flags & HOL_TMF_NURSERY)
                        s->slots[base + b] = hk_minor_promote_term(k, tm);
                } else if (kind == HOL_QDAG_SORT_H) {
                    HolThm *th = (HolThm *)o;
                    if (th->flags & HOL_THMF_YOUNG)
                        hk_minor_promote_thm(k, th);
                }
            }
        }
    }
}

static void qdag_minor_roots(HolKernel *k, void *ctx, bool commit) {
    HolQdagReplay *r = (HolQdagReplay *)ctx;
    if (commit) {
        yd_clear_all(&r->yd[HOL_QDAG_SORT_T]);
        yd_clear_all(&r->yd[HOL_QDAG_SORT_H]);
        return;
    }
    promote_sort_young(k, &r->s[HOL_QDAG_SORT_T], &r->yd[HOL_QDAG_SORT_T], HOL_QDAG_SORT_T);
    promote_sort_young(k, &r->s[HOL_QDAG_SORT_H], &r->yd[HOL_QDAG_SORT_H], HOL_QDAG_SORT_H);
    for (size_t i = r->delivered; i < r->nemit && !k->mark_failed; i++)
        hk_minor_promote_thm(k, r->emit[i]);
    for (size_t i = 0; i < r->nlabels && !k->mark_failed; i++)
        hk_minor_promote_thm(k, (HolThm *)r->labels[i].obj);
}

/* ------------------------------------------------------------------------ */
/* Shared Decoded Record (used by both static validator and atomic replay)   */
/* ------------------------------------------------------------------------ */

typedef struct {
    uint8_t sort;
    uint32_t slot;
    bool take;
} BankAccess;

typedef struct {
    uint8_t hol1_op;        /* normalized HOLR v1 opcode */
    uint8_t out_sort;       /* HOL_QDAG_SORT_Y/T/H */
    uint8_t nout;           /* 0, 1, or 2 */
    uint8_t out_mode[2];    /* HOL_QDAG_OUT_DISCARD / STACK / BANK */
    uint8_t obs_mode;       /* for EMIT/LABEL/EXPECT*: BORROW / POP / BANK */

    uint64_t uval[4];       /* name ids / arities / policy */
    const uint8_t *name_bytes;
    uint64_t name_len;

    /* Pop counts per sort (validated before execution, popped at commit) */
    uint32_t pop_cnt[HOL_QDAG_NSORTS];
    bool borrow_h;

    /* Operands in exact source order (pointers for replay, tokens for validate) */
    void *fixed_arg[4];
    void **list_arg;
    uint32_t nlist;
    uint32_t cap_list;

    /* Bank accesses in exact wire order (for duplicate KEEP-before-TAKE check
     * and deferred atomic commit). For wide records (nacc > 16), O(1) generation
     * stamps prevent quadratic scans. */
    BankAccess *acc;
    uint32_t nacc;
    uint32_t cap_acc;
    uint32_t *take_gen[HOL_QDAG_NSORTS];
    uint32_t take_gen_cap[HOL_QDAG_NSORTS];
    uint32_t cur_gen;

    bool has_failed_in;     /* probe mode DEPFAIL flag */
} QdagRec;

static void qrec_free(QdagRec *q) {
    free(q->list_arg);
    free(q->acc);
    for (int i = 0; i < HOL_QDAG_NSORTS; i++) free(q->take_gen[i]);
    memset(q, 0, sizeof *q);
}

static bool qrec_ensure_gen(QdagRec *q, uint8_t sort, uint32_t slot) {
    if (slot < q->take_gen_cap[sort]) return true;
    uint32_t nc = q->take_gen_cap[sort] ? q->take_gen_cap[sort] * 2u : 1024u;
    while (nc <= slot) nc *= 2u;
    uint32_t *ng = (uint32_t *)realloc(q->take_gen[sort], (size_t)nc * sizeof(uint32_t));
    if (!ng) return false;
    memset(ng + q->take_gen_cap[sort], 0, (size_t)(nc - q->take_gen_cap[sort]) * sizeof(uint32_t));
    q->take_gen[sort] = ng;
    q->take_gen_cap[sort] = nc;
    return true;
}

/* Returns: 0 = ok, 2 = malformed (prior TAKE on same slot), 3 = OOM. */
static int qrec_push_acc(QdagRec *q, uint8_t sort, uint32_t slot, bool take) {
    if (q->nacc <= 16u) {
        for (uint32_t i = 0; i < q->nacc; i++) {
            if (q->acc[i].sort == sort && q->acc[i].slot == slot && q->acc[i].take)
                return 2;
        }
    } else {
        /* Wide record: switch to O(1) generation-stamped check */
        if (q->nacc == 17u) {
            q->cur_gen++;
            if (q->cur_gen == 0u) {
                for (int s = 0; s < HOL_QDAG_NSORTS; s++) {
                    if (q->take_gen_cap[s])
                        memset(q->take_gen[s], 0, (size_t)q->take_gen_cap[s] * sizeof(uint32_t));
                }
                q->cur_gen = 1u;
            }
            for (uint32_t i = 0; i < q->nacc; i++) {
                if (q->acc[i].take) {
                    if (!qrec_ensure_gen(q, q->acc[i].sort, q->acc[i].slot)) return 3;
                    q->take_gen[q->acc[i].sort][q->acc[i].slot] = q->cur_gen;
                }
            }
        }
        if (slot < q->take_gen_cap[sort] && q->take_gen[sort][slot] == q->cur_gen)
            return 2;
        if (take) {
            if (!qrec_ensure_gen(q, sort, slot)) return 3;
            q->take_gen[sort][slot] = q->cur_gen;
        }
    }
    if (q->nacc == q->cap_acc) {
        uint32_t nc = q->cap_acc ? q->cap_acc * 2u : 16u;
        BankAccess *na = (BankAccess *)realloc(q->acc, (size_t)nc * sizeof(BankAccess));
        if (!na) return 3;
        q->acc = na;
        q->cap_acc = nc;
    }
    q->acc[q->nacc].sort = sort;
    q->acc[q->nacc].slot = slot;
    q->acc[q->nacc].take = take;
    q->nacc++;
    return 0;
}

static bool qrec_reserve_list(QdagRec *q, uint32_t need) {
    if (need <= q->cap_list) return true;
    uint32_t nc = q->cap_list ? q->cap_list * 2u : 32u;
    while (nc < need) nc *= 2u;
    void **nl = (void **)realloc(q->list_arg, (size_t)nc * sizeof(void *));
    if (!nl) return false;
    q->list_arg = nl;
    q->cap_list = nc;
    return true;
}

/* Helper to decode a single bank ref, peek value, and record atomic BankAccess.
 * Returns 0=ok, 1=need_input, 2=malformed. */
static int qrec_read_bank(const CettaQdagSort sorts[HOL_QDAG_NSORTS], QdagRec *q,
                          uint8_t sort, const uint8_t **pp, const uint8_t *end,
                          bool final, void **out_val) {
    uint32_t slot = 0;
    bool take = false;
    int rc = cetta_qdag_decode_ref(&sorts[sort], pp, end, final, &slot, &take);
    if (rc != 0) return rc;
    void *v = NULL;
    if (!cetta_qdag_bank_peek(&sorts[sort], slot, &v)) return 2;
    int prc = qrec_push_acc(q, sort, slot, take);
    if (prc != 0) return prc;
    if (v == CETTA_QDAG_FAILED) q->has_failed_in = true;
    *out_val = v;
    return 0;
}

/* Resolve N same-sort stack args in reverse source order (last stacked is top).
 * Source arg indices with is_bank==false receive values popped top-down in
 * reverse order so source order matches push order! */
static bool qrec_resolve_stack_args(const CettaQdagSort sorts[HOL_QDAG_NSORTS],
                                    QdagRec *q, uint8_t sort,
                                    void **dst_arr, const uint8_t *is_bank, uint32_t count) {
    uint32_t sp = sorts[sort].sp - q->pop_cnt[sort];
    /* Count how many stack pops are needed */
    uint32_t need = 0;
    for (uint32_t i = 0; i < count; i++) {
        if (!is_bank[i]) need++;
    }
    if (sp < need) return false;
    /* Assign in reverse source order: rightmost stack arg gets top (sp - 1) */
    uint32_t cur = sp;
    for (uint32_t idx = count; idx > 0; idx--) {
        uint32_t i = idx - 1u;
        if (!is_bank[i]) {
            void *v = sorts[sort].stk[--cur];
            if (v == CETTA_QDAG_FAILED) q->has_failed_in = true;
            dst_arr[i] = v;
        }
    }
    q->pop_cnt[sort] += need;
    return true;
}

/* Pure, non-mutating record decoder shared by validator & replay engine.
 * Returns: 0 = decoded, 1 = need_input, 2 = malformed, 3 = oom. */
static int qdag_decode_rec(const CettaQdagSort sorts[HOL_QDAG_NSORTS],
                           uint64_t nnames, const HolReplayLimits *lim,
                           const uint8_t **pp, const uint8_t *end, bool final,
                           QdagRec *q) {
    const uint8_t *p = *pp;
    if (p >= end) return final ? 2 : 1;
    q->hol1_op = 0;
    q->out_sort = 0;
    q->nout = 0;
    q->out_mode[0] = HOL_QDAG_OUT_DISCARD;
    q->out_mode[1] = HOL_QDAG_OUT_DISCARD;
    q->obs_mode = 0;
    q->name_bytes = NULL;
    q->name_len = 0;
    q->pop_cnt[0] = q->pop_cnt[1] = q->pop_cnt[2] = 0;
    q->borrow_h = false;
    q->nlist = 0;
    q->nacc = 0;
    q->has_failed_in = false;

    uint8_t op = *p++;
    int rc;

    /* 1. Hot binary ops (0x00..0x37) */
    if (op <= 0x37u) {
        uint8_t grp = op >> 3;
        uint8_t mode = op & 7u;
        bool a0_bank = (mode & 1u) != 0u;
        bool a1_bank = (mode & 2u) != 0u;
        bool save = (mode & 4u) != 0u;
        static const uint8_t bin_hol1[7] = {
            HOLR_COMB, HOLR_ABS, HOLR_TRANS, HOLR_MK_COMB,
            HOLR_EQ_MP, HOLR_DEDUCT, HOLR_ABS_RULE
        };
        static const uint8_t bin_s0[7] = {
            HOL_QDAG_SORT_T, HOL_QDAG_SORT_T, HOL_QDAG_SORT_H, HOL_QDAG_SORT_H,
            HOL_QDAG_SORT_H, HOL_QDAG_SORT_H, HOL_QDAG_SORT_T
        };
        static const uint8_t bin_s1[7] = {
            HOL_QDAG_SORT_T, HOL_QDAG_SORT_T, HOL_QDAG_SORT_H, HOL_QDAG_SORT_H,
            HOL_QDAG_SORT_H, HOL_QDAG_SORT_H, HOL_QDAG_SORT_H
        };
        uint8_t s0 = bin_s0[grp], s1 = bin_s1[grp];
        q->hol1_op = bin_hol1[grp];
        q->out_sort = s1;
        q->nout = 1;
        q->out_mode[0] = save ? HOL_QDAG_OUT_BANK : HOL_QDAG_OUT_STACK;

        if (a0_bank) {
            rc = qrec_read_bank(sorts, q, s0, &p, end, final, &q->fixed_arg[0]);
            if (rc != 0) return rc;
        }
        if (a1_bank) {
            rc = qrec_read_bank(sorts, q, s1, &p, end, final, &q->fixed_arg[1]);
            if (rc != 0) return rc;
        }
        if (s0 == s1) {
            uint8_t bm[2] = { a0_bank ? 1u : 0u, a1_bank ? 1u : 0u };
            if (!qrec_resolve_stack_args(sorts, q, s0, q->fixed_arg, bm, 2u)) return 2;
        } else {
            if (!a0_bank) {
                uint8_t bm[1] = { 0u };
                if (!qrec_resolve_stack_args(sorts, q, s0, &q->fixed_arg[0], bm, 1u)) return 2;
            }
            if (!a1_bank) {
                uint8_t bm[1] = { 0u };
                if (!qrec_resolve_stack_args(sorts, q, s1, &q->fixed_arg[1], bm, 1u)) return 2;
            }
        }
        *pp = p;
        return 0;
    }

    /* 2. Hot unary ops (0x40..0x53) */
    if (op >= 0x40u && op <= 0x53u) {
        uint8_t grp = (op - 0x40u) >> 2;
        uint8_t mode = (op - 0x40u) & 3u;
        bool a0_bank = (mode & 1u) != 0u;
        bool save = (mode & 2u) != 0u;
        static const uint8_t un_hol1[5] = {
            HOLR_REFL, HOLR_BETA, HOLR_ASSUME, HOLR_NEW_AXIOM, HOLR_NEW_DEFINITION
        };
        q->hol1_op = un_hol1[grp];
        q->out_sort = HOL_QDAG_SORT_H;
        q->nout = 1;
        q->out_mode[0] = save ? HOL_QDAG_OUT_BANK : HOL_QDAG_OUT_STACK;
        if (a0_bank) {
            rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_T, &p, end, final, &q->fixed_arg[0]);
            if (rc != 0) return rc;
        } else {
            uint8_t bm[1] = { 0u };
            if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_T, &q->fixed_arg[0], bm, 1u)) return 2;
        }
        *pp = p;
        return 0;
    }

    /* 3. INST / INST_TYPE (0x60..0x6D) */
    if (op >= 0x60u && op <= 0x6Du) {
        bool is_type = op >= 0x68u;
        uint8_t rel = is_type ? (op - 0x68u) : (op - 0x60u);
        bool save = (rel & 1u) != 0u;
        uint8_t kind = rel >> 1;
        uint64_t np = 0;
        if (!is_type) {
            if (kind < 3u) np = (uint64_t)kind + 1u;
            else {
                rc = cetta_qdag_get_uleb(&p, end, final, &np);
                if (rc != 0) return rc;
            }
        } else {
            if (kind < 2u) np = (uint64_t)kind + 1u;
            else {
                rc = cetta_qdag_get_uleb(&p, end, final, &np);
                if (rc != 0) return rc;
            }
        }
        if (np > lim->max_operands) return 2;
        uint32_t nitems = (uint32_t)(np * 2u);
        uint32_t nbits = nitems + 1u;
        uint32_t mbytes = (nbits + 7u) >> 3;
        if ((size_t)(end - p) < mbytes) return final ? 2 : 1;
        const uint8_t *masks = p;
        p += mbytes;
        /* Unused high bits in last mask byte must be 0 (canonical). */
        if (nbits & 7u) {
            uint8_t extra = (uint8_t)(masks[mbytes - 1u] >> (nbits & 7u));
            if (extra != 0u) return 2;
        }
        if (!qrec_reserve_list(q, nitems)) return 3;
        q->nlist = nitems;
        uint8_t pair_sort = is_type ? HOL_QDAG_SORT_Y : HOL_QDAG_SORT_T;
        uint8_t small_bm[32] = {0};
        uint8_t *bm = nitems <= 32u ? small_bm : (uint8_t *)malloc(nitems);
        if (!bm) return 3;
        for (uint32_t i = 0; i < nitems; i++) {
            bm[i] = (masks[i >> 3] >> (i & 7u)) & 1u;
            if (bm[i]) {
                rc = qrec_read_bank(sorts, q, pair_sort, &p, end, final, &q->list_arg[i]);
                if (rc != 0) { if (bm != small_bm) free(bm); return rc; }
            }
        }
        bool h_bank = ((masks[nitems >> 3] >> (nitems & 7u)) & 1u) != 0u;
        if (h_bank) {
            rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_H, &p, end, final, &q->fixed_arg[0]);
            if (rc != 0) { if (bm != small_bm) free(bm); return rc; }
        }
        bool ok_stk = qrec_resolve_stack_args(sorts, q, pair_sort, q->list_arg, bm, nitems);
        if (bm != small_bm) free(bm);
        if (!ok_stk) return 2;
        if (!h_bank) {
            uint8_t hbm[1] = { 0u };
            if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_H, &q->fixed_arg[0], hbm, 1u)) return 2;
        }
        q->hol1_op = is_type ? HOLR_INST_TYPE : HOLR_INST;
        q->out_sort = HOL_QDAG_SORT_H;
        q->nout = 1;
        q->out_mode[0] = save ? HOL_QDAG_OUT_BANK : HOL_QDAG_OUT_STACK;
        *pp = p;
        return 0;
    }

    /* 4. Leaves & Type constructors (0x70..0x83) */
    if (op == HOL2_NAME) {
        uint64_t n = 0;
        rc = cetta_qdag_get_uleb(&p, end, final, &n);
        if (rc != 0) return rc;
        if (n > lim->max_name_bytes) return 2;
        if ((uint64_t)(end - p) < n) return final ? 2 : 1;
        q->hol1_op = HOLR_NAME;
        q->name_bytes = p;
        q->name_len = n;
        p += n;
        *pp = p;
        return 0;
    }
    if (op == HOL2_TYVAR_BASE || op == HOL2_TYVAR_BASE + 1u) {
        uint64_t nm = 0;
        rc = cetta_qdag_get_uleb(&p, end, final, &nm);
        if (rc != 0) return rc;
        if (nm >= nnames) return 2;
        q->hol1_op = HOLR_TYVAR;
        q->uval[0] = nm;
        q->out_sort = HOL_QDAG_SORT_Y;
        q->nout = 1;
        q->out_mode[0] = (op - HOL2_TYVAR_BASE) ? HOL_QDAG_OUT_BANK : HOL_QDAG_OUT_STACK;
        *pp = p;
        return 0;
    }
    if (op == HOL2_TYAPP_0_BASE || op == HOL2_TYAPP_0_BASE + 1u) {
        uint64_t nm = 0;
        rc = cetta_qdag_get_uleb(&p, end, final, &nm);
        if (rc != 0) return rc;
        if (nm >= nnames) return 2;
        q->hol1_op = HOLR_TYAPP;
        q->uval[0] = nm;
        q->nlist = 0;
        q->out_sort = HOL_QDAG_SORT_Y;
        q->nout = 1;
        q->out_mode[0] = (op - HOL2_TYAPP_0_BASE) ? HOL_QDAG_OUT_BANK : HOL_QDAG_OUT_STACK;
        *pp = p;
        return 0;
    }
    if (op >= HOL2_TYAPP_1_BASE && op <= HOL2_TYAPP_1_BASE + 3u) {
        uint8_t m = op - HOL2_TYAPP_1_BASE;
        bool a0_bank = (m & 1u) != 0u;
        bool save = (m & 2u) != 0u;
        uint64_t nm = 0;
        rc = cetta_qdag_get_uleb(&p, end, final, &nm);
        if (rc != 0) return rc;
        if (nm >= nnames) return 2;
        if (!qrec_reserve_list(q, 1u)) return 3;
        q->nlist = 1u;
        if (a0_bank) {
            rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_Y, &p, end, final, &q->list_arg[0]);
            if (rc != 0) return rc;
        } else {
            uint8_t bm[1] = { 0u };
            if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_Y, q->list_arg, bm, 1u)) return 2;
        }
        q->hol1_op = HOLR_TYAPP;
        q->uval[0] = nm;
        q->out_sort = HOL_QDAG_SORT_Y;
        q->nout = 1;
        q->out_mode[0] = save ? HOL_QDAG_OUT_BANK : HOL_QDAG_OUT_STACK;
        *pp = p;
        return 0;
    }
    if (op == HOL2_TYAPP_N_BASE || op == HOL2_TYAPP_N_BASE + 1u) {
        bool save = (op - HOL2_TYAPP_N_BASE) != 0u;
        uint64_t nm = 0, k = 0;
        rc = cetta_qdag_get_uleb(&p, end, final, &nm);
        if (rc != 0) return rc;
        if (nm >= nnames) return 2;
        rc = cetta_qdag_get_uleb(&p, end, final, &k);
        if (rc != 0) return rc;
        if (k > lim->max_operands) return 2;
        uint32_t nk = (uint32_t)k;
        uint32_t mbytes = (nk + 7u) >> 3;
        if ((size_t)(end - p) < mbytes) return final ? 2 : 1;
        const uint8_t *masks = p;
        p += mbytes;
        if ((nk & 7u) && (masks[mbytes - 1u] >> (nk & 7u)) != 0u) return 2;
        if (!qrec_reserve_list(q, nk)) return 3;
        q->nlist = nk;
        uint8_t small_bm[32] = {0};
        uint8_t *bm = nk <= 32u ? small_bm : (uint8_t *)malloc(nk ? nk : 1u);
        if (!bm) return 3;
        for (uint32_t i = 0; i < nk; i++) {
            bm[i] = (masks[i >> 3] >> (i & 7u)) & 1u;
            if (bm[i]) {
                rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_Y, &p, end, final, &q->list_arg[i]);
                if (rc != 0) { if (bm != small_bm) free(bm); return rc; }
            }
        }
        bool ok_stk = qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_Y, q->list_arg, bm, nk);
        if (bm != small_bm) free(bm);
        if (!ok_stk) return 2;
        q->hol1_op = HOLR_TYAPP;
        q->uval[0] = nm;
        q->out_sort = HOL_QDAG_SORT_Y;
        q->nout = 1;
        q->out_mode[0] = save ? HOL_QDAG_OUT_BANK : HOL_QDAG_OUT_STACK;
        *pp = p;
        return 0;
    }
    if ((op >= HOL2_VAR_BASE && op <= HOL2_VAR_BASE + 3u) ||
        (op >= HOL2_CONST_BASE && op <= HOL2_CONST_BASE + 3u)) {
        bool is_const = op >= HOL2_CONST_BASE;
        uint8_t m = is_const ? (op - HOL2_CONST_BASE) : (op - HOL2_VAR_BASE);
        bool ty_bank = (m & 1u) != 0u;
        bool save = (m & 2u) != 0u;
        uint64_t nm = 0;
        rc = cetta_qdag_get_uleb(&p, end, final, &nm);
        if (rc != 0) return rc;
        if (nm >= nnames) return 2;
        if (ty_bank) {
            rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_Y, &p, end, final, &q->fixed_arg[0]);
            if (rc != 0) return rc;
        } else {
            uint8_t bm[1] = { 0u };
            if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_Y, &q->fixed_arg[0], bm, 1u)) return 2;
        }
        q->hol1_op = is_const ? HOLR_CONST : HOLR_VAR;
        q->uval[0] = nm;
        q->out_sort = HOL_QDAG_SORT_T;
        q->nout = 1;
        q->out_mode[0] = save ? HOL_QDAG_OUT_BANK : HOL_QDAG_OUT_STACK;
        *pp = p;
        return 0;
    }

    /* 5. Observers (0x84..0x93) */
    if (op >= HOL2_EMIT_BASE && op <= HOL2_EXPECT_AXIOMS_BASE + 2u) {
        uint8_t obs_mode = 0;
        if (op <= HOL2_EMIT_BASE + 2u) { q->hol1_op = HOLR_EMIT; obs_mode = op - HOL2_EMIT_BASE; }
        else if (op <= HOL2_LABEL_BASE + 2u) { q->hol1_op = HOLR_LABEL; obs_mode = op - HOL2_LABEL_BASE; }
        else if (op <= HOL2_EXPECT_BASE + 2u) { q->hol1_op = HOLR_EXPECT; obs_mode = op - HOL2_EXPECT_BASE; }
        else if (op <= HOL2_EXPECT_ALPHA_BASE + 2u) { q->hol1_op = HOLR_EXPECT_ALPHA; obs_mode = op - HOL2_EXPECT_ALPHA_BASE; }
        else { q->hol1_op = HOLR_EXPECT_AXIOMS; obs_mode = op - HOL2_EXPECT_AXIOMS_BASE; }
        q->obs_mode = obs_mode;

        if (obs_mode == HOL_QDAG_OBS_BORROW) {
            void *hv = NULL;
            if (!cetta_qdag_borrow(&sorts[HOL_QDAG_SORT_H], &hv)) return 2;
            if (hv == CETTA_QDAG_FAILED) q->has_failed_in = true;
            q->fixed_arg[0] = hv;
            q->borrow_h = true;
        } else if (obs_mode == HOL_QDAG_OBS_POP) {
            uint8_t bm[1] = { 0u };
            if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_H, &q->fixed_arg[0], bm, 1u)) return 2;
        } else {
            rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_H, &p, end, final, &q->fixed_arg[0]);
            if (rc != 0) return rc;
        }

        if (q->hol1_op == HOLR_LABEL) {
            uint64_t nm = 0;
            rc = cetta_qdag_get_uleb(&p, end, final, &nm);
            if (rc != 0) return rc;
            if (nm >= nnames) return 2;
            q->uval[0] = nm;
        } else if (q->hol1_op == HOLR_EXPECT || q->hol1_op == HOLR_EXPECT_ALPHA) {
            uint64_t nh = 0;
            rc = cetta_qdag_get_uleb(&p, end, final, &nh);
            if (rc != 0) return rc;
            if (nh > lim->max_operands) return 2;
            uint32_t nt = (uint32_t)nh + 1u; /* hyps[0..nh-1] + concl */
            uint32_t mbytes = (nt + 7u) >> 3;
            if ((size_t)(end - p) < mbytes) return final ? 2 : 1;
            const uint8_t *masks = p;
            p += mbytes;
            if ((nt & 7u) && (masks[mbytes - 1u] >> (nt & 7u)) != 0u) return 2;
            if (!qrec_reserve_list(q, nt)) return 3;
            q->nlist = nt;
            uint8_t small_bm[32] = {0};
            uint8_t *bm = nt <= 32u ? small_bm : (uint8_t *)malloc(nt);
            if (!bm) return 3;
            for (uint32_t i = 0; i < nt; i++) {
                bm[i] = (masks[i >> 3] >> (i & 7u)) & 1u;
                if (bm[i]) {
                    rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_T, &p, end, final, &q->list_arg[i]);
                    if (rc != 0) { if (bm != small_bm) free(bm); return rc; }
                }
            }
            bool ok_stk = qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_T, q->list_arg, bm, nt);
            if (bm != small_bm) free(bm);
            if (!ok_stk) return 2;
        } else if (q->hol1_op == HOLR_EXPECT_AXIOMS) {
            uint64_t na = 0;
            rc = cetta_qdag_get_uleb(&p, end, final, &na);
            if (rc != 0) return rc;
            if (na > lim->max_operands) return 2;
            uint32_t nax = (uint32_t)na;
            uint32_t mbytes = (nax + 7u) >> 3;
            if ((size_t)(end - p) < mbytes) return final ? 2 : 1;
            const uint8_t *masks = p;
            p += mbytes;
            if ((nax & 7u) && (masks[mbytes - 1u] >> (nax & 7u)) != 0u) return 2;
            if (!qrec_reserve_list(q, nax)) return 3;
            q->nlist = nax;
            uint8_t small_bm[32] = {0};
            uint8_t *bm = nax <= 32u ? small_bm : (uint8_t *)malloc(nax ? nax : 1u);
            if (!bm) return 3;
            for (uint32_t i = 0; i < nax; i++) {
                bm[i] = (masks[i >> 3] >> (i & 7u)) & 1u;
                if (bm[i]) {
                    rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_H, &p, end, final, &q->list_arg[i]);
                    if (rc != 0) { if (bm != small_bm) free(bm); return rc; }
                }
            }
            /* Note: if obs_mode == BORROW and an axiom is popped from S_H, disallow
             * popping the borrowed top (borrow is strictly non-consuming of top). */
            bool ok_stk = qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_H, q->list_arg, bm, nax);
            if (bm != small_bm) free(bm);
            if (!ok_stk || (q->borrow_h && q->pop_cnt[HOL_QDAG_SORT_H] > 0u)) return 2;
        }
        *pp = p;
        return 0;
    }
    if (op == HOL2_EXPECT_REFUSED) {
        q->hol1_op = HOLR_EXPECT_REFUSED;
        *pp = p;
        return 0;
    }

    /* 6. Theory Barriers (0x94..0x98) */
    if (op == HOL2_NEW_TYPE) {
        rc = cetta_qdag_get_uleb(&p, end, final, &q->uval[0]);
        if (rc != 0) return rc;
        rc = cetta_qdag_get_uleb(&p, end, final, &q->uval[1]);
        if (rc != 0) return rc;
        if (q->uval[0] >= nnames || q->uval[1] > UINT32_MAX) return 2;
        q->hol1_op = HOLR_NEW_TYPE;
        *pp = p;
        return 0;
    }
    if (op == HOL2_NEW_CONST_BASE || op == HOL2_NEW_CONST_BASE + 1u) {
        bool ty_bank = (op - HOL2_NEW_CONST_BASE) != 0u;
        rc = cetta_qdag_get_uleb(&p, end, final, &q->uval[0]);
        if (rc != 0) return rc;
        if (q->uval[0] >= nnames) return 2;
        if (ty_bank) {
            rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_Y, &p, end, final, &q->fixed_arg[0]);
            if (rc != 0) return rc;
        } else {
            uint8_t bm[1] = { 0u };
            if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_Y, &q->fixed_arg[0], bm, 1u)) return 2;
        }
        q->hol1_op = HOLR_NEW_CONSTANT;
        *pp = p;
        return 0;
    }
    if (op == HOL2_NEW_TYPEDEF) {
        if (p >= end) return final ? 2 : 1;
        uint8_t pb = *p++;
        if ((pb & ~0x1fu) != 0u) return 2;
        uint8_t m0 = pb & 3u, m1 = (pb >> 2) & 3u;
        bool h_bank = (pb & 0x10u) != 0u;
        if (m0 > HOL_QDAG_OUT_BANK || m1 > HOL_QDAG_OUT_BANK) return 2;
        for (int i = 0; i < 3; i++) {
            rc = cetta_qdag_get_uleb(&p, end, final, &q->uval[i]);
            if (rc != 0) return rc;
            if (q->uval[i] >= nnames) return 2;
        }
        if (h_bank) {
            rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_H, &p, end, final, &q->fixed_arg[0]);
            if (rc != 0) return rc;
        } else {
            uint8_t bm[1] = { 0u };
            if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_H, &q->fixed_arg[0], bm, 1u)) return 2;
        }
        q->hol1_op = HOLR_NEW_TYPEDEF;
        q->out_sort = HOL_QDAG_SORT_H;
        q->nout = 2;
        q->out_mode[0] = m0;
        q->out_mode[1] = m1;
        *pp = p;
        return 0;
    }
    if (op == HOL2_POLICY) {
        rc = cetta_qdag_get_uleb(&p, end, final, &q->uval[0]);
        if (rc != 0) return rc;
        if (q->uval[0] > HOL_AXIOMS_SEALED) return 2;
        q->hol1_op = HOLR_POLICY;
        *pp = p;
        return 0;
    }
    if (op == HOL2_NOP) {
        q->hol1_op = HOL2_NOP;
        *pp = p;
        return 0;
    }

    /* 7. Generic Escape (0xFE): supports DISCARD output mode on any HOLR v1 op
     * so unused potentially-failing records execute & discard cleanly in exact mode.
     * Layout: 0xFE, hol1_op:u8, port_flags:u8, operands...
     *   port_flags: bits 0..1 = out0_mode (0=DISCARD,1=STACK,2=BANK),
     *               bits 2..3 = out1_mode (0), bit 4 = arg0_bank, bit 5 = arg1_bank. */
    if (op == HOL2_GENERIC) {
        if ((size_t)(end - p) < 2u) return final ? 2 : 1;
        uint8_t h1 = *p++;
        uint8_t pf = *p++;
        uint8_t m0 = pf & 3u;
        bool a0_bank = (pf & 0x10u) != 0u;
        bool a1_bank = (pf & 0x20u) != 0u;
        if (m0 > HOL_QDAG_OUT_BANK || (pf & 0xc0u) != 0u) return 2;
        q->hol1_op = h1;
        q->nout = 1;
        q->out_mode[0] = m0;
        switch (h1) {
        case HOLR_TYVAR:
            rc = cetta_qdag_get_uleb(&p, end, final, &q->uval[0]);
            if (rc != 0) return rc;
            if (q->uval[0] >= nnames) return 2;
            q->out_sort = HOL_QDAG_SORT_Y;
            break;
        case HOLR_TYAPP: {
            uint64_t nm = 0, k = 0;
            rc = cetta_qdag_get_uleb(&p, end, final, &nm);
            if (rc != 0) return rc;
            rc = cetta_qdag_get_uleb(&p, end, final, &k);
            if (rc != 0) return rc;
            if (nm >= nnames || k > lim->max_operands) return 2;
            uint32_t nk = (uint32_t)k, mbytes = (nk + 7u) >> 3;
            if ((size_t)(end - p) < mbytes) return final ? 2 : 1;
            const uint8_t *masks = p; p += mbytes;
            if ((nk & 7u) && (masks[mbytes - 1u] >> (nk & 7u)) != 0u) return 2;
            if (!qrec_reserve_list(q, nk)) return 3;
            q->nlist = nk;
            uint8_t small_bm[32] = {0};
            uint8_t *bm = nk <= 32u ? small_bm : (uint8_t *)malloc(nk ? nk : 1u);
            if (!bm) return 3;
            for (uint32_t i = 0; i < nk; i++) {
                bm[i] = (masks[i >> 3] >> (i & 7u)) & 1u;
                if (bm[i]) {
                    rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_Y, &p, end, final, &q->list_arg[i]);
                    if (rc != 0) { if (bm != small_bm) free(bm); return rc; }
                }
            }
            bool ok = qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_Y, q->list_arg, bm, nk);
            if (bm != small_bm) free(bm);
            if (!ok) return 2;
            q->uval[0] = nm;
            q->out_sort = HOL_QDAG_SORT_Y;
            break;
        }
        case HOLR_VAR:
        case HOLR_CONST:
            rc = cetta_qdag_get_uleb(&p, end, final, &q->uval[0]);
            if (rc != 0) return rc;
            if (q->uval[0] >= nnames) return 2;
            if (a0_bank) {
                rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_Y, &p, end, final, &q->fixed_arg[0]);
                if (rc != 0) return rc;
            } else {
                uint8_t bm[1] = { 0u };
                if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_Y, &q->fixed_arg[0], bm, 1u)) return 2;
            }
            q->out_sort = HOL_QDAG_SORT_T;
            break;
        case HOLR_COMB:
        case HOLR_ABS:
        case HOLR_TRANS:
        case HOLR_MK_COMB:
        case HOLR_EQ_MP:
        case HOLR_DEDUCT: {
            uint8_t srt = (h1 == HOLR_COMB || h1 == HOLR_ABS) ? HOL_QDAG_SORT_T : HOL_QDAG_SORT_H;
            if (a0_bank) {
                rc = qrec_read_bank(sorts, q, srt, &p, end, final, &q->fixed_arg[0]);
                if (rc != 0) return rc;
            }
            if (a1_bank) {
                rc = qrec_read_bank(sorts, q, srt, &p, end, final, &q->fixed_arg[1]);
                if (rc != 0) return rc;
            }
            uint8_t bm[2] = { a0_bank ? 1u : 0u, a1_bank ? 1u : 0u };
            if (!qrec_resolve_stack_args(sorts, q, srt, q->fixed_arg, bm, 2u)) return 2;
            q->out_sort = srt;
            break;
        }
        case HOLR_ABS_RULE:
            if (a0_bank) {
                rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_T, &p, end, final, &q->fixed_arg[0]);
                if (rc != 0) return rc;
            } else {
                uint8_t bm[1] = { 0u };
                if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_T, &q->fixed_arg[0], bm, 1u)) return 2;
            }
            if (a1_bank) {
                rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_H, &p, end, final, &q->fixed_arg[1]);
                if (rc != 0) return rc;
            } else {
                uint8_t bm[1] = { 0u };
                if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_H, &q->fixed_arg[1], bm, 1u)) return 2;
            }
            q->out_sort = HOL_QDAG_SORT_H;
            break;
        case HOLR_REFL:
        case HOLR_BETA:
        case HOLR_ASSUME:
        case HOLR_NEW_AXIOM:
        case HOLR_NEW_DEFINITION:
            if (a0_bank) {
                rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_T, &p, end, final, &q->fixed_arg[0]);
                if (rc != 0) return rc;
            } else {
                uint8_t bm[1] = { 0u };
                if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_T, &q->fixed_arg[0], bm, 1u)) return 2;
            }
            q->out_sort = HOL_QDAG_SORT_H;
            break;
        case HOLR_INST:
        case HOLR_INST_TYPE: {
            bool is_ty = (h1 == HOLR_INST_TYPE);
            uint64_t np = 0;
            rc = cetta_qdag_get_uleb(&p, end, final, &np);
            if (rc != 0) return rc;
            if (np > lim->max_operands) return 2;
            uint32_t nitems = (uint32_t)(np * 2u);
            uint32_t nbits = nitems + 1u;
            uint32_t mbytes = (nbits + 7u) >> 3;
            if ((size_t)(end - p) < mbytes) return final ? 2 : 1;
            const uint8_t *masks = p; p += mbytes;
            if ((nbits & 7u) && (masks[mbytes - 1u] >> (nbits & 7u)) != 0u) return 2;
            if (!qrec_reserve_list(q, nitems)) return 3;
            q->nlist = nitems;
            uint8_t ps = is_ty ? HOL_QDAG_SORT_Y : HOL_QDAG_SORT_T;
            uint8_t small_bm[32] = {0};
            uint8_t *bm = nitems <= 32u ? small_bm : (uint8_t *)malloc(nitems ? nitems : 1u);
            if (!bm) return 3;
            for (uint32_t i = 0; i < nitems; i++) {
                bm[i] = (masks[i >> 3] >> (i & 7u)) & 1u;
                if (bm[i]) {
                    rc = qrec_read_bank(sorts, q, ps, &p, end, final, &q->list_arg[i]);
                    if (rc != 0) { if (bm != small_bm) free(bm); return rc; }
                }
            }
            bool h_bank = ((masks[nitems >> 3] >> (nitems & 7u)) & 1u) != 0u;
            if (h_bank) {
                rc = qrec_read_bank(sorts, q, HOL_QDAG_SORT_H, &p, end, final, &q->fixed_arg[0]);
                if (rc != 0) { if (bm != small_bm) free(bm); return rc; }
            }
            bool ok = qrec_resolve_stack_args(sorts, q, ps, q->list_arg, bm, nitems);
            if (bm != small_bm) free(bm);
            if (!ok) return 2;
            if (!h_bank) {
                uint8_t hbm[1] = { 0u };
                if (!qrec_resolve_stack_args(sorts, q, HOL_QDAG_SORT_H, &q->fixed_arg[0], hbm, 1u)) return 2;
            }
            q->out_sort = HOL_QDAG_SORT_H;
            break;
        }
        default:
            return 2;
        }
        *pp = p;
        return 0;
    }

    return 2;
}

/* ------------------------------------------------------------------------ */
/* Theorem 2: 1-Pass Static Linear Resource Validator                        */
/* ------------------------------------------------------------------------ */

static void limits_defaults(HolReplayLimits *l, const HolReplayLimits *in) {
    if (in) *l = *in;
    else memset(l, 0, sizeof *l);
    if (!l->max_buffered_bytes) l->max_buffered_bytes = (uint64_t)1 << 30;
    if (!l->max_records) l->max_records = (uint64_t)1 << 40;
    if (!l->max_ids) l->max_ids = (uint64_t)1 << 32;
    if (!l->max_name_bytes) l->max_name_bytes = 1u << 20;
    if (!l->max_operands) l->max_operands = 1u << 20;
}

HolQdagValidateResult hol_qdag_validate(const uint8_t *bytes, size_t len,
                                        bool require_empty_end) {
    HolQdagValidateResult res;
    memset(&res, 0, sizeof res);
    CettaQdagFrameReader fr;
    cetta_qdag_fr_init(&fr, len + 65536u);
    CettaQdagSort s[HOL_QDAG_NSORTS];
    bool sorts_init = false;
    QdagRec qr;
    memset(&qr, 0, sizeof qr);
    HolReplayLimits lim;
    limits_defaults(&lim, NULL);
    uint64_t nnames = 0;

    CettaQdagFrameStatus fst = cetta_qdag_fr_feed(&fr, bytes, len, true);
    if (fst != CETTA_QDAG_FR_OK) {
        res.frame_err = fst;
        res.reason = "frame feed error";
        goto done;
    }

    for (;;) {
        fst = cetta_qdag_fr_pump(&fr);
        if (fst != CETTA_QDAG_FR_OK && fst != CETTA_QDAG_FR_DONE) {
            res.frame_err = fst;
            res.reason = "frame integrity or header error";
            goto done;
        }
        if (!sorts_init && fr.header_done) {
            if (memcmp(fr.hdr.profile_id, hol2_kernel_sha, 32u) != 0 ||
                fr.hdr.nsorts != HOL_QDAG_NSORTS ||
                fr.hdr.policy > HOL_AXIOMS_SEALED) {
                res.frame_err = CETTA_QDAG_FR_ERR_HEADER;
                res.reason = "invalid HOLR v2 profile header";
                goto done;
            }
            bool use_mru = (fr.hdr.flags & CETTA_QDAG_FLAG_MRU32) != 0u;
            for (int i = 0; i < HOL_QDAG_NSORTS; i++)
                cetta_qdag_sort_init(&s[i], fr.hdr.max_stack[i], fr.hdr.max_slots[i], use_mru);
            sorts_init = true;
        }

        const uint8_t *p = fr.pay_buf + fr.pay_pos;
        const uint8_t *end = fr.pay_buf + fr.pay_len;
        bool is_final = (fst == CETTA_QDAG_FR_DONE);

        while (p < end) {
            const uint8_t *rec_start = p;
            int rc = qdag_decode_rec(s, nnames, &lim, &p, end, is_final, &qr);
            if (rc == 1) { p = rec_start; break; }
            if (rc != 0) {
                res.fail_record = res.records;
                res.reason = rc == 3 ? "out of memory" : "malformed record or linear resource violation";
                goto done;
            }
            /* Static commit (Theorem 2: purely syntactic!) */
            for (int i = 0; i < HOL_QDAG_NSORTS; i++) s[i].sp -= qr.pop_cnt[i];
            for (uint32_t i = 0; i < qr.nacc; i++)
                cetta_qdag_bank_commit_access(&s[qr.acc[i].sort], qr.acc[i].slot, qr.acc[i].take);
            if (qr.hol1_op == HOLR_NAME) nnames++;
            for (uint8_t o = 0; o < qr.nout; o++) {
                if (qr.out_mode[o] == HOL_QDAG_OUT_STACK) {
                    if (!cetta_qdag_push(&s[qr.out_sort], CETTA_QDAG_VALID_TOK)) {
                        res.fail_record = res.records;
                        res.reason = "max_stack ceiling exceeded";
                        goto done;
                    }
                } else if (qr.out_mode[o] == HOL_QDAG_OUT_BANK) {
                    if (!cetta_qdag_bank_save(&s[qr.out_sort], CETTA_QDAG_VALID_TOK, NULL)) {
                        res.fail_record = res.records;
                        res.reason = "max_slots ceiling exceeded";
                        goto done;
                    }
                }
            }
            res.records++;
        }
        fr.pay_pos = (size_t)(p - fr.pay_buf);
        if (is_final) {
            if (fr.pay_pos != fr.pay_len) {
                res.fail_record = res.records;
                res.reason = "truncated trailing record in final frame";
                goto done;
            }
            if (res.records != fr.trailer_records) {
                res.fail_record = res.records;
                res.reason = "trailer record_count mismatch";
                goto done;
            }
            if (require_empty_end) {
                for (int i = 0; i < HOL_QDAG_NSORTS; i++) {
                    if (s[i].sp != 0u || s[i].live_slots != 0u) {
                        res.fail_record = res.records;
                        res.reason = "leaked live stack or bank items at END";
                        goto done;
                    }
                }
            }
            for (int i = 0; i < HOL_QDAG_NSORTS; i++) {
                res.peak_stack[i] = s[i].peak_sp;
                res.peak_slots[i] = s[i].peak_slots;
            }
            res.ok = true;
            goto done;
        }
    }

done:
    qrec_free(&qr);
    if (sorts_init) {
        for (int i = 0; i < HOL_QDAG_NSORTS; i++) cetta_qdag_sort_free(&s[i]);
    }
    cetta_qdag_fr_free(&fr);
    return res;
}

/* ------------------------------------------------------------------------ */
/* Streaming HOLR v2 Replay Engine                                           */
/* ------------------------------------------------------------------------ */

static HolReplayState qstop(HolQdagReplay *r, HolReplayState st, HolStatus s, HolReason why) {
    r->state = st;
    r->status = s;
    r->reason = why;
    return st;
}

HolQdagReplay *hol_qdag_replay_new(HolKernel *k, const HolReplayLimits *limits,
                                   HolAxiomPolicy host_policy) {
    if (!k) return NULL;
    HolQdagReplay *r = (HolQdagReplay *)calloc(1, sizeof *r);
    if (!r) return NULL;
    r->k = k;
    limits_defaults(&r->lim, limits);
    cetta_qdag_fr_init(&r->fr, (size_t)r->lim.max_buffered_bytes);
    r->host_policy = (int)host_policy;
    r->env = k->d_eq;
    r->state = HOL_REPLAY_NEED_INPUT;
    if (hk_root_add_minor(k, qdag_roots, qdag_minor_roots, r) < 0) {
        cetta_qdag_fr_free(&r->fr);
        free(r);
        return NULL;
    }
    return r;
}

void hol_qdag_replay_free(HolQdagReplay *r) {
    if (!r) return;
    hk_root_remove(r->k, qdag_roots, r);
    cetta_qdag_fr_free(&r->fr);
    for (int i = 0; i < HOL_QDAG_NSORTS; i++) {
        cetta_qdag_sort_free(&r->s[i]);
        yd_free(&r->yd[i]);
    }
    free(r->names);
    free(r->emit);
    free(r->labels);
    free(r->axioms);
    free(r);
}

HolReplayState hol_qdag_replay_state(const HolQdagReplay *r) { return r->state; }
HolStatus hol_qdag_replay_status(const HolQdagReplay *r) { return r->status; }
HolReason hol_qdag_replay_reason(const HolQdagReplay *r) { return r->reason; }

void hol_qdag_replay_info(const HolQdagReplay *r, HolQdagInfo *out) {
    memset(out, 0, sizeof *out);
    out->records = r->records;
    out->frames_verified = r->fr.frames_verified;
    out->expectations_checked = r->checks;
    out->names = r->nnames;
    out->emitted = r->nemit;
    out->delivered = r->delivered;
    out->failed = r->failed;
    out->use_mru = r->use_mru;
    out->probe_mode = r->probe_mode;
    for (int i = 0; i < HOL_QDAG_NSORTS; i++) {
        out->peak_stack[i] = r->s[i].peak_sp;
        out->peak_slots[i] = r->s[i].peak_slots;
        out->live_stack[i] = r->s[i].sp;
        out->live_slots[i] = r->s[i].live_slots;
    }
}

HolReplayState hol_qdag_replay_feed(HolQdagReplay *r, const void *bytes, size_t n, bool final) {
    if (!r) return HOL_REPLAY_MALFORMED;
    if (r->state == HOL_REPLAY_MALFORMED || r->state == HOL_REPLAY_REFUSED) return r->state;
    if (r->ended && n) return qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_AFTER_END);
    CettaQdagFrameStatus fst = cetta_qdag_fr_feed(&r->fr, bytes, n, final);
    if (fst == CETTA_QDAG_FR_ERR_TRAILING)
        return qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_TRAILING);
    if (fst == CETTA_QDAG_FR_ERR_NOMEM)
        return qstop(r, HOL_REPLAY_RESOURCE, HOL_NOMEM, HOL_R_NOMEM);
    if (fst != CETTA_QDAG_FR_OK)
        return qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_HEADER);
    if (r->state == HOL_REPLAY_NEED_INPUT) r->state = HOL_REPLAY_RUNNING;
    return r->state;
}

static bool map_frame_err(HolQdagReplay *r, CettaQdagFrameStatus fst) {
    switch (fst) {
    case CETTA_QDAG_FR_ERR_MAGIC: qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_MAGIC); return true;
    case CETTA_QDAG_FR_ERR_VERSION: qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_VERSION); return true;
    case CETTA_QDAG_FR_ERR_HASH: qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_CHECKSUM); return true;
    case CETTA_QDAG_FR_ERR_TRUNCATED: qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_TRUNCATED); return true;
    case CETTA_QDAG_FR_ERR_TRAILING: qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_TRAILING); return true;
    case CETTA_QDAG_FR_ERR_LIMIT: qstop(r, HOL_REPLAY_MALFORMED, HOL_LIMIT, HOL_R_STREAM_LIMIT); return true;
    case CETTA_QDAG_FR_ERR_NOMEM: qstop(r, HOL_REPLAY_RESOURCE, HOL_NOMEM, HOL_R_NOMEM); return true;
    default: qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_HEADER); return true;
    }
}

static int qdag_sequent_matches(HolKernel *k, HolThm *th, HolTerm **hyps, uint32_t nh,
                                HolTerm *concl, bool alpha) {
    if (!alpha) {
        if (th->nhyps != nh || !hk_tm_equal(k, th->concl, concl)) return 0;
        for (uint32_t i = 0; i < nh; i++)
            if (!hk_tm_equal(k, th->hyps[i], hyps[i])) return 0;
        return 1;
    }
    /* Fast path: exact structural match implies alpha-equivalence. */
    if (th->nhyps == nh && hk_tm_equal(k, th->concl, concl)) {
        bool all = true;
        for (uint32_t i = 0; i < nh; i++) {
            if (!hk_tm_equal(k, th->hyps[i], hyps[i])) { all = false; break; }
        }
        if (all) return 1;
    }
    int c = 0;
    if (hk_alphaorder(k, th->concl, concl, &c) < 0) return -1;
    if (c) return 0;
    for (int dir = 0; dir < 2; dir++) {
        uint32_t na = dir ? nh : th->nhyps, nb = dir ? th->nhyps : nh;
        for (uint32_t i = 0; i < na; i++) {
            HolTerm *x = dir ? hyps[i] : th->hyps[i];
            bool found = false;
            for (uint32_t j = 0; j < nb && !found; j++) {
                HolTerm *y = dir ? th->hyps[j] : hyps[j];
                if (hk_alphaorder(k, x, y, &c) < 0) return -1;
                found = (c == 0);
            }
            if (!found) return 0;
        }
    }
    return 1;
}

static int qdag_axioms_match(HolThm *th, HolThm *const *listed, uint32_t n) {
    uint32_t nd = th->deps ? th->deps->n : 0u;
    if (n != nd) return 0;
    for (uint32_t i = 0; i < n; i++) {
        HolThm *a = listed[i];
        if (!a || !a->deps || a->deps->n != 1u ||
            a->deps->ax[0]->kind != HOL_DECL_AXIOM || a->deps->ax[0]->thm != a)
            return 0;
        HolDecl *d = a->deps->ax[0];
        /* Reject duplicates in listed */
        for (uint32_t j = 0; j < i; j++) {
            if (listed[j]->deps->ax[0] == d) return 0;
        }
        /* Must appear in th->deps */
        bool found = false;
        for (uint32_t j = 0; j < nd; j++) {
            if (th->deps->ax[j] == d) { found = true; break; }
        }
        if (!found) return 0;
    }
    return 1;
}

static inline void qdag_check_gc(HolKernel *k) {
    if (HOL_UNLIKELY(k->nursery_ptr >= k->nursery_soft_end && k->nursery_cur != NULL))
        (void)hk_minor_gc(k, true);
    else if (HOL_UNLIKELY(k->bytes_since_gc > k->gc_threshold &&
                          k->bytes_since_gc * 3u > k->bytes_live * 2u))
        hol_gc(k);
}

static inline void qdag_prep_kernel(HolKernel *k) {
    if (HOL_UNLIKELY(k->memo_ctx == UINT32_MAX)) hk_begin_call(k);
    else {
        k->fuel = k->fuel_per_call;
        k->tick = 1024u;
    }
}

/* Safe linear-theorem recycling helper: frees consumed linear theorems that
 * are NOT the produced output and were not exported into env/emit/labels. */
static inline void qdag_maybe_free_thm(HolKernel *k, HolThm *th, void *out0, void *out1) {
    if (th && (void *)th != CETTA_QDAG_FAILED &&
        (void *)th != out0 && (void *)th != out1 &&
        (th->flags & HOL_THMF_LINEAR)) {
        hk_free_thm_linear_fast(k, th);
    }
}

/* Reserve output storage before executing a record so commit cannot fail. */
static bool qdag_reserve_outputs(HolQdagReplay *r, const QdagRec *q) {
    if (q->hol1_op == HOLR_NAME) {
        if (r->nnames == r->capnames) {
            size_t nc = r->capnames ? r->capnames * 2u : 256u;
            HolName *nn = (HolName *)realloc(r->names, nc * sizeof(HolName));
            if (!nn) return false;
            r->names = nn;
            r->capnames = nc;
        }
    } else if (q->hol1_op == HOLR_EMIT) {
        if (r->nemit == r->capemit) {
            size_t nc = r->capemit ? r->capemit * 2u : 64u;
            HolThm **ne = (HolThm **)realloc(r->emit, nc * sizeof(HolThm *));
            if (!ne) return false;
            r->emit = ne;
            r->capemit = nc;
        }
    } else if (q->hol1_op == HOLR_LABEL) {
        if (r->nlabels == r->caplabels) {
            size_t nc = r->caplabels ? r->caplabels * 2u : 64u;
            QdagLabel *nl = (QdagLabel *)realloc(r->labels, nc * sizeof(QdagLabel));
            if (!nl) return false;
            r->labels = nl;
            r->caplabels = nc;
        }
    } else if (q->hol1_op == HOLR_NEW_AXIOM) {
        if (r->naxioms == r->capaxioms) {
            size_t nc = r->capaxioms ? r->capaxioms * 2u : 16u;
            HolDecl **na = (HolDecl **)realloc(r->axioms, nc * sizeof(HolDecl *));
            if (!na) return false;
            r->axioms = na;
            r->capaxioms = nc;
        }
    }
    if (q->nout > 0u) {
        CettaQdagSort *sp = &r->s[q->out_sort];
        uint32_t need_stk = 0, need_bnk = 0;
        for (uint8_t o = 0; o < q->nout; o++) {
            if (q->out_mode[o] == HOL_QDAG_OUT_STACK) need_stk++;
            else if (q->out_mode[o] == HOL_QDAG_OUT_BANK) need_bnk++;
        }
        if (need_stk) {
            uint32_t post_sp = sp->sp - q->pop_cnt[q->out_sort] + need_stk;
            if (!cetta_qdag_sort_reserve_stk(sp, post_sp)) return false;
        }
        if (need_bnk) {
            uint32_t takes_out = 0;
            for (uint32_t i = 0; i < q->nacc; i++) {
                if (q->acc[i].sort == q->out_sort && q->acc[i].take) takes_out++;
            }
            uint32_t free_at_save = (sp->next_fresh - sp->live_slots) + takes_out;
            uint32_t fresh_need = need_bnk > free_at_save ? (need_bnk - free_at_save) : 0u;
            if (fresh_need > 0u) {
                uint32_t target = sp->next_fresh + fresh_need;
                if (!cetta_qdag_sort_reserve_bank(sp, target)) return false;
                if (!yd_ensure(&r->yd[q->out_sort], sp->cap_slots)) return false;
            }
        }
    }
    return true;
}

static inline void qdag_store_output(HolQdagReplay *r, uint8_t sort, uint8_t mode, void *val) {
    if (mode == HOL_QDAG_OUT_DISCARD) {
        if (sort == HOL_QDAG_SORT_H && val && val != CETTA_QDAG_FAILED) {
            HolThm *th = (HolThm *)val;
            if (th->flags & HOL_THMF_LINEAR) hk_free_thm_linear_fast(r->k, th);
        }
        return;
    }
    if (mode == HOL_QDAG_OUT_STACK) {
        (void)cetta_qdag_push(&r->s[sort], val);
        return;
    }
    uint32_t slot = 0;
    (void)cetta_qdag_bank_save(&r->s[sort], val, &slot);
    if (val != CETTA_QDAG_FAILED) {
        if (sort == HOL_QDAG_SORT_T && (((HolTerm *)val)->flags & HOL_TMF_NURSERY))
            yd_mark(&r->yd[HOL_QDAG_SORT_T], slot);
        else if (sort == HOL_QDAG_SORT_H && (((HolThm *)val)->flags & HOL_THMF_YOUNG))
            yd_mark(&r->yd[HOL_QDAG_SORT_H], slot);
    }
}

/* Executes one decoded Q-DAG record atomically.
 * Returns: 0 = committed, 1 = refused (strict), 2 = malformed, 3 = resource. */
static int qdag_exec_commit(HolQdagReplay *r, const QdagRec *q) {
    HolKernel *k = r->k;
    if (!qdag_reserve_outputs(r, q)) {
        qstop(r, HOL_REPLAY_RESOURCE, HOL_NOMEM, HOL_R_NOMEM);
        return 3;
    }

    /* Probe mode DEPFAIL: an operand was CETTA_QDAG_FAILED. */
    if (HOL_UNLIKELY(q->has_failed_in)) {
        if (!r->probe_mode) {
            qstop(r, HOL_REPLAY_REFUSED, HOL_REFUSED, HOL_R_STREAM_FAILED_REF);
            return 1;
        }
        for (int i = 0; i < HOL_QDAG_NSORTS; i++) r->s[i].sp -= q->pop_cnt[i];
        for (uint32_t i = 0; i < q->nacc; i++)
            cetta_qdag_bank_commit_access(&r->s[q->acc[i].sort], q->acc[i].slot, q->acc[i].take);
        for (uint8_t o = 0; o < q->nout; o++)
            qdag_store_output(r, q->out_sort, q->out_mode[o], CETTA_QDAG_FAILED);
        r->failed++;
        r->last_refused = true;
        r->records++;
        return 0;
    }

    hk_clear(k);
    qdag_prep_kernel(k);

    void *out[2] = { NULL, NULL };
    HolDecl *new_env = NULL;
    HolName new_name = 0;
    bool ok = true;
    bool is_check_fail = false;
    bool linear_result = false; /* freshly produced rule theorem eligible for HOL_THMF_LINEAR */

    switch (q->hol1_op) {
    case HOLR_NAME:
        new_name = hk_name_intern(k, (const char *)q->name_bytes, (size_t)q->name_len);
        ok = (new_name != 0);
        break;
    case HOLR_TYVAR:
        out[0] = hk_ty_var(k, r->names[q->uval[0]]);
        ok = (out[0] != NULL);
        break;
    case HOLR_TYAPP:
        out[0] = hk_mk_type_in(k, r->env, r->names[q->uval[0]],
                               q->nlist ? (HolType *const *)q->list_arg : NULL, q->nlist);
        ok = (out[0] != NULL);
        break;
    case HOLR_VAR:
        out[0] = hk_tm_var(k, r->names[q->uval[0]], (HolType *)q->fixed_arg[0]);
        ok = (out[0] != NULL);
        break;
    case HOLR_CONST:
        out[0] = hk_mk_const_at(k, r->env, r->names[q->uval[0]], (HolType *)q->fixed_arg[0]);
        ok = (out[0] != NULL);
        break;
    case HOLR_COMB:
        out[0] = hk_tm_comb(k, (HolTerm *)q->fixed_arg[0], (HolTerm *)q->fixed_arg[1]);
        ok = (out[0] != NULL);
        break;
    case HOLR_ABS:
        out[0] = hk_tm_abs(k, (HolTerm *)q->fixed_arg[0], (HolTerm *)q->fixed_arg[1]);
        ok = (out[0] != NULL);
        break;
    case HOLR_REFL:
        out[0] = hk_REFL(k, (HolTerm *)q->fixed_arg[0]);
        ok = (out[0] != NULL);
        linear_result = ok;
        break;
    case HOLR_TRANS:
        out[0] = hk_TRANS(k, (HolThm *)q->fixed_arg[0], (HolThm *)q->fixed_arg[1]);
        ok = (out[0] != NULL);
        linear_result = ok;
        break;
    case HOLR_MK_COMB:
        out[0] = hk_MK_COMB(k, (HolThm *)q->fixed_arg[0], (HolThm *)q->fixed_arg[1]);
        ok = (out[0] != NULL);
        linear_result = ok;
        break;
    case HOLR_ABS_RULE:
        out[0] = hk_ABS(k, (HolTerm *)q->fixed_arg[0], (HolThm *)q->fixed_arg[1]);
        ok = (out[0] != NULL);
        linear_result = ok;
        break;
    case HOLR_BETA:
        out[0] = hk_BETA(k, (HolTerm *)q->fixed_arg[0]);
        ok = (out[0] != NULL);
        linear_result = ok;
        break;
    case HOLR_ASSUME:
        out[0] = hk_ASSUME(k, (HolTerm *)q->fixed_arg[0]);
        ok = (out[0] != NULL);
        linear_result = ok;
        break;
    case HOLR_EQ_MP:
        out[0] = hk_EQ_MP(k, (HolThm *)q->fixed_arg[0], (HolThm *)q->fixed_arg[1]);
        ok = (out[0] != NULL);
        linear_result = ok;
        break;
    case HOLR_DEDUCT:
        out[0] = hk_DEDUCT_ANTISYM_RULE(k, (HolThm *)q->fixed_arg[0], (HolThm *)q->fixed_arg[1]);
        ok = (out[0] != NULL);
        linear_result = ok;
        break;
    case HOLR_INST_TYPE: {
        uint32_t np = q->nlist >> 1;
        HolTyPair small[16];
        HolTyPair *pairs = np <= 16u ? small : (HolTyPair *)malloc((size_t)np * sizeof(HolTyPair));
        if (!pairs) { qstop(r, HOL_REPLAY_RESOURCE, HOL_NOMEM, HOL_R_NOMEM); return 3; }
        for (uint32_t i = 0; i < np; i++) {
            pairs[i].repl = (HolType *)q->list_arg[2u * i];
            pairs[i].key  = (HolType *)q->list_arg[2u * i + 1u];
        }
        out[0] = hk_INST_TYPE(k, np ? pairs : NULL, np, (HolThm *)q->fixed_arg[0]);
        if (pairs != small) free(pairs);
        ok = (out[0] != NULL);
        linear_result = ok && (out[0] != q->fixed_arg[0]);
        break;
    }
    case HOLR_INST: {
        uint32_t np = q->nlist >> 1;
        HolTmPair small[16];
        HolTmPair *pairs = np <= 16u ? small : (HolTmPair *)malloc((size_t)np * sizeof(HolTmPair));
        if (!pairs) { qstop(r, HOL_REPLAY_RESOURCE, HOL_NOMEM, HOL_R_NOMEM); return 3; }
        for (uint32_t i = 0; i < np; i++) {
            pairs[i].t = (HolTerm *)q->list_arg[2u * i];
            pairs[i].x = (HolTerm *)q->list_arg[2u * i + 1u];
        }
        out[0] = hk_INST(k, np ? pairs : NULL, np, (HolThm *)q->fixed_arg[0]);
        if (pairs != small) free(pairs);
        ok = (out[0] != NULL);
        linear_result = ok && (out[0] != q->fixed_arg[0]);
        break;
    }
    case HOLR_NEW_TYPE:
        new_env = hk_env_new_type(k, r->env, r->names[q->uval[0]], (uint32_t)q->uval[1]);
        ok = (new_env != NULL);
        break;
    case HOLR_NEW_CONSTANT:
        new_env = hk_env_new_constant(k, r->env, r->names[q->uval[0]], (HolType *)q->fixed_arg[0]);
        ok = (new_env != NULL);
        break;
    case HOLR_NEW_AXIOM:
    case HOLR_NEW_DEFINITION: {
        HolThm *th = NULL;
        new_env = (q->hol1_op == HOLR_NEW_AXIOM)
                      ? hk_env_new_axiom(k, r->env, (HolTerm *)q->fixed_arg[0], &th)
                      : hk_env_new_definition(k, r->env, (HolTerm *)q->fixed_arg[0], &th);
        out[0] = new_env ? th : NULL;
        ok = (new_env != NULL);
        break;
    }
    case HOLR_NEW_TYPEDEF: {
        HolThm *t0 = NULL, *t1 = NULL;
        ((HolThm *)q->fixed_arg[0])->flags &= (uint8_t)~HOL_THMF_LINEAR;
        new_env = hk_env_new_type_definition(k, r->env,
                                              r->names[q->uval[0]], r->names[q->uval[1]],
                                              r->names[q->uval[2]], (HolThm *)q->fixed_arg[0],
                                              &t0, &t1);
        out[0] = new_env ? t0 : NULL;
        out[1] = new_env ? t1 : NULL;
        ok = (new_env != NULL);
        break;
    }
    case HOLR_POLICY:
        if ((int)q->uval[0] > r->env->policy) {
            new_env = hk_env_set_policy(k, r->env, (int)q->uval[0]);
            ok = (new_env != NULL);
        }
        break;
    case HOLR_EXPECT:
    case HOLR_EXPECT_ALPHA: {
        uint32_t nh = q->nlist - 1u;
        int m = qdag_sequent_matches(k, (HolThm *)q->fixed_arg[0],
                                     nh ? (HolTerm **)q->list_arg : NULL, nh,
                                     (HolTerm *)q->list_arg[nh],
                                     q->hol1_op == HOLR_EXPECT_ALPHA);
        if (m < 0) { qstop(r, HOL_REPLAY_RESOURCE, k->status ? k->status : HOL_NOMEM, k->reason); return 3; }
        if (!m) { ok = false; is_check_fail = true; }
        else r->checks++;
        break;
    }
    case HOLR_EXPECT_AXIOMS: {
        int m = qdag_axioms_match((HolThm *)q->fixed_arg[0],
                                  q->nlist ? (HolThm *const *)q->list_arg : NULL, q->nlist);
        if (!m) { ok = false; is_check_fail = true; }
        else r->checks++;
        break;
    }
    case HOLR_EXPECT_REFUSED:
        if (!r->last_refused) { ok = false; is_check_fail = true; }
        else r->checks++;
        break;
    case HOLR_LABEL:
    case HOLR_EMIT:
    case HOL2_NOP:
        break;
    default:
        qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_OPCODE);
        return 2;
    }

    if (HOL_UNLIKELY(!ok)) {
        if (!is_check_fail &&
            k->status != HOL_REFUSED && k->status != HOL_POLICY && k->status != HOL_FOREIGN) {
            if (k->status == HOL_MALFORMED || k->status == HOL_STALE) {
                qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, k->reason);
                return 2;
            }
            qstop(r, HOL_REPLAY_RESOURCE, k->status ? k->status : HOL_NOMEM,
                  k->reason ? k->reason : HOL_R_NOMEM);
            return 3;
        }
        if (!r->probe_mode) {
            qstop(r, HOL_REPLAY_REFUSED,
                  is_check_fail ? HOL_REFUSED : (k->status ? k->status : HOL_REFUSED),
                  is_check_fail ? HOL_R_STREAM_EXPECT : k->reason);
            return 1;
        }
        if (is_check_fail) {
            /* Probe-mode CHECK-FAILED (matches hol_stream.c e=5): commit pops
             * and bank accesses, increment checks + failed + records, reset
             * last_refused = false (distinct from logical REFUSED/DEPFAIL!),
             * and continue replay. */
            for (int i = 0; i < HOL_QDAG_NSORTS; i++) r->s[i].sp -= q->pop_cnt[i];
            for (uint32_t i = 0; i < q->nacc; i++)
                cetta_qdag_bank_commit_access(&r->s[q->acc[i].sort], q->acc[i].slot, q->acc[i].take);
            r->checks++;
            r->failed++;
            r->last_refused = false;
            r->records++;
            return 0;
        }
        /* Probe-mode logical refusal: commit FAILED sentinel to all output ports. */
        for (int i = 0; i < HOL_QDAG_NSORTS; i++) r->s[i].sp -= q->pop_cnt[i];
        for (uint32_t i = 0; i < q->nacc; i++)
            cetta_qdag_bank_commit_access(&r->s[q->acc[i].sort], q->acc[i].slot, q->acc[i].take);
        for (uint8_t o = 0; o < q->nout; o++)
            qdag_store_output(r, q->out_sort, q->out_mode[o], CETTA_QDAG_FAILED);
        r->failed++;
        r->last_refused = true;
        r->records++;
        return 0;
    }

    /* Atomic Commit (cannot fail!) */
    /* Mark eligible fresh rule theorem as linear for fast recycling on POP/TAKE
     * only in strict native-oracle mode without external proof procedures. */
    if (linear_result && out[0]) {
        HolThm *th = (HolThm *)out[0];
        if (!k->journal_on && !r->probe_mode &&
            k->kernel_mode == RC_KERNEL_NATIVE_ORACLE &&
            !k->procedure && !k->compare_proofs &&
            th->nhyps <= HOL_THM_WIDE_MAX_HYPS)
            th->flags |= HOL_THMF_LINEAR;
    }

    /* Capture consumed theorem pointers before mutating stack/bank so we can
     * recycle any linear theorems safely after commit. */
    HolThm *free_thms[4];
    uint32_t nfree = 0;
    if (q->hol1_op == HOLR_EMIT) {
        HolThm *eth = (HolThm *)q->fixed_arg[0];
        eth->flags &= (uint8_t)~HOL_THMF_LINEAR;
        r->emit[r->nemit++] = eth;
    } else if (q->hol1_op == HOLR_LABEL) {
        HolThm *lth = (HolThm *)q->fixed_arg[0];
        lth->flags &= (uint8_t)~HOL_THMF_LINEAR;
        r->labels[r->nlabels].obj = lth;
        r->labels[r->nlabels].name = r->names[q->uval[0]];
        r->nlabels++;
    } else if (!k->journal_on && !r->probe_mode) {
        /* Collect popped linear theorems on S_H */
        uint32_t ph = q->pop_cnt[HOL_QDAG_SORT_H];
        for (uint32_t i = 0; i < ph && nfree < 4u; i++) {
            HolThm *th = (HolThm *)r->s[HOL_QDAG_SORT_H].stk[r->s[HOL_QDAG_SORT_H].sp - 1u - i];
            free_thms[nfree++] = th;
        }
        /* Collect TAKE'd bank theorems on B_H */
        for (uint32_t i = 0; i < q->nacc && nfree < 4u; i++) {
            if (q->acc[i].sort == HOL_QDAG_SORT_H && q->acc[i].take) {
                HolThm *th = (HolThm *)r->s[HOL_QDAG_SORT_H].slots[q->acc[i].slot];
                free_thms[nfree++] = th;
            }
        }
    }

    for (int i = 0; i < HOL_QDAG_NSORTS; i++) r->s[i].sp -= q->pop_cnt[i];
    for (uint32_t i = 0; i < q->nacc; i++)
        cetta_qdag_bank_commit_access(&r->s[q->acc[i].sort], q->acc[i].slot, q->acc[i].take);

    if (q->hol1_op == HOLR_NAME) r->names[r->nnames++] = new_name;
    if (new_env) {
        r->env = new_env;
        if (q->hol1_op == HOLR_NEW_AXIOM) r->axioms[r->naxioms++] = new_env;
    }
    for (uint8_t o = 0; o < q->nout; o++)
        qdag_store_output(r, q->out_sort, q->out_mode[o], out[o]);

    for (uint32_t i = 0; i < nfree; i++)
        qdag_maybe_free_thm(k, free_thms[i], out[0], out[1]);

    r->last_refused = false;
    r->records++;
    return 0;
}

/* ------------------------------------------------------------------------ */
/* Fast native inner-loop helpers (mru=0, strict native oracle, non-journal) */
/* ------------------------------------------------------------------------ */

HOL_ALWAYS_INLINE bool qdag_fast_uleb3(const uint8_t **pp, uint32_t *out) {
    const uint8_t *p = *pp;
    uint8_t b0 = p[0];
    if (b0 < 0x80u) { *pp = p + 1; *out = b0; return true; }
    uint8_t b1 = p[1];
    if (b1 < 0x80u) {
        if (HOL_UNLIKELY(b1 == 0u)) return false;
        *pp = p + 2;
        *out = (uint32_t)(b0 & 0x7fu) | ((uint32_t)b1 << 7);
        return true;
    }
    uint8_t b2 = p[2];
    if (HOL_LIKELY(b2 < 0x80u)) {
        if (HOL_UNLIKELY(b2 == 0u)) return false;
        *pp = p + 3;
        *out = (uint32_t)(b0 & 0x7fu) | ((uint32_t)(b1 & 0x7fu) << 7) | ((uint32_t)b2 << 14);
        return true;
    }
    uint8_t b3 = p[3];
    if (HOL_LIKELY(b3 < 0x80u)) {
        if (HOL_UNLIKELY(b3 == 0u)) return false;
        *pp = p + 4;
        *out = (uint32_t)(b0 & 0x7fu) | ((uint32_t)(b1 & 0x7fu) << 7) |
               ((uint32_t)(b2 & 0x7fu) << 14) | ((uint32_t)b3 << 21);
        return true;
    }
    return false;
}

HOL_ALWAYS_INLINE bool qdag_fast_ref(const uint8_t **pp, uint32_t *slot_out, bool *take_out) {
    uint32_t v;
    if (HOL_UNLIKELY(!qdag_fast_uleb3(pp, &v))) return false;
    *slot_out = v >> 1;
    *take_out = (v & 1u) != 0u;
    return true;
}

HOL_ALWAYS_INLINE void qdag_fast_take_nomru(CettaQdagSort *s, uint32_t slot) {
    s->slots[slot] = NULL;
    uint32_t i0 = slot >> 6;
    uint64_t prev0 = s->l0[i0];
    s->l0[i0] = prev0 | (1ULL << (slot & 63u));
    if (i0 < s->hint_w0) s->hint_w0 = i0;
    if (HOL_UNLIKELY(prev0 == 0ULL)) {
        uint32_t i1 = i0 >> 6;
        uint32_t i2 = i1 >> 6;
        s->l1[i1] |= (1ULL << (i0 & 63u));
        s->l2[i2] |= (1ULL << (i1 & 63u));
    }
    s->live_slots--;
}

/* Precondition: caller checked bank has a free slot or next_fresh < cap_slots
 * (and < max_slots if bounded), and yd covers cap_slots. */
HOL_ALWAYS_INLINE uint32_t qdag_fast_save_nomru(CettaQdagSort *s, void *val) {
    uint32_t hw = s->hint_w0;
    if (HOL_LIKELY(hw < s->w0)) {
        uint64_t m0 = s->l0[hw];
        if (HOL_LIKELY(m0 != 0ULL)) {
            unsigned b0 = cetta_qdag_ctz64(m0);
            uint32_t slot = (hw << 6) | b0;
            m0 &= m0 - 1ULL;
            s->l0[hw] = m0;
            if (HOL_UNLIKELY(m0 == 0ULL)) {
                uint32_t i1 = hw >> 6;
                uint32_t i2 = i1 >> 6;
                uint64_t m1 = s->l1[i1] & ~(1ULL << (hw & 63u));
                s->l1[i1] = m1;
                if (!m1) s->l2[i2] &= ~(1ULL << (i1 & 63u));
                s->hint_w0 = hw + 1u;
            }
            s->slots[slot] = val;
            s->live_slots++;
            return slot;
        }
    }
    for (uint32_t i2 = hw >> 12; i2 < s->w2; i2++) {
        uint64_t m2 = s->l2[i2];
        if (!m2) continue;
        unsigned b2 = cetta_qdag_ctz64(m2);
        uint32_t i1 = (i2 << 6) | b2;
        uint64_t m1 = s->l1[i1];
        unsigned b1 = cetta_qdag_ctz64(m1);
        uint32_t i0 = (i1 << 6) | b1;
        uint64_t m0 = s->l0[i0];
        unsigned b0 = cetta_qdag_ctz64(m0);
        uint32_t slot = (i0 << 6) | b0;
        m0 &= m0 - 1ULL;
        s->l0[i0] = m0;
        if (!m0) {
            m1 &= ~(1ULL << b1);
            s->l1[i1] = m1;
            if (!m1) s->l2[i2] &= ~(1ULL << b2);
            s->hint_w0 = i0 + 1u;
        } else {
            s->hint_w0 = i0;
        }
        s->slots[slot] = val;
        s->live_slots++;
        return slot;
    }
    s->hint_w0 = s->w0;
    uint32_t slot = s->next_fresh++;
    if (slot + 1u > s->peak_slots) s->peak_slots = slot + 1u;
    s->slots[slot] = val;
    s->live_slots++;
    return slot;
}

HOL_ALWAYS_INLINE bool qdag_fast_can_save(const CettaQdagSort *s, uint32_t takes_out) {
    if (s->live_slots < s->next_fresh + takes_out) return true;
    return s->next_fresh < s->cap_slots && (!s->max_slots || s->next_fresh < s->max_slots);
}

HOL_ALWAYS_INLINE bool qdag_fast_can_push(const CettaQdagSort *s, uint32_t pops_out) {
    uint32_t sp_after = s->sp - pops_out;
    return sp_after < s->cap_stk && (!s->max_stk || sp_after < s->max_stk);
}

/* Generation-aware pointer canonicalization when *thm_slot and exp_tm are
 * structurally identical (hk_tm_equal == true). Prefers the tenured (non-nursery)
 * node to avoid minor-GC promotions and yd_mark traffic, and updates a KEEP slot
 * so future comparisons hit O(1) pointer identity. */
HOL_ALWAYS_INLINE void qdag_canon_pair(HolQdagReplay *r, HolTerm **thm_slot, HolTerm *exp_tm,
                                       bool is_keep, uint32_t tsl, CettaQdagSort *st) {
    HolTerm *ht = *thm_slot;
    if (ht == exp_tm) return;
    if (!(exp_tm->flags & HOL_TMF_NURSERY) && (ht->flags & HOL_TMF_NURSERY)) {
        exp_tm->flags |= HOL_TMF_SHARED;
        *thm_slot = exp_tm;
    } else if (is_keep && st->slots[tsl] != NULL) {
        ht->flags |= HOL_TMF_SHARED;
        st->slots[tsl] = ht;
        if (ht->flags & HOL_TMF_NURSERY) yd_mark(&r->yd[HOL_QDAG_SORT_T], tsl);
    }
}

/* Fast EXPECT_ALPHA for nh=1..32 (h0 already decoded once in qdag_fast_loop!).
 * Handles both exact structural match AND alpha-equivalent fallback directly
 * inside the fast path so EXPECT_ALPHA never falls out to slow decode. */
static HOL_NOINLINE bool qdag_fast_expect_alpha_multi(HolQdagReplay *r, HolKernel *k,
                                                      uint8_t om, HolThm *h0,
                                                      uint32_t hsl, bool htk,
                                                      const uint8_t **pp,
                                                      const uint8_t *end) {
    const uint8_t *p = *pp;
    CettaQdagSort *st = &r->s[HOL_QDAG_SORT_T];
    CettaQdagSort *sh = &r->s[HOL_QDAG_SORT_H];
    uint32_t nh = 0;
    if (HOL_UNLIKELY(!qdag_fast_uleb3(&p, &nh) || nh > 32u || nh > r->lim.max_operands))
        return false;
    uint32_t nitems = nh + 1u;
    uint32_t mbytes = (nitems + 7u) >> 3;
    if (HOL_UNLIKELY((size_t)(end - p) < (size_t)mbytes + (size_t)nitems * 4u))
        return false;
    const uint8_t *masks = p;
    p += mbytes;
    if ((nitems & 7u) && (masks[mbytes - 1u] >> (nitems & 7u)) != 0u) return false;
    HolTerm *tm_args[33];
    uint32_t take_sl[33];
    uint32_t keep_sl[33];
    uint8_t keep_item[33];
    uint32_t n_takes = 0, n_keeps = 0, pop_t = 0;
    for (uint32_t i = 0; i < nitems; i++) {
        if ((masks[i >> 3] >> (i & 7u)) & 1u) {
            uint32_t sl;
            bool tk;
            HolTerm *tv;
            if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl, &tk) ||
                             sl >= st->next_fresh || !(tv = (HolTerm *)st->slots[sl])))
                return false;
            if (HOL_UNLIKELY(n_takes != 0u)) {
                for (uint32_t j = 0; j < n_takes; j++) {
                    if (take_sl[j] == sl) return false;
                }
            }
            if (tk) {
                take_sl[n_takes++] = sl;
            } else {
                keep_sl[n_keeps] = sl;
                keep_item[n_keeps] = (uint8_t)i;
                n_keeps++;
            }
            tm_args[i] = tv;
        } else {
            pop_t++;
        }
    }
    if (HOL_UNLIKELY(st->sp < pop_t)) return false;
    uint32_t cur = st->sp;
    for (uint32_t idx = nitems; idx > 0u; idx--) {
        uint32_t i = idx - 1u;
        if (!((masks[i >> 3] >> (i & 7u)) & 1u)) tm_args[i] = (HolTerm *)st->stk[--cur];
    }

    bool any_diff = (h0->concl != tm_args[nh]);
    bool struct_ok = (h0->nhyps == nh && (!any_diff || hk_tm_equal(k, h0->concl, tm_args[nh])));
    uint8_t matched_idx[32];
    if (HOL_LIKELY(struct_ok)) {
        uint64_t used = 0ULL;
        for (uint32_t i = 0; i < nh; i++) {
            HolTerm *hi = h0->hyps[i], *ti = tm_args[i];
            if (!(used & (1ULL << i))) {
                if (hi == ti) {
                    used |= 1ULL << i;
                    matched_idx[i] = (uint8_t)i;
                    continue;
                }
                if (hk_tm_equal(k, hi, ti)) {
                    used |= 1ULL << i;
                    matched_idx[i] = (uint8_t)i;
                    any_diff = true;
                    continue;
                }
            }
            bool found = false;
            for (uint32_t j = 0; j < nh; j++) {
                if ((used & (1ULL << j)) == 0ULL &&
                    hk_tm_equal(k, h0->hyps[j], ti)) {
                    used |= 1ULL << j;
                    matched_idx[i] = (uint8_t)j;
                    if (h0->hyps[j] != ti) any_diff = true;
                    found = true;
                    break;
                }
            }
            if (HOL_UNLIKELY(!found)) { struct_ok = false; break; }
        }
    }
    if (HOL_UNLIKELY(!struct_ok)) {
        /* Exact alpha-equivalence check (handles bound-variable renaming or duplicate hyps). */
        qdag_prep_kernel(k);
        int m = qdag_sequent_matches(k, h0, nh ? tm_args : NULL, nh, tm_args[nh], true);
        if (HOL_UNLIKELY(m <= 0)) return false;
    }

    if (om == HOL_QDAG_OBS_POP) sh->sp--;
    else if (om == HOL_QDAG_OBS_BANK && htk) qdag_fast_take_nomru(sh, hsl);
    st->sp = cur;
    for (uint32_t j = 0; j < n_takes; j++)
        qdag_fast_take_nomru(st, take_sl[j]);
    bool keep_thm = (om == HOL_QDAG_OBS_BORROW) || (om == HOL_QDAG_OBS_BANK && !htk);
    if (HOL_LIKELY(struct_ok) && any_diff) {
        if (keep_thm) {
            if (h0->concl != tm_args[nh] &&
                !(tm_args[nh]->flags & HOL_TMF_NURSERY) && (h0->concl->flags & HOL_TMF_NURSERY)) {
                tm_args[nh]->flags |= HOL_TMF_SHARED;
                h0->concl = tm_args[nh];
            }
            for (uint32_t i = 0; i < nh; i++) {
                uint8_t hi = matched_idx[i];
                if (h0->hyps[hi] != tm_args[i] &&
                    !(tm_args[i]->flags & HOL_TMF_NURSERY) && (h0->hyps[hi]->flags & HOL_TMF_NURSERY)) {
                    tm_args[i]->flags |= HOL_TMF_SHARED;
                    h0->hyps[hi] = tm_args[i];
                }
            }
        }
        for (uint32_t j = 0; j < n_keeps; j++) {
            uint32_t sl = keep_sl[j];
            if (st->slots[sl] != NULL) {
                uint8_t it = keep_item[j];
                HolTerm *canon = (it == nh) ? h0->concl : h0->hyps[matched_idx[it]];
                if (tm_args[it] != canon) {
                    canon->flags |= HOL_TMF_SHARED;
                    st->slots[sl] = canon;
                    if (canon->flags & HOL_TMF_NURSERY) yd_mark(&r->yd[HOL_QDAG_SORT_T], sl);
                }
            }
        }
    }
    if (!keep_thm) qdag_maybe_free_thm(k, h0, NULL, NULL);
    r->checks++;
    *pp = p;
    return true;
}

static HOL_NOINLINE bool qdag_fast_inst_small(HolQdagReplay *r, HolKernel *k,
                                              uint8_t op, const uint8_t **pp) {
    const uint8_t *p = *pp;
    CettaQdagSort *st = &r->s[HOL_QDAG_SORT_T];
    CettaQdagSort *sh = &r->s[HOL_QDAG_SORT_H];
    uint32_t np = ((uint32_t)(op - 0x60u) >> 1) + 1u;
    bool sv = (op & 1u) != 0u;
    uint8_t mask = *p++;
    uint32_t nitems = np * 2u;
    if (HOL_UNLIKELY((mask >> (nitems + 1u)) != 0u)) return false;
    void *tm_args[6];
    uint32_t take_sl[6];
    uint32_t n_takes = 0, pop_t = 0;
    for (uint32_t i = 0; i < nitems; i++) {
        if ((mask >> i) & 1u) {
            uint32_t sl;
            bool tk;
            void *tv;
            if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl, &tk) ||
                             sl >= st->next_fresh || !(tv = st->slots[sl])))
                return false;
            if (HOL_UNLIKELY(n_takes != 0u)) {
                for (uint32_t j = 0; j < n_takes; j++) {
                    if (take_sl[j] == sl) return false;
                }
            }
            if (tk) take_sl[n_takes++] = sl;
            tm_args[i] = tv;
        } else {
            pop_t++;
        }
    }
    bool hb = ((mask >> nitems) & 1u) != 0u;
    uint32_t hsl = 0;
    bool htk = false;
    void *hv = NULL;
    if (hb) {
        if (HOL_UNLIKELY(!qdag_fast_ref(&p, &hsl, &htk) ||
                         hsl >= sh->next_fresh || !(hv = sh->slots[hsl])))
            return false;
    } else {
        if (HOL_UNLIKELY(sh->sp == 0u)) return false;
        hv = sh->stk[sh->sp - 1u];
    }
    if (HOL_UNLIKELY(st->sp < pop_t)) return false;
    uint32_t cur = st->sp;
    for (uint32_t idx = nitems; idx > 0u; idx--) {
        uint32_t i = idx - 1u;
        if (!((mask >> i) & 1u)) tm_args[i] = st->stk[--cur];
    }
    uint32_t tk_h = (hb && htk) ? 1u : 0u;
    uint32_t pop_h = hb ? 0u : 1u;
    if (sv ? !qdag_fast_can_save(sh, tk_h) : !qdag_fast_can_push(sh, pop_h)) return false;
    HolTmPair pairs[3];
    for (uint32_t i = 0; i < np; i++) {
        pairs[i].t = (HolTerm *)tm_args[2u * i];
        pairs[i].x = (HolTerm *)tm_args[2u * i + 1u];
    }
    if (HOL_UNLIKELY(k->fuel_per_call != 0u || k->memo_ctx >= UINT32_MAX - 1024u))
        qdag_prep_kernel(k);
    HolThm *res = hk_INST_native(k, pairs, np, (HolThm *)hv);
    if (HOL_UNLIKELY(!res)) return false;
    st->sp -= pop_t;
    sh->sp -= pop_h;
    for (uint32_t j = 0; j < n_takes; j++)
        qdag_fast_take_nomru(st, take_sl[j]);
    if (HOL_UNLIKELY(htk)) qdag_fast_take_nomru(sh, hsl);
    if (res != (HolThm *)hv && HOL_LIKELY(res->nhyps <= HOL_THM_WIDE_MAX_HYPS))
        res->flags |= HOL_THMF_LINEAR;
    if (sv) {
        uint32_t dsl = qdag_fast_save_nomru(sh, res);
        if (res->flags & HOL_THMF_YOUNG) yd_mark(&r->yd[HOL_QDAG_SORT_H], dsl);
    } else {
        sh->stk[sh->sp++] = res;
        if (sh->sp > sh->peak_sp) sh->peak_sp = sh->sp;
    }
    if (!hb || htk) qdag_maybe_free_thm(k, (HolThm *)hv, res, NULL);
    *pp = p;
    return true;
}

/* Fast INST_N (0x66..0x67) and INST_TYPE (0x68..0x6D) for np <= 16.
 * Bounds-checked against end so wide records near chunk boundaries fall back cleanly. */
static HOL_NOINLINE bool qdag_fast_inst_wide(HolQdagReplay *r, HolKernel *k,
                                             uint8_t op, const uint8_t **pp,
                                             const uint8_t *end) {
    const uint8_t *p = *pp;
    bool is_type = op >= 0x68u;
    bool sv = (op & 1u) != 0u;
    uint32_t np = 0;
    if (!is_type) {
        if (HOL_UNLIKELY(!qdag_fast_uleb3(&p, &np))) return false;
    } else {
        uint8_t kind = (op - 0x68u) >> 1;
        if (kind < 2u) np = (uint32_t)kind + 1u;
        else if (HOL_UNLIKELY(!qdag_fast_uleb3(&p, &np))) return false;
    }
    if (HOL_UNLIKELY(np > 16u || np > r->lim.max_operands)) return false;
    uint32_t nitems = np * 2u;
    uint32_t nbits = nitems + 1u;
    uint32_t mbytes = (nbits + 7u) >> 3;
    /* Conservative single upfront headroom check: mask + at most 4B per ref */
    if (HOL_UNLIKELY((size_t)(end - p) < (size_t)mbytes + (size_t)nbits * 4u)) return false;
    const uint8_t *masks = p;
    p += mbytes;
    if ((nbits & 7u) && (masks[mbytes - 1u] >> (nbits & 7u)) != 0u) return false;

    CettaQdagSort *sp = is_type ? &r->s[HOL_QDAG_SORT_Y] : &r->s[HOL_QDAG_SORT_T];
    CettaQdagSort *sh = &r->s[HOL_QDAG_SORT_H];
    void *args[32];
    uint32_t p_sl[32];
    bool p_tk[32];
    uint32_t n_acc = 0, pop_p = 0;
    for (uint32_t i = 0; i < nitems; i++) {
        if ((masks[i >> 3] >> (i & 7u)) & 1u) {
            uint32_t sl;
            bool tk;
            void *v;
            if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl, &tk) ||
                             sl >= sp->next_fresh || !(v = sp->slots[sl])))
                return false;
            for (uint32_t j = 0; j < n_acc; j++) {
                if (p_sl[j] == sl && p_tk[j]) return false;
            }
            p_sl[n_acc] = sl;
            p_tk[n_acc] = tk;
            n_acc++;
            args[i] = v;
        } else {
            pop_p++;
        }
    }
    bool hb = ((masks[nitems >> 3] >> (nitems & 7u)) & 1u) != 0u;
    uint32_t hsl = 0;
    bool htk = false;
    void *hv = NULL;
    if (hb) {
        if (HOL_UNLIKELY(!qdag_fast_ref(&p, &hsl, &htk) ||
                         hsl >= sh->next_fresh || !(hv = sh->slots[hsl])))
            return false;
    } else {
        if (HOL_UNLIKELY(sh->sp == 0u)) return false;
        hv = sh->stk[sh->sp - 1u];
    }
    if (HOL_UNLIKELY(sp->sp < pop_p)) return false;
    uint32_t cur = sp->sp;
    for (uint32_t idx = nitems; idx > 0u; idx--) {
        uint32_t i = idx - 1u;
        if (!((masks[i >> 3] >> (i & 7u)) & 1u)) args[i] = sp->stk[--cur];
    }
    uint32_t tk_h = (hb && htk) ? 1u : 0u;
    uint32_t pop_h = hb ? 0u : 1u;
    if (sv ? !qdag_fast_can_save(sh, tk_h) : !qdag_fast_can_push(sh, pop_h)) return false;

    qdag_prep_kernel(k);
    HolThm *res;
    if (!is_type) {
        HolTmPair pairs[16];
        for (uint32_t i = 0; i < np; i++) {
            pairs[i].t = (HolTerm *)args[2u * i];
            pairs[i].x = (HolTerm *)args[2u * i + 1u];
        }
        res = hk_INST_native(k, np ? pairs : NULL, np, (HolThm *)hv);
    } else {
        HolTyPair pairs[16];
        for (uint32_t i = 0; i < np; i++) {
            pairs[i].repl = (HolType *)args[2u * i];
            pairs[i].key = (HolType *)args[2u * i + 1u];
        }
        res = hk_INST_TYPE_native(k, np ? pairs : NULL, np, (HolThm *)hv);
    }
    if (HOL_UNLIKELY(!res)) return false;
    sp->sp -= pop_p;
    sh->sp -= pop_h;
    for (uint32_t j = 0; j < n_acc; j++)
        if (p_tk[j]) qdag_fast_take_nomru(sp, p_sl[j]);
    if (hb && htk) qdag_fast_take_nomru(sh, hsl);
    if (res != (HolThm *)hv && HOL_LIKELY(res->nhyps <= HOL_THM_WIDE_MAX_HYPS))
        res->flags |= HOL_THMF_LINEAR;
    if (sv) {
        uint32_t dsl = qdag_fast_save_nomru(sh, res);
        if (res->flags & HOL_THMF_YOUNG) yd_mark(&r->yd[HOL_QDAG_SORT_H], dsl);
    } else {
        sh->stk[sh->sp++] = res;
        if (sh->sp > sh->peak_sp) sh->peak_sp = sh->sp;
    }
    if (!hb || htk) qdag_maybe_free_thm(k, (HolThm *)hv, res, NULL);
    *pp = p;
    return true;
}

static HOL_NOINLINE bool qdag_fast_abs_op(HolQdagReplay *r, HolKernel *k,
                                          uint8_t op, const uint8_t **pp) {
    const uint8_t *p = *pp;
    CettaQdagSort *st = &r->s[HOL_QDAG_SORT_T];
    CettaQdagSort *sh = &r->s[HOL_QDAG_SORT_H];
    bool is_rule = op >= 0x30u;
    bool b0 = (op & 1u) != 0u;
    bool b1 = (op & 2u) != 0u;
    bool sv = (op & 4u) != 0u;
    CettaQdagSort *sp1 = is_rule ? sh : st;
    uint32_t sl0 = 0, sl1 = 0;
    bool tk0 = false, tk1 = false;
    void *a0 = NULL, *a1 = NULL;
    uint32_t pop0 = b0 ? 0u : 1u, pop1 = b1 ? 0u : 1u;

    if (b0) {
        if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl0, &tk0) ||
                         sl0 >= st->next_fresh || !(a0 = st->slots[sl0])))
            return false;
    }
    if (b1) {
        if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl1, &tk1) ||
                         sl1 >= sp1->next_fresh || !(a1 = sp1->slots[sl1]) ||
                         (!is_rule && b0 && tk0 && sl0 == sl1)))
            return false;
    }
    if (!is_rule) {
        uint32_t need = pop0 + pop1;
        if (HOL_UNLIKELY(st->sp < need)) return false;
        uint32_t cur = st->sp;
        if (!b1) a1 = st->stk[--cur];
        if (!b0) a0 = st->stk[--cur];
        uint32_t tk_out = (b0 && tk0 ? 1u : 0u) + (b1 && tk1 ? 1u : 0u);
        if (sv ? !qdag_fast_can_save(st, tk_out) : !qdag_fast_can_push(st, need)) return false;
        HolTerm *res = hk_tm_abs_native(k, (HolTerm *)a0, (HolTerm *)a1);
        if (HOL_UNLIKELY(!res)) return false;
        st->sp = cur;
        if (b0 && tk0) qdag_fast_take_nomru(st, sl0);
        if (b1 && tk1) qdag_fast_take_nomru(st, sl1);
        if (sv) {
            uint32_t dsl = qdag_fast_save_nomru(st, res);
            if (res->flags & HOL_TMF_NURSERY) yd_mark(&r->yd[HOL_QDAG_SORT_T], dsl);
        } else {
            st->stk[st->sp++] = res;
            if (st->sp > st->peak_sp) st->peak_sp = st->sp;
        }
        *pp = p;
        return true;
    }
    if (HOL_UNLIKELY(st->sp < pop0 || sh->sp < pop1)) return false;
    if (!b0) a0 = st->stk[st->sp - 1u];
    if (!b1) a1 = sh->stk[sh->sp - 1u];
    uint32_t tk_out = (b1 && tk1) ? 1u : 0u;
    if (sv ? !qdag_fast_can_save(sh, tk_out) : !qdag_fast_can_push(sh, pop1)) return false;
    qdag_prep_kernel(k);
    HolThm *rth = hk_ABS_native(k, (HolTerm *)a0, (HolThm *)a1);
    if (HOL_UNLIKELY(!rth)) return false;
    st->sp -= pop0;
    sh->sp -= pop1;
    if (b0 && tk0) qdag_fast_take_nomru(st, sl0);
    if (b1 && tk1) qdag_fast_take_nomru(sh, sl1);
    if (HOL_LIKELY(rth->nhyps <= HOL_THM_WIDE_MAX_HYPS)) rth->flags |= HOL_THMF_LINEAR;
    if (sv) {
        uint32_t dsl = qdag_fast_save_nomru(sh, rth);
        if (rth->flags & HOL_THMF_YOUNG) yd_mark(&r->yd[HOL_QDAG_SORT_H], dsl);
    } else {
        sh->stk[sh->sp++] = rth;
        if (sh->sp > sh->peak_sp) sh->peak_sp = sh->sp;
    }
    if (!b1 || tk1) qdag_maybe_free_thm(k, (HolThm *)a1, rth, NULL);
    *pp = p;
    return true;
}

static HOL_NOINLINE bool qdag_fast_var_const(HolQdagReplay *r, HolKernel *k,
                                             uint8_t op, const uint8_t **pp) {
    const uint8_t *p = *pp;
    CettaQdagSort *sy = &r->s[HOL_QDAG_SORT_Y];
    CettaQdagSort *st = &r->s[HOL_QDAG_SORT_T];
    bool is_c = op >= HOL2_CONST_BASE;
    uint8_t m = is_c ? (op - HOL2_CONST_BASE) : (op - HOL2_VAR_BASE);
    bool yb = (m & 1u) != 0u;
    bool sv = (m & 2u) != 0u;
    uint32_t nm = 0, ysl = 0;
    bool ytk = false;
    void *yv = NULL;
    if (HOL_UNLIKELY(!qdag_fast_uleb3(&p, &nm) || nm >= r->nnames)) return false;
    if (yb) {
        if (HOL_UNLIKELY(!qdag_fast_ref(&p, &ysl, &ytk) ||
                         ysl >= sy->next_fresh || !(yv = sy->slots[ysl])))
            return false;
    } else {
        if (HOL_UNLIKELY(sy->sp == 0u)) return false;
        yv = sy->stk[sy->sp - 1u];
    }
    if (sv ? !qdag_fast_can_save(st, 0u) : !qdag_fast_can_push(st, 0u)) return false;
    HolTerm *res = is_c ? hk_mk_const_at(k, r->env, r->names[nm], (HolType *)yv)
                        : hk_tm_var(k, r->names[nm], (HolType *)yv);
    if (HOL_UNLIKELY(!res)) return false;
    if (!yb) sy->sp--;
    else if (ytk) qdag_fast_take_nomru(sy, ysl);
    if (sv) {
        uint32_t dsl = qdag_fast_save_nomru(st, res);
        if (res->flags & HOL_TMF_NURSERY) yd_mark(&r->yd[HOL_QDAG_SORT_T], dsl);
    } else {
        st->stk[st->sp++] = res;
        if (st->sp > st->peak_sp) st->peak_sp = st->sp;
    }
    *pp = p;
    return true;
}

static HOL_NOINLINE bool qdag_fast_ty_op(HolQdagReplay *r, HolKernel *k,
                                         uint8_t op, const uint8_t **pp) {
    const uint8_t *p = *pp;
    CettaQdagSort *sy = &r->s[HOL_QDAG_SORT_Y];
    uint32_t nm = 0;
    if (HOL_UNLIKELY(!qdag_fast_uleb3(&p, &nm) || nm >= r->nnames)) return false;
    if (op <= HOL2_TYAPP_0_BASE + 1u) {
        bool is_app = op >= HOL2_TYAPP_0_BASE;
        bool sv = is_app ? ((op - HOL2_TYAPP_0_BASE) != 0u) : ((op - HOL2_TYVAR_BASE) != 0u);
        if (sv ? !qdag_fast_can_save(sy, 0u) : !qdag_fast_can_push(sy, 0u)) return false;
        HolType *res = is_app ? hk_mk_type_in(k, r->env, r->names[nm], NULL, 0u)
                              : hk_ty_var(k, r->names[nm]);
        if (HOL_UNLIKELY(!res)) return false;
        if (sv) (void)qdag_fast_save_nomru(sy, res);
        else {
            sy->stk[sy->sp++] = res;
            if (sy->sp > sy->peak_sp) sy->peak_sp = sy->sp;
        }
        *pp = p;
        return true;
    }
    /* HOL2_TYAPP_1 (0x75..0x78) */
    uint8_t m = op - HOL2_TYAPP_1_BASE;
    bool ab = (m & 1u) != 0u;
    bool sv = (m & 2u) != 0u;
    uint32_t asl = 0;
    bool atk = false;
    HolType *a0 = NULL;
    if (ab) {
        if (HOL_UNLIKELY(!qdag_fast_ref(&p, &asl, &atk) ||
                         asl >= sy->next_fresh || !(a0 = (HolType *)sy->slots[asl])))
            return false;
    } else {
        if (HOL_UNLIKELY(sy->sp == 0u)) return false;
        a0 = (HolType *)sy->stk[sy->sp - 1u];
    }
    uint32_t tk_out = (ab && atk) ? 1u : 0u;
    uint32_t pop_out = ab ? 0u : 1u;
    if (sv ? !qdag_fast_can_save(sy, tk_out) : !qdag_fast_can_push(sy, pop_out)) return false;
    HolType *res = hk_mk_type_in(k, r->env, r->names[nm], &a0, 1u);
    if (HOL_UNLIKELY(!res)) return false;
    if (!ab) sy->sp--;
    else if (atk) qdag_fast_take_nomru(sy, asl);
    if (sv) (void)qdag_fast_save_nomru(sy, res);
    else {
        sy->stk[sy->sp++] = res;
        if (sy->sp > sy->peak_sp) sy->peak_sp = sy->sp;
    }
    *pp = p;
    return true;
}

/* Dedicated low-register-pressure fast replay inner loop (mru=0, strict native oracle).
 * Keeps hot pointers (p, limit, step, rem, k, st, sh) in registers without spilling. */
static HOL_NOINLINE uint64_t qdag_fast_loop(HolQdagReplay *r, const uint8_t **pp,
                                            const uint8_t *limit, const uint8_t *end,
                                            uint64_t rem) {
    HolKernel *k = r->k;
    CettaQdagSort *st = &r->s[HOL_QDAG_SORT_T];
    CettaQdagSort *sh = &r->s[HOL_QDAG_SORT_H];
    const uint8_t *p = *pp;
    uint64_t step = 0;
    bool has_fuel = (k->fuel_per_call != 0u);
    hk_clear(k);

    while (step < rem && p <= limit) {
        const uint8_t *rec_start = p;
        if (HOL_UNLIKELY((step & 63u) == 0u)) qdag_check_gc(k);
        uint8_t op = *p++;

        /* 1. COMB (0x00..0x07) — #1 most frequent opcode */
        if (op <= 0x07u) {
            bool b0 = (op & 1u) != 0u;
            bool b1 = (op & 2u) != 0u;
            bool sv = (op & 4u) != 0u;
            uint32_t sl0 = 0, sl1 = 0;
            bool tk0 = false, tk1 = false;
            HolTerm *t0 = NULL, *t1 = NULL;
            if (b0) {
                if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl0, &tk0) ||
                                 sl0 >= st->next_fresh || !(t0 = (HolTerm *)st->slots[sl0]))) {
                    p = rec_start;
                    break;
                }
            }
            if (b1) {
                if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl1, &tk1) ||
                                 sl1 >= st->next_fresh || !(t1 = (HolTerm *)st->slots[sl1]) ||
                                 (tk0 && sl0 == sl1))) {
                    p = rec_start;
                    break;
                }
            }
            uint32_t need = (b0 ? 0u : 1u) + (b1 ? 0u : 1u);
            if (HOL_UNLIKELY(st->sp < need)) { p = rec_start; break; }
            uint32_t cur = st->sp;
            if (!b1) t1 = (HolTerm *)st->stk[--cur];
            if (!b0) t0 = (HolTerm *)st->stk[--cur];
            uint32_t tk_out = (uint32_t)tk0 + (uint32_t)tk1;
            if (sv ? !qdag_fast_can_save(st, tk_out) : !qdag_fast_can_push(st, need)) {
                p = rec_start;
                break;
            }
            HolType *fty = t0->type;
            if (HOL_UNLIKELY(!hk_ty_is_fun(k, fty) || fty->args[0] != t1->type)) {
                p = rec_start;
                break;
            }
            HolTerm *res = hk_tm_node_fast(k, HOL_TM_COMB, t0, t1, fty->args[1]);
            if (HOL_UNLIKELY(!res)) { p = rec_start; break; }
            st->sp = cur;
            if (HOL_UNLIKELY(tk0)) qdag_fast_take_nomru(st, sl0);
            if (HOL_UNLIKELY(tk1)) qdag_fast_take_nomru(st, sl1);
            if (sv) {
                uint32_t dsl = qdag_fast_save_nomru(st, res);
                if (res->flags & HOL_TMF_NURSERY) yd_mark(&r->yd[HOL_QDAG_SORT_T], dsl);
            } else {
                st->stk[st->sp++] = res;
                if (st->sp > st->peak_sp) st->peak_sp = st->sp;
            }
            step++;
            continue;
        }

        /* 2. EXPECT_ALPHA (0x8D..0x8F) — #2 most frequent opcode on all-claim streams */
        if (op >= HOL2_EXPECT_ALPHA_BASE && op <= HOL2_EXPECT_ALPHA_BASE + 2u) {
            uint8_t om = op - HOL2_EXPECT_ALPHA_BASE;
            uint32_t hsl = 0;
            bool htk = false;
            HolThm *h0 = NULL;
            if (om == HOL_QDAG_OBS_BORROW || om == HOL_QDAG_OBS_POP) {
                if (HOL_UNLIKELY(sh->sp == 0u)) { p = rec_start; break; }
                h0 = (HolThm *)sh->stk[sh->sp - 1u];
            } else {
                if (HOL_UNLIKELY(!qdag_fast_ref(&p, &hsl, &htk) ||
                                 hsl >= sh->next_fresh || !(h0 = (HolThm *)sh->slots[hsl]))) {
                    p = rec_start;
                    break;
                }
            }
            if (HOL_LIKELY(p[0] == 0u && h0->nhyps == 0u)) {
                uint8_t cmask = p[1];
                if (HOL_UNLIKELY((cmask & ~1u) != 0u)) { p = rec_start; break; }
                p += 2;
                uint32_t tsl = 0;
                bool ttk = false;
                HolTerm *ct = NULL;
                if (cmask & 1u) {
                    if (HOL_UNLIKELY(!qdag_fast_ref(&p, &tsl, &ttk) ||
                                     tsl >= st->next_fresh || !(ct = (HolTerm *)st->slots[tsl]))) {
                        p = rec_start;
                        break;
                    }
                } else {
                    if (HOL_UNLIKELY(st->sp == 0u)) { p = rec_start; break; }
                    ct = (HolTerm *)st->stk[st->sp - 1u];
                }
                bool eq_struct = hk_tm_equal(k, h0->concl, ct);
                if (HOL_UNLIKELY(!eq_struct)) {
                    int c = 0;
                    qdag_prep_kernel(k);
                    if (hk_alphaorder(k, h0->concl, ct, &c) < 0 || c != 0) {
                        p = rec_start;
                        break;
                    }
                }
                if (om == HOL_QDAG_OBS_POP) sh->sp--;
                else if (om == HOL_QDAG_OBS_BANK && htk) qdag_fast_take_nomru(sh, hsl);
                bool keep_t = (cmask & 1u) != 0u && !ttk;
                if (!(cmask & 1u)) st->sp--;
                else if (ttk) qdag_fast_take_nomru(st, tsl);
                bool keep_h = (om == HOL_QDAG_OBS_BORROW) || (om == HOL_QDAG_OBS_BANK && !htk);
                if (HOL_LIKELY(eq_struct) && ct != h0->concl) {
                    if (keep_h) {
                        qdag_canon_pair(r, &h0->concl, ct, keep_t, tsl, st);
                        if (!(h0->concl->flags & HOL_TMF_NURSERY))
                            h0->flags &= (uint8_t)~HOL_THMF_YOUNG;
                    } else if (keep_t) {
                        HolTerm *canon = h0->concl;
                        canon->flags |= HOL_TMF_SHARED;
                        st->slots[tsl] = canon;
                        if (canon->flags & HOL_TMF_NURSERY)
                            yd_mark(&r->yd[HOL_QDAG_SORT_T], tsl);
                    }
                }
                if (!keep_h) qdag_maybe_free_thm(k, h0, NULL, NULL);
                r->checks++;
                step++;
                continue;
            }
            if (HOL_LIKELY(qdag_fast_expect_alpha_multi(r, k, om, h0, hsl, htk, &p, end))) {
                step++;
                continue;
            }
            p = rec_start;
            break;
        }

        /* 3. Binary theorem rules: TRANS, MK_COMB, EQ_MP, DEDUCT (0x10..0x2F) */
        if (op >= 0x10u && op <= 0x2Fu) {
            uint8_t grp = (op - 0x10u) >> 3;
            bool b0 = (op & 1u) != 0u;
            bool b1 = (op & 2u) != 0u;
            bool sv = (op & 4u) != 0u;
            uint32_t sl0 = 0, sl1 = 0;
            bool tk0 = false, tk1 = false;
            HolThm *h0 = NULL, *h1 = NULL;
            if (b0) {
                if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl0, &tk0) ||
                                 sl0 >= sh->next_fresh || !(h0 = (HolThm *)sh->slots[sl0]))) {
                    p = rec_start;
                    break;
                }
            }
            if (b1) {
                if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl1, &tk1) ||
                                 sl1 >= sh->next_fresh || !(h1 = (HolThm *)sh->slots[sl1]) ||
                                 (b0 && tk0 && sl0 == sl1))) {
                    p = rec_start;
                    break;
                }
            }
            uint32_t need = (b0 ? 0u : 1u) + (b1 ? 0u : 1u);
            if (HOL_UNLIKELY(sh->sp < need)) { p = rec_start; break; }
            uint32_t cur = sh->sp;
            if (!b1) h1 = (HolThm *)sh->stk[--cur];
            if (!b0) h0 = (HolThm *)sh->stk[--cur];
            uint32_t tk_out = (b0 && tk0 ? 1u : 0u) + (b1 && tk1 ? 1u : 0u);
            if (sv ? !qdag_fast_can_save(sh, tk_out) : !qdag_fast_can_push(sh, need)) {
                p = rec_start;
                break;
            }
            if (HOL_UNLIKELY(has_fuel)) qdag_prep_kernel(k);
            HolThm *rth;
            if (grp == 0u) rth = hk_TRANS_native(k, h0, h1);
            else if (grp == 1u) rth = hk_MK_COMB_native(k, h0, h1);
            else if (grp == 2u) rth = hk_EQ_MP_native(k, h0, h1);
            else rth = hk_DEDUCT_ANTISYM_RULE_native(k, h0, h1);
            if (HOL_UNLIKELY(!rth)) { p = rec_start; break; }
            sh->sp = cur;
            if (HOL_UNLIKELY(tk0)) qdag_fast_take_nomru(sh, sl0);
            if (HOL_UNLIKELY(tk1)) qdag_fast_take_nomru(sh, sl1);
            if (HOL_LIKELY(rth->nhyps <= HOL_THM_WIDE_MAX_HYPS))
                rth->flags |= HOL_THMF_LINEAR;
            if (sv) {
                uint32_t dsl = qdag_fast_save_nomru(sh, rth);
                if (rth->flags & HOL_THMF_YOUNG) yd_mark(&r->yd[HOL_QDAG_SORT_H], dsl);
            } else {
                sh->stk[sh->sp++] = rth;
                if (sh->sp > sh->peak_sp) sh->peak_sp = sh->sp;
            }
            if (!b0 || tk0) qdag_maybe_free_thm(k, h0, rth, NULL);
            if (!b1 || tk1) qdag_maybe_free_thm(k, h1, rth, NULL);
            step++;
            continue;
        }

        /* 4. Unary theorem rules: REFL, BETA, ASSUME (0x40..0x4B) */
        if (op >= 0x40u && op <= 0x4Bu) {
            uint8_t grp = (op - 0x40u) >> 2;
            bool b0 = (op & 1u) != 0u;
            bool sv = (op & 2u) != 0u;
            uint32_t sl0 = 0;
            bool tk0 = false;
            void *a0 = NULL;
            if (b0) {
                if (HOL_UNLIKELY(!qdag_fast_ref(&p, &sl0, &tk0) ||
                                 sl0 >= st->next_fresh || !(a0 = st->slots[sl0]))) {
                    p = rec_start;
                    break;
                }
            } else {
                if (HOL_UNLIKELY(st->sp == 0u)) { p = rec_start; break; }
                a0 = st->stk[st->sp - 1u];
            }
            if (sv ? !qdag_fast_can_save(sh, 0u) : !qdag_fast_can_push(sh, 0u)) {
                p = rec_start;
                break;
            }
            if (HOL_UNLIKELY(has_fuel)) qdag_prep_kernel(k);
            HolThm *res = grp == 0u ? hk_REFL_native(k, (HolTerm *)a0)
                        : grp == 1u ? hk_BETA_native(k, (HolTerm *)a0)
                                    : hk_ASSUME_native(k, (HolTerm *)a0);
            if (HOL_UNLIKELY(!res)) { p = rec_start; break; }
            if (!b0) st->sp--;
            else if (HOL_UNLIKELY(tk0)) qdag_fast_take_nomru(st, sl0);
            res->flags |= HOL_THMF_LINEAR;
            if (sv) {
                uint32_t dsl = qdag_fast_save_nomru(sh, res);
                if (res->flags & HOL_THMF_YOUNG) yd_mark(&r->yd[HOL_QDAG_SORT_H], dsl);
            } else {
                sh->stk[sh->sp++] = res;
                if (sh->sp > sh->peak_sp) sh->peak_sp = sh->sp;
            }
            step++;
            continue;
        }

        /* 5. Out-of-line medium-frequency fast helpers (zero spill impact on hot loop) */
        if (op >= 0x60u && op <= 0x65u) {
            if (HOL_LIKELY(qdag_fast_inst_small(r, k, op, &p))) { step++; continue; }
            p = rec_start;
            break;
        }
        if (op >= 0x66u && op <= 0x6Du) {
            if (HOL_LIKELY(qdag_fast_inst_wide(r, k, op, &p, end))) { step++; continue; }
            p = rec_start;
            break;
        }
        if ((op >= HOL2_VAR_BASE && op <= HOL2_VAR_BASE + 3u) ||
            (op >= HOL2_CONST_BASE && op <= HOL2_CONST_BASE + 3u)) {
            if (HOL_LIKELY(qdag_fast_var_const(r, k, op, &p))) { step++; continue; }
            p = rec_start;
            break;
        }
        if ((op >= 0x08u && op <= 0x0Fu) || (op >= 0x30u && op <= 0x37u)) {
            if (HOL_LIKELY(qdag_fast_abs_op(r, k, op, &p))) { step++; continue; }
            p = rec_start;
            break;
        }
        if (op >= HOL2_TYVAR_BASE && op <= HOL2_TYAPP_1_BASE + 3u) {
            if (HOL_LIKELY(qdag_fast_ty_op(r, k, op, &p))) { step++; continue; }
            p = rec_start;
            break;
        }

        p = rec_start;
        break;
    }

    *pp = p;
    return step;
}

HolReplayState hol_qdag_replay_resume(HolQdagReplay *r, uint64_t budget) {
    if (!r) return HOL_REPLAY_MALFORMED;
    if (r->state == HOL_REPLAY_MALFORMED || r->state == HOL_REPLAY_REFUSED) return r->state;
    if (r->ended) return r->state;
    if (r->state == HOL_REPLAY_RESOURCE) r->state = HOL_REPLAY_RUNNING;

    HolKernel *k = r->k;
    QdagRec qr;
    memset(&qr, 0, sizeof qr);
    uint64_t done = 0;

    for (;;) {
        CettaQdagFrameStatus fst = cetta_qdag_fr_pump(&r->fr);
        if (fst == CETTA_QDAG_FR_NEED_INPUT) {
            if (r->fr.pay_pos == r->fr.pay_len) {
                qrec_free(&qr);
                r->state = HOL_REPLAY_NEED_INPUT;
                return r->state;
            }
        } else if (fst != CETTA_QDAG_FR_OK && fst != CETTA_QDAG_FR_DONE) {
            qrec_free(&qr);
            map_frame_err(r, fst);
            return r->state;
        }

        if (!r->header_parsed && r->fr.header_done) {
            if (memcmp(r->fr.hdr.profile_id, hol2_kernel_sha, 32u) != 0 ||
                r->fr.hdr.nsorts != HOL_QDAG_NSORTS ||
                r->fr.hdr.policy > HOL_AXIOMS_SEALED) {
                qrec_free(&qr);
                return qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_HEADER);
            }
            r->probe_mode = (r->fr.hdr.flags & CETTA_QDAG_FLAG_PROBE) != 0u;
            r->use_mru = (r->fr.hdr.flags & CETTA_QDAG_FLAG_MRU32) != 0u;
            for (int i = 0; i < HOL_QDAG_NSORTS; i++)
                cetta_qdag_sort_init(&r->s[i], r->fr.hdr.max_stack[i],
                                     r->fr.hdr.max_slots[i], r->use_mru);
            int pol = (int)r->fr.hdr.policy > r->host_policy
                          ? (int)r->fr.hdr.policy
                          : r->host_policy;
            if (pol > HOL_AXIOMS_OPEN) {
                hk_begin_call(k);
                HolDecl *d = hk_env_set_policy(k, r->env, pol);
                if (!d) {
                    qrec_free(&qr);
                    return qstop(r, HOL_REPLAY_RESOURCE, k->status, k->reason);
                }
                r->env = d;
            }
            r->header_parsed = true;
        }

        const uint8_t *p = r->fr.pay_buf + r->fr.pay_pos;
        const uint8_t *end = r->fr.pay_buf + r->fr.pay_len;
        bool is_final = (fst == CETTA_QDAG_FR_DONE);

        bool fast_ok = !r->probe_mode && !r->use_mru &&
                       !k->journal_on &&
                       k->kernel_mode == RC_KERNEL_NATIVE_ORACLE &&
                       !k->fail_at && !k->failing &&
                       !k->procedure && !k->compare_proofs;

        while (p < end) {
            if (fast_ok && (size_t)(end - p) >= 48u) {
                uint64_t rem = r->lim.max_records - r->records;
                if (budget && budget - done < rem) rem = budget - done;
                uint64_t step = qdag_fast_loop(r, &p, end - 48u, end, rem);
                r->records += step;
                done += step;
                if (step > 0u) r->last_refused = false;
                if (p >= end) break;
                if (budget && done >= budget) {
                    r->fr.pay_pos = (size_t)(p - r->fr.pay_buf);
                    qrec_free(&qr);
                    r->state = HOL_REPLAY_RUNNING;
                    return r->state;
                }
            }

            if (budget && done >= budget) {
                r->fr.pay_pos = (size_t)(p - r->fr.pay_buf);
                qrec_free(&qr);
                r->state = HOL_REPLAY_RUNNING;
                return r->state;
            }
            if (r->records >= r->lim.max_records) {
                r->fr.pay_pos = (size_t)(p - r->fr.pay_buf);
                qrec_free(&qr);
                return qstop(r, HOL_REPLAY_MALFORMED, HOL_LIMIT, HOL_R_STREAM_LIMIT);
            }
            if (HOL_UNLIKELY((done & 63u) == 0u)) qdag_check_gc(k);

            const uint8_t *rec_start = p;
            int drc = qdag_decode_rec(r->s, r->nnames, &r->lim, &p, end, is_final, &qr);
            if (drc == 1) {
                p = rec_start;
                break;
            }
            if (drc == 3) {
                r->fr.pay_pos = (size_t)(rec_start - r->fr.pay_buf);
                qrec_free(&qr);
                return qstop(r, HOL_REPLAY_RESOURCE, HOL_NOMEM, HOL_R_NOMEM);
            }
            if (drc != 0) {
                r->fr.pay_pos = (size_t)(rec_start - r->fr.pay_buf);
                qrec_free(&qr);
                return qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_OPCODE);
            }

            int erc = qdag_exec_commit(r, &qr);
            if (erc != 0) {
                r->fr.pay_pos = (size_t)(rec_start - r->fr.pay_buf);
                qrec_free(&qr);
                return r->state;
            }
            done++;
        }

        r->fr.pay_pos = (size_t)(p - r->fr.pay_buf);

        if (is_final) {
            if (r->fr.pay_pos != r->fr.pay_len) {
                qrec_free(&qr);
                return qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_TRUNCATED);
            }
            if (r->records != r->fr.trailer_records) {
                qrec_free(&qr);
                return qstop(r, HOL_REPLAY_MALFORMED, HOL_MALFORMED, HOL_R_STREAM_COUNT);
            }
            r->ended = true;
            r->state = HOL_REPLAY_ACCEPTED;
            qrec_free(&qr);
            return r->state;
        }
        if (fst == CETTA_QDAG_FR_NEED_INPUT) {
            qrec_free(&qr);
            r->state = HOL_REPLAY_NEED_INPUT;
            return r->state;
        }
    }
}

/* ------------------------------------------------------------------------ */
/* Delivery & inspection API (compatible with judge.c's check_task)          */
/* ------------------------------------------------------------------------ */

HolRef hol_qdag_replay_env(HolQdagReplay *r) {
    if (!r || !r->env) return HOL_NULL;
    hk_begin_call(r->k);
    return hk_ref_new(r->k, HOL_KIND_ENV, r->env, r->env->serial);
}

HolRef hol_qdag_replay_next(HolQdagReplay *r) {
    if (!r || r->delivered >= r->nemit) return HOL_NULL;
    hk_begin_call(r->k);
    HolThm *th = r->emit[r->delivered];
    HolRef ref = hk_ref_new(r->k, HOL_KIND_THM, th, ++r->k->serial);
    if (ref) r->delivered++;
    return ref;
}

HolRef hol_qdag_replay_label_thm(HolQdagReplay *r, const char *name, size_t len) {
    if (!r || !name) return HOL_NULL;
    hk_begin_call(r->k);
    for (size_t i = r->nlabels; i > 0; i--) {
        const HolNameRec *nr = &r->k->names[r->labels[i - 1u].name];
        if (nr->len == len && memcmp(nr->bytes, name, len) == 0)
            return hk_ref_new(r->k, HOL_KIND_THM, r->labels[i - 1u].obj, ++r->k->serial);
    }
    return HOL_NULL;
}

size_t hol_qdag_replay_nlabels(const HolQdagReplay *r) {
    return r ? r->nlabels : 0u;
}

bool hol_qdag_replay_label_at(const HolQdagReplay *r, size_t i, const char **name, size_t *len) {
    if (!r || i >= r->nlabels) return false;
    const HolNameRec *nr = &r->k->names[r->labels[i].name];
    if (name) *name = nr->bytes;
    if (len) *len = nr->len;
    return true;
}

HolRef hol_qdag_replay_label_thm_at(HolQdagReplay *r, size_t i) {
    if (!r || i >= r->nlabels) return HOL_NULL;
    hk_begin_call(r->k);
    return hk_ref_new(r->k, HOL_KIND_THM, r->labels[i].obj, ++r->k->serial);
}

size_t hol_qdag_replay_axioms(const HolQdagReplay *r, uint64_t *out, size_t cap) {
    if (!r) return 0;
    size_t n = r->naxioms;
    if (out) {
        for (size_t i = 0; i < n && i < cap; i++) out[i] = r->axioms[i]->serial;
    }
    return n;
}
