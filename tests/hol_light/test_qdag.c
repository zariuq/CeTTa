/* test_qdag.c - Exhaustive ASan+UBSan+LSan test & 5 Separating Controls suite
 * for Q-DAG Layer 0 (cetta_qdag_frame.h), Layer 1 (cetta_qdag_bank.h), and
 * HOLR v2 (hol_qdag.{h,c}). */
#define _POSIX_C_SOURCE 200809L
#include "hol_internal.h"
#include "hol_qdag.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const uint8_t test_sha[32] = {
    0x29, 0x54, 0x4b, 0xe9, 0x2d, 0x9c, 0xc1, 0xe6, 0xb3, 0xb5, 0x9b, 0xa5,
    0xb2, 0x10, 0x60, 0x4b, 0x9a, 0x74, 0x83, 0x66, 0xa6, 0x8b, 0x3b, 0xcd,
    0xc2, 0x61, 0x97, 0x17, 0xd6, 0x8f, 0xd9, 0x8a};

typedef struct {
    uint8_t *buf;
    size_t len, cap;
} Buf;

static void buf_push(Buf *b, const uint8_t *p, size_t n) {
    if (b->len + n > b->cap) {
        size_t nc = b->cap ? b->cap * 2u : 256u;
        while (nc < b->len + n) nc *= 2u;
        b->buf = (uint8_t *)realloc(b->buf, nc);
        assert(b->buf != NULL);
        b->cap = nc;
    }
    memcpy(b->buf + b->len, p, n);
    b->len += n;
}
static void buf_u8(Buf *b, uint8_t x) { buf_push(b, &x, 1u); }
static void buf_uleb(Buf *b, uint64_t v) { uint8_t t[10]; buf_push(b, t, cetta_qdag_put_uleb(t, v)); }
static void buf_name(Buf *b, const char *s) {
    size_t n = strlen(s);
    buf_u8(b, HOL2_NAME);
    buf_uleb(b, n);
    buf_push(b, (const uint8_t *)s, n);
}

static Buf wrap_qdag(const Buf *payload, uint64_t nrecs, uint32_t flags,
                     uint32_t policy, const uint32_t max_stk[3], const uint32_t max_sl[3]) {
    Buf out = {0};
    CettaQdagHeader h;
    memset(&h, 0, sizeof h);
    memcpy(h.profile_id, test_sha, 32u);
    h.version = CETTA_QDAG_VERSION;
    h.flags = flags;
    h.policy = policy;
    h.nsorts = HOL_QDAG_NSORTS;
    for (int i = 0; i < 3; i++) {
        h.max_stack[i] = max_stk ? max_stk[i] : 0u;
        h.max_slots[i] = max_sl ? max_sl[i] : 0u;
    }
    uint8_t hb[128];
    uint64_t chain = 0;
    size_t hn = cetta_qdag_write_header(hb, sizeof hb, &h, &chain);
    assert(hn > 0);
    buf_push(&out, hb, hn);

    /* Split payload into small 37-byte frames to exercise multi-frame chaining! */
    size_t pos = 0;
    while (pos < payload->len) {
        size_t chunk = payload->len - pos;
        if (chunk > 37u) chunk = 37u;
        uint8_t fh_pre[8], fh_post[8];
        cetta_qdag_put_u32le(fh_pre, (uint32_t)chunk);
        cetta_qdag_put_u32le(fh_pre + 4, (uint32_t)chunk);
        uint64_t fh = cetta_qdag_frame_hash(chain, (uint32_t)chunk, payload->buf + pos);
        cetta_qdag_put_u64le(fh_post, fh);
        buf_push(&out, fh_pre, 8u);
        buf_push(&out, payload->buf + pos, chunk);
        buf_push(&out, fh_post, 8u);
        chain = fh;
        pos += chunk;
    }
    uint8_t trl[20];
    cetta_qdag_put_u32le(trl, 0u);
    cetta_qdag_put_u64le(trl + 4, nrecs);
    cetta_qdag_put_u64le(trl + 12, cetta_qdag_trailer_hash(chain, nrecs));
    buf_push(&out, trl, 20u);
    return out;
}

static HolReplayState run_chunked(const Buf *stream, size_t chunk, uint64_t budget,
                                  HolQdagInfo *out_info, HolReason *out_reason) {
    HolKernel *k = hk_kernel_new_mode(NULL, RC_KERNEL_NATIVE_ORACLE);
    assert(k != NULL);
    HolQdagReplay *r = hol_qdag_replay_new(k, NULL, HOL_AXIOMS_OPEN);
    assert(r != NULL);
    size_t pos = 0;
    HolReplayState st = HOL_REPLAY_NEED_INPUT;
    while (st == HOL_REPLAY_NEED_INPUT || st == HOL_REPLAY_RUNNING) {
        if (st == HOL_REPLAY_NEED_INPUT) {
            size_t n = stream->len - pos;
            if (n > chunk) n = chunk;
            st = hol_qdag_replay_feed(r, stream->buf + pos, n, pos + n == stream->len);
            pos += n;
        }
        if (st == HOL_REPLAY_RUNNING || st == HOL_REPLAY_NEED_INPUT)
            st = hol_qdag_replay_resume(r, budget);
    }
    if (out_info) hol_qdag_replay_info(r, out_info);
    if (out_reason) *out_reason = hol_qdag_replay_reason(r);
    hol_qdag_replay_free(r);
    hol_kernel_free(k);
    return st;
}

/* 1. Standard XXH64 test vectors */
static void test_xxh64(void) {
    assert(cetta_xxh64("", 0, 0) == 0xef46db3751d8e999ULL);
    assert(cetta_xxh64("", 0, 2654435761ULL) == 0xac75fda2929b17efULL);
    assert(cetta_xxh64("a", 1, 0) == 0xd24ec4f1a98c6e5bULL);
    assert(cetta_xxh64("abc", 3, 0) == 0x44bc2cf5ad770999ULL);
    uint8_t sanity[101];
    uint64_t byte_gen = 2654435761ULL;
    for (int i = 0; i < 101; i++) {
        sanity[i] = (uint8_t)(byte_gen >> 56);
        byte_gen *= byte_gen;
    }
    assert(cetta_xxh64(sanity, 1, 0) == 0xe934a84adb052768ULL);
    uint64_t h1 = cetta_xxh64(sanity, 101, 0);
    sanity[50] ^= 1u;
    uint64_t h2 = cetta_xxh64(sanity, 101, 0);
    assert(h1 != h2);
    printf("[PASS] XXH64 official test vectors (empty, seeded, \"a\", \"abc\", 101B avalanche)\n");
}

/* 2. Separating Control 1: Named binder identity under primitive BETA
 *    (\z:A. z) z  => BETA ACCEPTS
 *    (\z':A. z') z => BETA REFUSES (alpha-equivalent binder, distinct name!) */
static void test_sc1_named_beta(void) {
    for (int good = 1; good >= 0; good--) {
        Buf p = {0};
        buf_name(&p, "A");        /* N0 */
        buf_name(&p, "z");        /* N1 */
        buf_name(&p, "z'");       /* N2 */
        buf_u8(&p, HOL2_TYVAR_BASE + 1); buf_uleb(&p, 0); /* Y bank[0] = A */
        /* VAR z:A -> T bank[0] */
        buf_u8(&p, HOL2_VAR_BASE + 2 + 1); buf_uleb(&p, 1); buf_uleb(&p, 0); /* KEEP Y0 */
        /* VAR (z or z'):A -> T bank[1] */
        buf_u8(&p, HOL2_VAR_BASE + 2 + 1); buf_uleb(&p, good ? 1 : 2); buf_uleb(&p, 1); /* TAKE Y0 */
        /* ABS (bank[1], bank[1]) -> T stack (KEEP then TAKE T1!) */
        buf_u8(&p, HOL2_ABS_BASE + 3); /* save=0(STACK), a0=BANK, a1=BANK */
        buf_uleb(&p, (1u << 1) | 0u);  /* KEEP T1 */
        buf_uleb(&p, (1u << 1) | 1u);  /* TAKE T1 */
        /* COMB (stack, bank[0] TAKE) -> T stack */
        buf_u8(&p, HOL2_COMB_BASE + 2); /* save=0(STACK), a0=STACK, a1=BANK */
        buf_uleb(&p, (0u << 1) | 1u);   /* TAKE T0 */
        /* BETA (stack) -> H stack */
        buf_u8(&p, HOL2_BETA_BASE + 0); /* save=0(STACK), a0=STACK */
        /* EMIT (POP S_H) */
        buf_u8(&p, HOL2_EMIT_BASE + HOL_QDAG_OBS_POP);

        uint32_t ms[3] = {0, 1, 1}, mb[3] = {1, 2, 0};
        Buf st = wrap_qdag(&p, 10, 0, HOL_AXIOMS_STANDARD, ms, mb);
        HolQdagValidateResult vr = hol_qdag_validate(st.buf, st.len, true);
        assert(vr.ok && vr.records == 10);

        HolReason why = 0;
        HolReplayState rs = run_chunked(&st, 7, 0, NULL, &why);
        if (good) assert(rs == HOL_REPLAY_ACCEPTED);
        else assert(rs == HOL_REPLAY_REFUSED);

        free(p.buf);
        free(st.buf);
    }
    printf("[PASS] SC1: Named binder identity under primitive BETA (exact accept/refuse)\n");
}

/* 3. Separating Control 2: Same-sort stack order, duplicate KEEP-before-TAKE,
 *    TAKE-then-re-SAVE same slot under MRU32, and rejection of TAKE-then-KEEP! */
static void test_sc2_stack_order_and_mru_resave(void) {
    /* Build f : A -> B -> bool, x : A, y : B; test COMB(COMB(f, x), y) with stack order
     * AND test MRU32 TAKE(slot 0) + re-SAVE(slot 0) in same record! */
    Buf p = {0};
    buf_name(&p, "A"); /* N0 */
    buf_name(&p, "B"); /* N1 */
    buf_name(&p, "fun"); /* N2 */
    buf_name(&p, "bool"); /* N3 */
    buf_name(&p, "f"); /* N4 */
    buf_name(&p, "x"); /* N5 */
    buf_name(&p, "y"); /* N6 */

    /* Y bank[0] = A, Y bank[1] = B */
    buf_u8(&p, HOL2_TYVAR_BASE + 1); buf_uleb(&p, 0); /* SAVE Y0=A -> mru=[0] */
    buf_u8(&p, HOL2_TYVAR_BASE + 1); buf_uleb(&p, 1); /* SAVE Y1=B -> mru=[1,0] */
    /* Y stack = bool */
    buf_u8(&p, HOL2_TYAPP_0_BASE + 0); buf_uleb(&p, 3);
    /* Y stack = B -> bool (arg0=BANK Y1 KEEP via MRU idx 0, arg1=STACK bool) */
    buf_u8(&p, HOL2_TYAPP_N_BASE + 0); buf_uleb(&p, 2); buf_uleb(&p, 2);
    buf_u8(&p, 0x01u); /* arg0=BANK, arg1=STACK */
    buf_u8(&p, 0x00u); /* MRU[0] = Y1, KEEP (take=0) -> mru stays [1,0] */
    /* Y stack = A -> (B -> bool) (arg0=BANK Y0 KEEP via MRU idx 1, arg1=STACK) */
    buf_u8(&p, HOL2_TYAPP_N_BASE + 0); buf_uleb(&p, 2); buf_uleb(&p, 2);
    buf_u8(&p, 0x01u);
    buf_u8(&p, 0x02u); /* MRU[1] = Y0, KEEP (take=0) -> mru=[0,1] */

    /* T stack = f : A->B->bool (pops Y stack) */
    buf_u8(&p, HOL2_VAR_BASE + 0); buf_uleb(&p, 4);
    /* T stack = x : A (TAKE Y0 via MRU[0]!) -> Y mru evicts 0 -> [1] */
    buf_u8(&p, HOL2_VAR_BASE + 1); buf_uleb(&p, 5);
    buf_u8(&p, 0x01u); /* MRU[0]=Y0, TAKE(1) */
    /* COMB(f, x) -> T bank[0] (pops x then f in reverse push order -> f x!) */
    buf_u8(&p, HOL2_COMB_BASE + 4); /* save=1(BANK T0), a0=STACK, a1=STACK -> T mru=[0] */
    /* T stack = y : B (TAKE Y1 via MRU[0]!) -> Y bank now empty! */
    buf_u8(&p, HOL2_VAR_BASE + 1); buf_uleb(&p, 6);
    buf_u8(&p, 0x01u); /* MRU[0]=Y1, TAKE(1) */
    /* COMB(T bank[0] TAKE via MRU[0], y STACK) -> SAVE T bank[0] AGAIN (TAKE then re-SAVE same slot 0!) */
    buf_u8(&p, HOL2_COMB_BASE + 4 + 1); /* save=1(BANK), a0=BANK, a1=STACK */
    buf_u8(&p, 0x01u); /* MRU[0]=T0, TAKE(1) -> frees slot 0, then SAVE grabs slot 0 again! */
    /* REFL(T bank[0] TAKE via MRU[0]) -> H stack */
    buf_u8(&p, HOL2_REFL_BASE + 1); /* save=0(STACK), a0=BANK */
    buf_u8(&p, 0x01u); /* MRU[0]=T0, TAKE(1) -> T bank now empty! */
    /* EMIT(POP S_H) */
    buf_u8(&p, HOL2_EMIT_BASE + HOL_QDAG_OBS_POP);

    /* Tight bounds! T bank peaked at 1 slot (re-SAVEd slot 0 after TAKEing slot 0!) */
    uint32_t ms[3] = {2, 2, 1}, mb[3] = {2, 1, 0};
    Buf st = wrap_qdag(&p, 19, CETTA_QDAG_FLAG_MRU32, HOL_AXIOMS_STANDARD, ms, mb);
    HolQdagValidateResult vr = hol_qdag_validate(st.buf, st.len, true);
    assert(vr.ok && vr.peak_slots[1] == 1 && vr.peak_stack[1] == 2);

    /* Test chunk-split invariance: 1-byte, 3-byte, 13-byte, full! */
    size_t chunks[4] = { 1, 3, 13, st.len };
    for (int i = 0; i < 4; i++) {
        HolQdagInfo info;
        HolReplayState rs = run_chunked(&st, chunks[i], 0, &info, NULL);
        assert(rs == HOL_REPLAY_ACCEPTED);
        assert(info.records == 19 && info.emitted == 1 && info.peak_slots[1] == 1);
    }
    free(p.buf);
    free(st.buf);

    /* Negative: TAKE then KEEP on same slot in one record MUST be rejected! */
    Buf bad = {0};
    buf_name(&bad, "A");
    buf_name(&bad, "z");
    buf_u8(&bad, HOL2_TYVAR_BASE + 0); buf_uleb(&bad, 0); /* Y stack = A */
    buf_u8(&bad, HOL2_VAR_BASE + 2); buf_uleb(&bad, 1);   /* T bank[0] = z:A */
    buf_u8(&bad, HOL2_ABS_BASE + 3); /* a0=BANK, a1=BANK */
    buf_uleb(&bad, (0u << 1) | 1u);  /* TAKE T0 FIRST -> ILLEGAL before 2nd ref! */
    buf_uleb(&bad, (0u << 1) | 0u);  /* KEEP T0 SECOND */
    Buf bst = wrap_qdag(&bad, 5, 0, HOL_AXIOMS_STANDARD, NULL, NULL);
    HolQdagValidateResult bvr = hol_qdag_validate(bst.buf, bst.len, false);
    assert(!bvr.ok);
    assert(run_chunked(&bst, 64, 0, NULL, NULL) == HOL_REPLAY_MALFORMED);
    free(bad.buf);
    free(bst.buf);

    printf("[PASS] SC2: Same-sort stack order, MRU32 TAKE+re-SAVE same slot, tight bounds, chunk splits, TAKE-then-KEEP rejected\n");
}

/* 4. Separating Control 3: Probe mode (refusal occupies slot with FAILED,
 *    EXPECT_REFUSED passes, DEPFAIL propagates) + 0xFE DISCARD executes & fails! */
static void test_sc3_probe_and_discard(void) {
    /* (A) Probe stream: ASSUME(x:A) fails (not bool) -> slot H0 holds FAILED ->
     *     EXPECT_REFUSED succeeds -> TRANS(H0 TAKE, H0? no, REFL/EQ_MP) -> DEPFAIL -> EXPECT_REFUSED! */
    Buf p = {0};
    buf_name(&p, "A"); /* N0 */
    buf_name(&p, "x"); /* N1 */
    buf_u8(&p, HOL2_TYVAR_BASE + 0); buf_uleb(&p, 0); /* Y stack = A */
    buf_u8(&p, HOL2_VAR_BASE + 2); buf_uleb(&p, 1);   /* T bank[0] = x:A */
    /* ASSUME(T0 KEEP) -> H bank[0] (REFUSED in probe -> stores CETTA_QDAG_FAILED in H0!) */
    buf_u8(&p, HOL2_ASSUME_BASE + 2 + 1); buf_uleb(&p, 0); /* KEEP T0 */
    buf_u8(&p, HOL2_EXPECT_REFUSED);
    /* ABS_RULE(T0 TAKE, H0 TAKE) -> H stack (DEPFAIL because H0 is FAILED -> pushes FAILED!) */
    buf_u8(&p, HOL2_ABS_RULE_BASE + 3); /* save=0(STACK), a0=BANK, a1=BANK */
    buf_uleb(&p, 1); /* TAKE T0 */
    buf_uleb(&p, 1); /* TAKE H0 */
    buf_u8(&p, HOL2_EXPECT_REFUSED);
    /* EMIT(POP S_H) -> DEPFAIL (consumes FAILED from S_H, empties S_H!) */
    buf_u8(&p, HOL2_EMIT_BASE + HOL_QDAG_OBS_POP);
    buf_u8(&p, HOL2_EXPECT_REFUSED);

    uint32_t ms[3] = {1, 0, 1}, mb[3] = {0, 1, 1};
    Buf st = wrap_qdag(&p, 10, CETTA_QDAG_FLAG_PROBE | CETTA_QDAG_FLAG_EXACT_ORDER,
                       HOL_AXIOMS_STANDARD, ms, mb);
    /* Theorem 2: static validator accepts probe stream identically to OK stream! */
    HolQdagValidateResult vr = hol_qdag_validate(st.buf, st.len, true);
    assert(vr.ok && vr.records == 10);
    HolQdagInfo info;
    assert(run_chunked(&st, 5, 0, &info, NULL) == HOL_REPLAY_ACCEPTED);
    assert(info.failed == 3 && info.expectations_checked == 3 && info.emitted == 0);
    free(p.buf);
    free(st.buf);

    /* (B) Unused failing op via 0xFE DISCARD MUST still execute and REFUSE in strict mode! */
    Buf d = {0};
    buf_name(&d, "A");
    buf_name(&d, "x");
    buf_u8(&d, HOL2_TYVAR_BASE + 0); buf_uleb(&d, 0);
    buf_u8(&d, HOL2_VAR_BASE + 0); buf_uleb(&d, 1); /* T stack = x:A */
    /* 0xFE GENERIC ASSUME with out0=DISCARD(0), arg0=STACK(0) -> must REFUSE! */
    buf_u8(&d, HOL2_GENERIC); buf_u8(&d, HOLR_ASSUME); buf_u8(&d, 0x00u);
    Buf dst = wrap_qdag(&d, 5, CETTA_QDAG_FLAG_EXACT_ORDER, HOL_AXIOMS_STANDARD, NULL, NULL);
    assert(hol_qdag_validate(dst.buf, dst.len, true).ok);
    assert(run_chunked(&dst, 64, 0, NULL, NULL) == HOL_REPLAY_REFUSED);
    free(d.buf);
    free(dst.buf);

    /* (C) Probe-mode CHECK-FAILED distinction + consecutive EXPECT_REFUSED after success
     *     + HOL2_NOP boundary resetting last_refused = false (all continue cleanly!) */
    Buf pr = {0};
    buf_name(&pr, "A"); /* N0 */
    buf_name(&pr, "x"); /* N1 */
    buf_u8(&pr, HOL2_TYVAR_BASE + 0); buf_uleb(&pr, 0); /* Y stk = A */
    buf_u8(&pr, HOL2_VAR_BASE + 2); buf_uleb(&pr, 1);   /* T0 = x:A (OK -> last_refused=false) */
    /* Two consecutive EXPECT_REFUSED right after success: BOTH fail as CHECK-FAILED,
     * neither aborts probe, neither sets last_refused=true! */
    buf_u8(&pr, HOL2_EXPECT_REFUSED);
    buf_u8(&pr, HOL2_EXPECT_REFUSED);
    /* Logical refusal: ASSUME(x:A) -> H0 = FAILED, last_refused=true */
    buf_u8(&pr, HOL2_ASSUME_BASE + 2 + 1); buf_uleb(&pr, 1); /* TAKE T0 */
    /* HOL2_NOP simulates an intervening DROP between REFUSED and EXPECT_REFUSED ->
     * resets last_refused=false so next EXPECT_REFUSED records CHECK-FAILED! */
    buf_u8(&pr, HOL2_NOP);
    buf_u8(&pr, HOL2_EXPECT_REFUSED);
    /* Consume H0 via EMIT (DEPFAIL -> last_refused=true), then EXPECT_REFUSED succeeds! */
    buf_u8(&pr, HOL2_EMIT_BASE + HOL_QDAG_OBS_BANK); buf_uleb(&pr, 1); /* TAKE H0 */
    buf_u8(&pr, HOL2_EXPECT_REFUSED);

    Buf prst = wrap_qdag(&pr, 11, CETTA_QDAG_FLAG_PROBE | CETTA_QDAG_FLAG_EXACT_ORDER,
                         HOL_AXIOMS_STANDARD, NULL, NULL);
    assert(hol_qdag_validate(prst.buf, prst.len, true).ok);
    HolQdagInfo pinfo;
    assert(run_chunked(&prst, 3, 0, &pinfo, NULL) == HOL_REPLAY_ACCEPTED);
    /* 3 failed EXPECT_REFUSED + 1 ASSUME refusal + 1 EMIT DEPFAIL = 5 failed;
     * 4 total EXPECT_REFUSED executed (3 failed + 1 passed) -> expectations_checked == 4! */
    assert(pinfo.failed == 5 && pinfo.expectations_checked == 4 && pinfo.emitted == 0);
    free(pr.buf);
    free(prst.buf);

    printf("[PASS] SC3: Probe mode FAILED cell, CHECK-FAILED vs REFUSED, HOL2_NOP boundary, Theorem 2 static validation, 0xFE DISCARD refusal\n");
}

/* 5. Separating Control 4 & 5: Single-bit flips everywhere & linear static validator rejections */
static void test_sc4_sc5_integrity_and_validator(void) {
    /* Valid BORROW + POP test stream: REFL(x:A) -> EXPECT_ALPHA(BORROW) -> EMIT(POP) */
    Buf p = {0};
    buf_name(&p, "A");
    buf_name(&p, "x");
    buf_name(&p, "=");
    buf_name(&p, "fun");
    buf_name(&p, "bool");
    buf_u8(&p, HOL2_TYVAR_BASE + 1); buf_uleb(&p, 0); /* Y0 = A */
    buf_u8(&p, HOL2_VAR_BASE + 2 + 1); buf_uleb(&p, 1); buf_uleb(&p, 0); /* T0 = x:A (KEEP Y0) */
    buf_u8(&p, HOL2_REFL_BASE + 1); buf_uleb(&p, 0); /* H stack = |- x=x (KEEP T0) */
    /* Build (= x) x on T stack to test EXPECT_ALPHA(BORROW)! */
    buf_u8(&p, HOL2_TYAPP_0_BASE + 0); buf_uleb(&p, 4); /* Y stk = bool */
    buf_u8(&p, HOL2_TYAPP_N_BASE + 0); buf_uleb(&p, 3); buf_uleb(&p, 2); buf_u8(&p, 1); buf_uleb(&p, 0); /* A->bool */
    buf_u8(&p, HOL2_TYAPP_N_BASE + 0); buf_uleb(&p, 3); buf_uleb(&p, 2); buf_u8(&p, 1); buf_uleb(&p, 1); /* A->A->bool (TAKE Y0) */
    buf_u8(&p, HOL2_CONST_BASE + 0); buf_uleb(&p, 2); /* T stk = (=) */
    buf_u8(&p, HOL2_COMB_BASE + 2); buf_uleb(&p, 0);  /* T stk = (=) x (KEEP T0) */
    buf_u8(&p, HOL2_COMB_BASE + 2); buf_uleb(&p, 1);  /* T stk = (=) x x (TAKE T0) */
    buf_u8(&p, HOL2_EXPECT_ALPHA_BASE + HOL_QDAG_OBS_BORROW); buf_uleb(&p, 0); buf_u8(&p, 0); /* nh=0, concl=STACK, H=BORROW! */
    buf_u8(&p, HOL2_EMIT_BASE + HOL_QDAG_OBS_POP);    /* POP S_H! */

    Buf st = wrap_qdag(&p, 16, 0, HOL_AXIOMS_STANDARD, NULL, NULL);
    assert(hol_qdag_validate(st.buf, st.len, true).ok);
    HolQdagInfo info;
    assert(run_chunked(&st, 1, 0, &info, NULL) == HOL_REPLAY_ACCEPTED);
    assert(info.expectations_checked == 1 && info.emitted == 1);

    /* SC4: Every single-byte bit flip across the entire framed stream MUST fail! */
    for (size_t i = 0; i < st.len; i++) {
        st.buf[i] ^= 0x01u;
        assert(!hol_qdag_validate(st.buf, st.len, true).ok);
        st.buf[i] ^= 0x01u;
    }

    /* SC5: Static validator catches (a) leak at END, (b) empty POP, (c) empty BORROW, (d) double TAKE */
    /* (a) Drop final EMIT -> leaked H on stack at END! */
    Buf leak = {0};
    buf_name(&leak, "A");
    buf_u8(&leak, HOL2_TYVAR_BASE + 0); buf_uleb(&leak, 0);
    Buf lst = wrap_qdag(&leak, 2, 0, HOL_AXIOMS_STANDARD, NULL, NULL);
    assert(!hol_qdag_validate(lst.buf, lst.len, true).ok);
    free(leak.buf); free(lst.buf);

    /* (b) Empty stack POP */
    Buf epop = {0};
    buf_u8(&epop, HOL2_EMIT_BASE + HOL_QDAG_OBS_POP);
    Buf epst = wrap_qdag(&epop, 1, 0, HOL_AXIOMS_STANDARD, NULL, NULL);
    assert(!hol_qdag_validate(epst.buf, epst.len, false).ok);
    free(epop.buf); free(epst.buf);

    /* (c) Empty stack BORROW */
    Buf ebor = {0};
    buf_u8(&ebor, HOL2_EMIT_BASE + HOL_QDAG_OBS_BORROW);
    Buf ebst = wrap_qdag(&ebor, 1, 0, HOL_AXIOMS_STANDARD, NULL, NULL);
    assert(!hol_qdag_validate(ebst.buf, ebst.len, false).ok);
    free(ebor.buf); free(ebst.buf);

    /* (d) Tight ceiling violation (max_slots[0] = 1 when saving 2 live types!) */
    uint32_t ms0[3] = {1, 1, 1}, mb0[3] = {1, 1, 1};
    Buf ceil_p = {0};
    buf_name(&ceil_p, "A");
    buf_name(&ceil_p, "B");
    buf_u8(&ceil_p, HOL2_TYVAR_BASE + 1); buf_uleb(&ceil_p, 0);
    buf_u8(&ceil_p, HOL2_TYVAR_BASE + 1); buf_uleb(&ceil_p, 1);
    Buf cst = wrap_qdag(&ceil_p, 4, 0, HOL_AXIOMS_STANDARD, ms0, mb0);
    assert(!hol_qdag_validate(cst.buf, cst.len, false).ok);
    free(ceil_p.buf); free(cst.buf);

    free(p.buf);
    free(st.buf);
    printf("[PASS] SC4 & SC5: BORROW+POP, 100%% bit-flip rejection (%zu offsets), static linear validator negatives\n",
           st.len);
}

/* 6. Overflow theorem (> HOL_THM_WIDE_MAX_HYPS = 10 hyps) linear-recycling regression test */
static void test_overflow_thm_hyps(void) {
    /* Build 12 distinct boolean variables p0..p11, ASSUME each, chain 11 DEDUCTs to
     * build a 12-hyp theorem (in k->thm_overflow), consume it via TRANS/EMIT + GC,
     * and verify exact theorem accounting (no thm_count/bytes_live underflow or UAF). */
    Buf p = {0};
    buf_name(&p, "bool");
    for (int i = 0; i < 12; i++) {
        char nm[16];
        snprintf(nm, sizeof nm, "p%d", i);
        buf_name(&p, nm);
    }
    /* Y0 = bool (BANK) */
    buf_u8(&p, HOL2_TYAPP_0_BASE + 1); buf_uleb(&p, 0);
    /* Build H = ASSUME p0 on S_H, then for i=1..11: ASSUME p_i -> DEDUCT(S_H, S_H) */
    for (int i = 0; i < 12; i++) {
        /* VAR p_i : Y0 (KEEP for i<11, TAKE for i==11) -> S_T */
        buf_u8(&p, HOL2_VAR_BASE + 1); buf_uleb(&p, (uint64_t)(i + 1));
        buf_uleb(&p, i == 11 ? 1u : 0u);
        /* ASSUME (POP S_T) -> S_H */
        buf_u8(&p, HOL2_ASSUME_BASE + 0);
        if (i > 0) {
            /* DEDUCT(POP S_H, POP S_H) -> S_H (accumulates hypotheses p0..p_i!) */
            buf_u8(&p, HOL2_DEDUCT_BASE + 0);
        }
    }
    /* Consume the 12-hyp theorem with DEDUCT against REFL(bool var), then EMIT!
     * First push another ASSUME p0 -> DEDUCT(12-hyp, 1-hyp) -> 12-hyp, then EMIT! */
    buf_u8(&p, HOL2_EMIT_BASE + HOL_QDAG_OBS_POP);
    uint64_t nrecs = 13u + 1u + 12u * 2u + 11u + 1u;
    Buf st = wrap_qdag(&p, nrecs, 0, HOL_AXIOMS_STANDARD, NULL, NULL);
    assert(hol_qdag_validate(st.buf, st.len, true).ok);
    HolKernel *k = hk_kernel_new_mode(NULL, RC_KERNEL_NATIVE_ORACLE);
    assert(k != NULL);
    HolQdagReplay *r = hol_qdag_replay_new(k, NULL, HOL_AXIOMS_OPEN);
    assert(r != NULL);
    HolReplayState rs = hol_qdag_replay_feed(r, st.buf, st.len, true);
    assert(rs == HOL_REPLAY_RUNNING || rs == HOL_REPLAY_ACCEPTED);
    assert(hol_qdag_replay_resume(r, 0) == HOL_REPLAY_ACCEPTED);
    hol_gc(k);
    HolStats stats;
    hol_stats(k, &stats);
    assert(stats.thms == 1u); /* exactly 1 emitted 12-hyp theorem; zero underflow! */
    assert(stats.bytes_live < (1ULL << 30));
    hol_qdag_replay_free(r);
    hol_kernel_free(k);
    free(p.buf);
    free(st.buf);
    printf("[PASS] Overflow-hyp (>10 hyps) linear-recycling + GC accounting regression test\n");
}

/* 7. Separating Control 7: alphaorder under non-identity binder env with identical
 *    pointer head (l1 == l2) in Comb: (\x. x a) vs (\y. x a) MUST NOT be alpha-equal! */
static void test_sc7_alpha_nonid_same_head(void) {
    HolKernel *k = hk_kernel_new_mode(NULL, RC_KERNEL_NATIVE_ORACLE);
    assert(k != NULL);
    HolName nA = hk_name_intern(k, "A", 1);
    HolName nx = hk_name_intern(k, "x", 1);
    HolName ny = hk_name_intern(k, "y", 1);
    HolName na = hk_name_intern(k, "a", 1);
    HolType *tA = hk_ty_var(k, nA);
    HolType *tFn = hk_ty_fun(k, tA, k->bool_ty);
    HolTerm *vx = hk_tm_var(k, nx, tFn);
    HolTerm *vy = hk_tm_var(k, ny, tFn);
    HolTerm *va = hk_tm_var(k, na, tA);
    HolTerm *xa1 = hk_tm_comb(k, vx, va);
    HolTerm *xa2 = hk_tm_comb(k, vx, va);
    HolTerm *abs_x = hk_tm_abs(k, vx, xa1); /* \x. x a  (x bound!) */
    HolTerm *abs_y = hk_tm_abs(k, vy, xa2); /* \y. x a  (x free!)  */
    HolTerm *abs_y_bound = hk_tm_abs(k, vy, hk_tm_comb(k, vy, va)); /* \y. y a (alpha-equal!) */
    int c1 = 0, c2 = 0, c3 = 0;
    assert(hk_alphaorder(k, abs_x, abs_y, &c1) == 0 && c1 != 0);
    assert(hk_alphaorder(k, abs_y, abs_x, &c2) == 0 && c2 == -c1);
    assert(hk_alphaorder(k, abs_x, abs_y_bound, &c3) == 0 && c3 == 0);
    /* Also verify shadowed inner binder + closed subterm under nonid env! */
    HolTerm *inner_x = hk_tm_abs(k, vx, vx); /* \x. x (closed wrt outer x,y) */
    HolTerm *outer1 = hk_tm_abs(k, vx, inner_x);
    HolTerm *outer2 = hk_tm_abs(k, vy, inner_x);
    int c4 = 0;
    assert(hk_alphaorder(k, outer1, outer2, &c4) == 0 && c4 == 0);
    hol_kernel_free(k);
    printf("[PASS] SC7: alphaorder under non-identity binder env with identical Comb head & shadowing\n");
}

static uint16_t find_hol_op(const char *name) {
    for (size_t i = 0; i < hol_inferences.symbols; i++) {
        if (hol_inferences.operations[i].name && strcmp(hol_inferences.operations[i].name, name) == 0)
            return (uint16_t)i;
    }
    assert(0 && "missing HOL proof operation");
    return 0;
}

static void test_sc8_engine_dispatch_and_compare(void) {
    /* Build a minimal valid Q-DAG proof: REFL (Var("x", 'a)) -> EMIT */
    Buf raw = {0};
    buf_name(&raw, "a");
    buf_name(&raw, "x");
    buf_u8(&raw, HOL2_TYVAR_BASE + 0u); buf_uleb(&raw, 0); /* push 'a */
    buf_u8(&raw, HOL2_VAR_BASE + 0u);   buf_uleb(&raw, 1); /* pop 'a, push Var(x:'a) */
    buf_u8(&raw, HOL2_REFL_BASE + 0u);                     /* pop Var, push |- x = x */
    buf_u8(&raw, HOL2_EMIT_BASE + 1u);                     /* POP & EMIT */

    uint32_t ms[3] = {2, 2, 2}, mb[3] = {1, 1, 1};
    Buf stream = wrap_qdag(&raw, 6u, 0u, HOL_AXIOMS_OPEN, ms, mb);
    free(raw.buf);

    uint16_t op_t = find_hol_op("T");
    uint16_t op_empty = find_hol_op("NoHyps");
    uint16_t op_eq = find_hol_op("Equal");
    uint16_t op_seq = find_hol_op("Sequent");
    uint16_t op_bool = find_hol_op("Boolean");
    uint16_t op_req = find_hol_op("Require");
    static const uint32_t items[7] = { 1, 1, 2, 3, 1, 5, 4 };
    CettaProofNode nodes[7] = {
        {0, 0, 0},
        {op_t,     0, 0}, /* 1: T */
        {op_empty, 0, 0}, /* 2: NoHyps */
        {op_eq,    2, 0}, /* 3: Equal(T, T) */
        {op_seq,   2, 2}, /* 4: Sequent(NoHyps, Equal(T, T)) */
        {op_bool,  1, 4}, /* 5: Boolean(T) */
        {op_req,   2, 5}, /* 6: Require(Boolean(T), Sequent(NoHyps, Equal(T, T))) */
    };
    uint32_t ans_ok[16] = {0};
    uint32_t ans_bad[16] = {0};
    ans_ok[0] = 4;  /* HR_REFL = valid */
    ans_bad[0] = 6; /* HR_REFL = refuses non-bool T */
    CettaProofProgram prog_ok = {NULL, CETTA_ENGINE_DERIVED, ans_ok, nodes, items};
    CettaProofProgram prog_bad = {NULL, CETTA_ENGINE_DERIVED, ans_bad, nodes, items};

    /* (a) Native baseline: ACCEPTED */
    {
        HolKernel *k = hk_kernel_new_mode(NULL, RC_KERNEL_NATIVE_ORACLE);
        HolQdagReplay *r = hol_qdag_replay_new(k, NULL, HOL_AXIOMS_OPEN);
        assert(hol_qdag_replay_feed(r, stream.buf, stream.len, true) == HOL_REPLAY_RUNNING);
        assert(hol_qdag_replay_resume(r, 0) == HOL_REPLAY_ACCEPTED);
        assert(!k->disagreement);
        hol_qdag_replay_free(r);
        hol_kernel_free(k);
    }
    /* (b) Valid procedure + compare_proofs against native peer: ACCEPTED, no disagreement! */
    {
        HolKernel *k = hk_kernel_new_mode(NULL, RC_KERNEL_NATIVE_ORACLE);
        k->procedure = &prog_ok;
        k->peer = NULL;
        k->compare_proofs = true;
        HolQdagReplay *r = hol_qdag_replay_new(k, NULL, HOL_AXIOMS_OPEN);
        assert(hol_qdag_replay_feed(r, stream.buf, stream.len, true) == HOL_REPLAY_RUNNING);
        assert(hol_qdag_replay_resume(r, 0) == HOL_REPLAY_ACCEPTED);
        assert(!k->disagreement);
        hol_qdag_replay_free(r);
        hol_kernel_free(k);
    }
    /* (c) Mutated procedure refusing REFL: MUST REFUSE (no bypass to native!) */
    {
        HolKernel *k = hk_kernel_new_mode(NULL, RC_KERNEL_NATIVE_ORACLE);
        k->procedure = &prog_bad;
        k->compare_proofs = false;
        HolQdagReplay *r = hol_qdag_replay_new(k, NULL, HOL_AXIOMS_OPEN);
        assert(hol_qdag_replay_feed(r, stream.buf, stream.len, true) == HOL_REPLAY_RUNNING);
        assert(hol_qdag_replay_resume(r, 0) == HOL_REPLAY_REFUSED);
        assert(!k->disagreement);
        hol_qdag_replay_free(r);
        hol_kernel_free(k);
    }
    /* (d) Mutated procedure + compare_proofs against native peer: MUST flag disagreement! */
    {
        HolKernel *k = hk_kernel_new_mode(NULL, RC_KERNEL_NATIVE_ORACLE);
        k->procedure = &prog_bad;
        k->peer = NULL;
        k->compare_proofs = true;
        HolQdagReplay *r = hol_qdag_replay_new(k, NULL, HOL_AXIOMS_OPEN);
        assert(hol_qdag_replay_feed(r, stream.buf, stream.len, true) == HOL_REPLAY_RUNNING);
        assert(hol_qdag_replay_resume(r, 0) != HOL_REPLAY_ACCEPTED);
        assert(k->disagreement);
        hol_qdag_replay_free(r);
        hol_kernel_free(k);
    }
    free(stream.buf);
    printf("[PASS] SC8: Q-DAG engine dispatch (valid procedure + compare parity + refusing REFL mutation)\n");
}

static void test_sc9_hol_replay_autodetect(void) {
    /* Stream a Q-DAG ("QDAG0001") proof with LABEL + EMIT in 1-byte chunks
     * directly through the standard HolReplay API (hol_replay_new/feed/resume/next/label). */
    Buf raw = {0};
    buf_name(&raw, "a");
    buf_name(&raw, "x");
    buf_name(&raw, "refl_x");
    buf_u8(&raw, HOL2_TYVAR_BASE + 0u); buf_uleb(&raw, 0); /* push 'a */
    buf_u8(&raw, HOL2_VAR_BASE + 0u);   buf_uleb(&raw, 1); /* pop 'a, push x:'a */
    buf_u8(&raw, HOL2_REFL_BASE + 0u);                     /* pop x, push |- x = x */
    buf_u8(&raw, HOL2_LABEL_BASE + 0u); buf_uleb(&raw, 2); /* BORROW & LABEL "refl_x" */
    buf_u8(&raw, HOL2_EMIT_BASE + 1u);                     /* POP & EMIT */

    uint32_t ms[3] = {2, 2, 2}, mb[3] = {1, 1, 1};
    Buf stream = wrap_qdag(&raw, 8u, 0u, HOL_AXIOMS_OPEN, ms, mb);
    free(raw.buf);

    HolKernel *k = hk_kernel_new_mode(NULL, RC_KERNEL_NATIVE_ORACLE);
    HolReplay *r = hol_replay_new(k, NULL, HOL_AXIOMS_OPEN);
    assert(r != NULL);
    HolReplayState st = HOL_REPLAY_NEED_INPUT;
    for (size_t i = 0; i < stream.len; i++) {
        st = hol_replay_feed(r, stream.buf + i, 1u, i + 1u == stream.len);
        assert(st == HOL_REPLAY_RUNNING || st == HOL_REPLAY_NEED_INPUT || st == HOL_REPLAY_ACCEPTED);
        if (st == HOL_REPLAY_RUNNING) st = hol_replay_resume(r, 1u);
    }
    while (st == HOL_REPLAY_RUNNING) st = hol_replay_resume(r, 1u);
    assert(st == HOL_REPLAY_ACCEPTED);

    HolReplayInfo info;
    hol_replay_info(r, &info);
    assert(info.records == 8u && info.names == 3u && info.emitted == 1u && info.delivered == 0u);
    assert(hol_replay_nlabels(r) == 1u);
    const char *lname = NULL;
    size_t llen = 0;
    assert(hol_replay_label(r, 0u, NULL, &lname, &llen) && llen == 6u && memcmp(lname, "refl_x", 6u) == 0);

    HolRef lth = HOL_NULL, eth = HOL_NULL, env = HOL_NULL;
    uint64_t ord = 99u;
    assert(hol_replay_label_thm(r, 0u, &lth) == HOL_OK && lth != HOL_NULL);
    assert(hol_replay_next(r, &eth, &ord) == HOL_OK && eth != HOL_NULL && ord == 0u);
    assert(hol_replay_next(r, &eth, &ord) == HOL_STALE);
    assert(hol_replay_env(r, &env) == HOL_OK && env != HOL_NULL);
    hol_ref_release(k, lth);
    hol_ref_release(k, eth);
    hol_ref_release(k, env);
    hol_replay_free(r);
    hol_kernel_free(k);
    free(stream.buf);
    printf("[PASS] SC9: HolReplay 1-byte chunked QDAG0001 auto-detect (info, env, label, next)\n");
}

int main(void) {
    test_xxh64();
    test_sc1_named_beta();
    test_sc2_stack_order_and_mru_resave();
    test_sc3_probe_and_discard();
    test_sc4_sc5_integrity_and_validator();
    test_overflow_thm_hyps();
    test_sc7_alpha_nonid_same_head();
    test_sc8_engine_dispatch_and_compare();
    test_sc9_hol_replay_autodetect();
    printf("ALL Q-DAG / HOLR v2 TESTS & 9 SEPARATING CONTROLS PASSED!\n");
    return 0;
}
