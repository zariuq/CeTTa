/* test_stream.c - laws of HOLR replay (include/hol_replay.h):
 *   - every truncation, every single-bit flip and random garbage is rejected
 *     without crashing; a proper prefix fed as non-final is never malformed;
 *   - any split of the input bytes and any split of the record budget reach
 *     the same committed history, each record committed exactly once;
 *   - resource failures (allocation, fuel) are retryable and invisible in
 *     the committed history; so are collection and total hash collision;
 *   - clones continue independently and their post-checkpoint theories are
 *     incompatible branches;
 *   - probe mode, dependent failures and the validation order;
 *   - END count/checksum, trailing bytes, header fields, limits, policy;
 *   - EMIT delivery occurrences, LABEL, EXPECT, EXPECT_ALPHA, EXPECT_AXIOMS,
 *     DROP. */
#include "hol_replay.h"
#include "test_util.h"

#include <stdint.h>

/* ---- A small assembler over hol_writer ---------------------------------- */

typedef struct {
    HolWriter *w;
    uint64_t n, y, t, h; /* next id per space */
} Asm;

static void asm_init(Asm *a, uint32_t flags, HolAxiomPolicy policy) {
    memset(a, 0, sizeof *a);
    a->w = hol_writer_new(flags, policy);
    if (!a->w) { fprintf(stderr, "no writer\n"); exit(2); }
}
static void op(Asm *a, uint8_t o) { hol_writer_op(a->w, o); }
static void uv(Asm *a, uint64_t v) { hol_writer_uv(a->w, v); }

static uint64_t NAME(Asm *a, const char *s) {
    op(a, HOLR_NAME);
    uv(a, strlen(s));
    hol_writer_bytes(a->w, s, strlen(s));
    return a->n++;
}
static uint64_t TYVAR(Asm *a, uint64_t n) { op(a, HOLR_TYVAR); uv(a, n); return a->y++; }
static uint64_t TYAPP(Asm *a, uint64_t n, unsigned k, const uint64_t *args) {
    op(a, HOLR_TYAPP);
    uv(a, n);
    uv(a, k);
    for (unsigned i = 0; i < k; i++) uv(a, args[i]);
    return a->y++;
}
static uint64_t FUN(Asm *a, uint64_t nfun, uint64_t x, uint64_t y) {
    uint64_t args[2] = {x, y};
    return TYAPP(a, nfun, 2, args);
}
static uint64_t T2(Asm *a, uint8_t o, uint64_t x, uint64_t y) { op(a, o); uv(a, x); uv(a, y); return a->t++; }
static uint64_t H1(Asm *a, uint8_t o, uint64_t x) { op(a, o); uv(a, x); return a->h++; }
static uint64_t H2(Asm *a, uint8_t o, uint64_t x, uint64_t y) { op(a, o); uv(a, x); uv(a, y); return a->h++; }
static uint64_t INSTR(Asm *a, uint8_t o, unsigned np, const uint64_t *pairs, uint64_t th) {
    op(a, o);
    uv(a, np);
    for (unsigned i = 0; i < 2 * np; i++) uv(a, pairs[i]);
    uv(a, th);
    return a->h++;
}
static void EXPECT(Asm *a, uint8_t o, uint64_t th, unsigned nh, const uint64_t *hyps, uint64_t concl) {
    op(a, o);
    uv(a, th);
    uv(a, nh);
    for (unsigned i = 0; i < nh; i++) uv(a, hyps[i]);
    uv(a, concl);
}
static void EXPECT_AXIOMS(Asm *a, uint64_t th, unsigned n, const uint64_t *ids) {
    op(a, HOLR_EXPECT_AXIOMS);
    uv(a, th);
    uv(a, n);
    for (unsigned i = 0; i < n; i++) uv(a, ids[i]);
}
static void REC1(Asm *a, uint8_t o, uint64_t x) { op(a, o); uv(a, x); }

/* Finished stream bytes, owned by the caller. */
static uint8_t *asm_finish(Asm *a, size_t *len) {
    const uint8_t *p = hol_writer_finish(a->w, len);
    uint8_t *out = (uint8_t *)malloc(*len);
    memcpy(out, p, *len);
    hol_writer_free(a->w);
    return out;
}

/* Ids of interest in the sample stream. */
static uint64_t S_H13, S_TYPEDEF1, S_AX, S_AXUSE, S_RECORDS, S_H13_RECORD;

/* A stream using every record kind except POLICY and the failure records. */
static uint8_t *sample_stream(size_t *len) {
    Asm a;
    asm_init(&a, 0, HOL_AXIOMS_OPEN);
    uint64_t nA = NAME(&a, "A"), nbool = NAME(&a, "bool"), nfun = NAME(&a, "fun");
    uint64_t nx = NAME(&a, "x"), ny = NAME(&a, "y"), nf = NAME(&a, "f"), np = NAME(&a, "p");
    uint64_t neq = NAME(&a, "="), nT = NAME(&a, "T"), nq = NAME(&a, "q");
    uint64_t none = NAME(&a, "one"), nmk = NAME(&a, "mk_one"), ndest = NAME(&a, "dest_one");
    uint64_t nlab = NAME(&a, "TRANS_EXAMPLE"), nB = NAME(&a, "B");
    uint64_t yA = TYVAR(&a, nA), yB = TYVAR(&a, nB);
    uint64_t yb = TYAPP(&a, nbool, 0, NULL);
    uint64_t yAA = FUN(&a, nfun, yA, yA), yAb = FUN(&a, nfun, yA, yb), yAAb = FUN(&a, nfun, yA, yAb);
    uint64_t ybb = FUN(&a, nfun, yb, yb), ybbb = FUN(&a, nfun, yb, ybb);
    uint64_t ybbB = FUN(&a, nfun, ybb, yb), yEq2 = FUN(&a, nfun, ybb, ybbB);
    uint64_t x = T2(&a, HOLR_VAR, nx, yA), y = T2(&a, HOLR_VAR, ny, yA), f = T2(&a, HOLR_VAR, nf, yAA);
    uint64_t fx = T2(&a, HOLR_COMB, f, x), lx = T2(&a, HOLR_ABS, x, fx);
    uint64_t lxx = T2(&a, HOLR_COMB, lx, x), lxy = T2(&a, HOLR_COMB, lx, y), fy = T2(&a, HOLR_COMB, f, y);
    uint64_t p = T2(&a, HOLR_VAR, np, yb), idp = T2(&a, HOLR_ABS, p, p);
    uint64_t eq2 = T2(&a, HOLR_CONST, neq, yEq2);
    uint64_t e2 = T2(&a, HOLR_COMB, T2(&a, HOLR_COMB, eq2, idp), idp); /* (\p.p) = (\p.p) */
    uint64_t eqb = T2(&a, HOLR_CONST, neq, ybbb);
    uint64_t Tv = T2(&a, HOLR_VAR, nT, yb);
    uint64_t defn = T2(&a, HOLR_COMB, T2(&a, HOLR_COMB, eqb, Tv), e2);
    uint64_t eqa = T2(&a, HOLR_CONST, neq, yAAb);
    uint64_t c13 = T2(&a, HOLR_COMB, T2(&a, HOLR_COMB, eqa, lxy), fy); /* (\x. f x) y = f y */
    uint64_t H0 = H1(&a, HOLR_BETA, lxx);                    /* |- (\x. f x) x = f x */
    uint64_t pr[2] = {y, x};
    uint64_t Hi = INSTR(&a, HOLR_INST, 1, pr, H0);           /* |- (\x. f x) y = f y */
    uint64_t H2_ = H1(&a, HOLR_REFL, lx);
    uint64_t H3 = H1(&a, HOLR_ASSUME, e2);
    uint64_t H4 = H2(&a, HOLR_DEDUCT, H3, H3);               /* |- e2 = e2 */
    uint64_t H5 = H2(&a, HOLR_EQ_MP, H4, H3);                /* {e2} |- e2 */
    uint64_t Hdef = H1(&a, HOLR_NEW_DEFINITION, defn);
    uint64_t Tc = T2(&a, HOLR_CONST, nT, yb);
    uint64_t H7 = H1(&a, HOLR_REFL, Tc);                     /* |- T = T */
    op(&a, HOLR_NEW_TYPEDEF);
    uv(&a, none);
    uv(&a, nmk);
    uv(&a, ndest);
    uv(&a, H7);
    S_TYPEDEF1 = a.h;
    a.h += 2;
    uint64_t H11 = H1(&a, HOLR_REFL, y);
    uint64_t H12 = H2(&a, HOLR_MK_COMB, H2_, H11);           /* |- lx y = lx y */
    S_H13_RECORD = hol_writer_records(a.w);
    uint64_t H13 = H2(&a, HOLR_TRANS, H12, Hi);              /* |- lx y = f y */
    uint64_t H14 = H2(&a, HOLR_ABS_RULE, y, H13);
    uint64_t ty[2] = {yB, yA};
    uint64_t H15 = INSTR(&a, HOLR_INST_TYPE, 1, ty, H14);
    EXPECT(&a, HOLR_EXPECT, H13, 0, NULL, c13);
    uint64_t hy[1] = {e2};
    EXPECT(&a, HOLR_EXPECT, H5, 1, hy, e2);
    EXPECT(&a, HOLR_EXPECT_ALPHA, H5, 1, hy, e2);
    op(&a, HOLR_LABEL);
    uv(&a, H13);
    uv(&a, nlab);
    REC1(&a, HOLR_EMIT, H13);
    REC1(&a, HOLR_EMIT, H13);
    REC1(&a, HOLR_EMIT, H15);
    uint64_t q = T2(&a, HOLR_VAR, nq, yb);
    uint64_t Hax = H1(&a, HOLR_NEW_AXIOM, q);
    uint64_t Hq = H1(&a, HOLR_ASSUME, q);
    uint64_t Huse = H2(&a, HOLR_DEDUCT, Hax, Hq);            /* |- q = q, uses the axiom */
    uint64_t axl[1] = {Hax};
    EXPECT_AXIOMS(&a, Huse, 1, axl);
    EXPECT_AXIOMS(&a, Hax, 1, axl);
    EXPECT_AXIOMS(&a, H13, 0, NULL);
    REC1(&a, HOLR_DROP_THM, H0);
    REC1(&a, HOLR_DROP_TERM, lxx);
    REC1(&a, HOLR_DROP_TYPE, ybbB);
    uint64_t nnat2 = NAME(&a, "nat2"), nc0 = NAME(&a, "c0");
    op(&a, HOLR_NEW_TYPE);
    uv(&a, nnat2);
    uv(&a, 0);
    op(&a, HOLR_NEW_CONSTANT);
    uv(&a, nc0);
    uv(&a, yb);
    (void)Hdef;
    S_H13 = H13;
    S_AX = Hax;
    S_AXUSE = Huse;
    S_RECORDS = hol_writer_records(a.w);
    return asm_finish(&a, len);
}

/* With HOLR_FIXTURES_DIR set, every stream built here is also written out,
 * so that tools/fixture_diff.sh can replay it with the OCaml oracle. */
static void save_fixture(const char *fmt, int a, int b, const uint8_t *bytes, size_t n) {
    const char *dir = getenv("HOLR_FIXTURES_DIR");
    if (!dir) return;
    char name[256], path[1024];
    snprintf(name, sizeof name, fmt, a, b);
    snprintf(path, sizeof path, "%s/%s.hrs", dir, name);
    FILE *f = fopen(path, "wb");
    if (!f) return;
    fwrite(bytes, 1, n, f);
    fclose(f);
}

/* ---- Replay driver with a history log ------------------------------------ */

typedef struct {
    HolReplayRecord *v;
    size_t n, cap;
} Log;

static void log_obs(void *ctx, const HolReplayRecord *rec) {
    Log *l = (Log *)ctx;
    if (l->n == l->cap) {
        l->cap = l->cap ? 2 * l->cap : 256;
        l->v = (HolReplayRecord *)realloc(l->v, l->cap * sizeof *l->v);
    }
    l->v[l->n++] = *rec;
}

static bool log_equal(const Log *a, const Log *b, size_t from) {
    if (b->n + from != a->n) return false;
    for (size_t i = 0; i < b->n; i++) {
        const HolReplayRecord *x = &a->v[from + i], *y = &b->v[i];
        if (x->index != y->index || x->opcode != y->opcode || x->outcome != y->outcome ||
            x->status != y->status || x->reason != y->reason || x->space != y->space ||
            x->first_id != y->first_id || x->count != y->count || x->digest[0] != y->digest[0] ||
            x->digest[1] != y->digest[1] || x->alpha[0] != y->alpha[0] || x->alpha[1] != y->alpha[1])
            return false;
    }
    return true;
}

typedef struct {
    HolKernel *k;
    HolReplay *r;
    Log log;
} Run;

static void run_open(Run *u, const HolConfig *cfg, HolAxiomPolicy pol, const HolReplayLimits *lim) {
    memset(u, 0, sizeof *u);
    u->k = hol_kernel_new(cfg);
    u->r = hol_replay_new(u->k, lim, pol);
    hol_replay_set_observer(u->r, log_obs, &u->log);
}

static void run_close(Run *u) {
    hol_replay_free(u->r);
    hol_kernel_free(u->k);
    free(u->log.v);
}

/* Feeds everything at once and runs to a terminal state. */
static HolReplayState run_all(Run *u, const uint8_t *b, size_t n) {
    HolReplayState st = hol_replay_feed(u->r, b, n, true);
    if (st == HOL_REPLAY_MALFORMED) return st;
    return hol_replay_resume(u->r, 0);
}

static HolReplayState replay_bytes(const uint8_t *b, size_t n, HolReason *why) {
    Run u;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    HolReplayState st = run_all(&u, b, n);
    if (why) *why = hol_replay_reason(u.r);
    run_close(&u);
    return st;
}

static uint64_t xorshift(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return *s = x;
}

/* ------------------------------------------------------------------------ */

static uint8_t *SAMPLE;
static size_t SAMPLE_LEN;
static Log REF;

static void test_reference(void) {
    SECTION("reference");
    Run u;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    CHECK(run_all(&u, SAMPLE, SAMPLE_LEN) == HOL_REPLAY_ACCEPTED);
    HolReplayInfo info;
    hol_replay_info(u.r, &info);
    CHECK(info.records == S_RECORDS && info.offset == SAMPLE_LEN);
    CHECK(info.failed == 0 && info.expectations_checked == 6 && info.emitted == 3);
    CHECK(u.log.n == S_RECORDS);
    for (size_t i = 0; i < u.log.n; i++) CHECK(u.log.v[i].index == i && u.log.v[i].outcome != HOLR_OUT_REFUSED);
    /* label */
    CHECK(hol_replay_nlabels(u.r) == 1);
    uint64_t h;
    const char *nm;
    size_t len;
    CHECK(hol_replay_label(u.r, 0, &h, &nm, &len) && h == S_H13 && len == 13 && !memcmp(nm, "TRANS_EXAMPLE", 13));
    /* deliveries: H13 twice as two occurrences, then H15 */
    HolRef d[3];
    uint64_t ord, ev[3];
    for (int i = 0; i < 3; i++) {
        CHECK(hol_replay_next(u.r, &d[i], &ord) == HOL_OK && ord == (uint64_t)i);
        hol_thm_event(u.k, d[i], &ev[i]);
    }
    HolRef none;
    CHECK(hol_replay_next(u.r, &none, &ord) == HOL_STALE);
    bool same;
    hol_thm_same_payload(u.k, d[0], d[1], &same);
    CHECK(same && ev[0] != ev[1]);
    hol_thm_same_payload(u.k, d[0], d[2], &same);
    CHECK(!same);
    /* a dropped id is no longer available; the axiom dependency is visible */
    HolRef t;
    CHECK(hol_replay_thm(u.r, 0, &t) == HOL_STALE);
    CHECK(hol_replay_thm(u.r, S_AXUSE, &t) == HOL_OK);
    bool std = true;
    hol_thm_standard(u.k, t, &std);
    CHECK(!std);
    REF = u.log;
    u.log.v = NULL;
    run_close(&u);
}

/* An output is committed with its record: an EMIT or LABEL takes its theorem
 * when it commits, so dropping the id afterwards changes neither the delivery
 * nor the label, while the id itself is gone, as DROP says. */
static void test_outputs_survive_drop(void) {
    SECTION("outputs survive drop");
    Asm a;
    asm_init(&a, 0, HOL_AXIOMS_OPEN);
    uint64_t nA = NAME(&a, "A"), nx = NAME(&a, "x"), nlab = NAME(&a, "R");
    uint64_t yA = TYVAR(&a, nA);
    uint64_t x = T2(&a, HOLR_VAR, nx, yA);
    uint64_t r = H1(&a, HOLR_REFL, x);                       /* |- x = x */
    op(&a, HOLR_LABEL);
    uv(&a, r);
    uv(&a, nlab);
    REC1(&a, HOLR_EMIT, r);
    REC1(&a, HOLR_DROP_THM, r);
    size_t n;
    uint8_t *b = asm_finish(&a, &n);
    save_fixture("emit_label_then_drop", 0, 0, b, n);
    Run u;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    /* a full collection at every record boundary: the dropped id's theorem is
     * kept by the outputs that took it, and by nothing else */
    hol_replay_feed(u.r, b, n, true);
    HolReplayState st;
    do {
        st = hol_replay_resume(u.r, 1);
        hol_gc(u.k);
    } while (st == HOL_REPLAY_RUNNING);
    CHECK(st == HOL_REPLAY_ACCEPTED);
    HolRef delivered, labelled, gone, after;
    uint64_t ord;
    CHECK(hol_replay_next(u.r, &delivered, &ord) == HOL_OK && ord == 0);
    CHECK(hol_replay_next(u.r, &after, &ord) == HOL_STALE);
    CHECK(hol_replay_nlabels(u.r) == 1);
    CHECK(hol_replay_label_thm(u.r, 0, &labelled) == HOL_OK);
    hol_gc(u.k);
    bool same = false;
    hol_thm_same_payload(u.k, delivered, labelled, &same);
    CHECK(same);
    CHECK(hol_replay_thm(u.r, r, &gone) == HOL_STALE);
    run_close(&u);
    free(b);
}

/* A delivered or labelled theorem stays what it was after its number is dropped,
 * whatever is made and collected afterwards: |- x_i = x_i for each of many i,
 * handed over and dropped, against the same theorem made anew at the end. */
static void check_outputs_after_drop(bool label, uint64_t budget) {
    enum { COUNT = 30000 };
    Asm a;
    asm_init(&a, 0, HOL_AXIOMS_OPEN);
    uint64_t yA = TYVAR(&a, NAME(&a, "A")), first = a.n;
    for (int i = 0; i < COUNT; i++) {
        char text[32];
        snprintf(text, sizeof text, "x%d", i);
        NAME(&a, text);
    }
    for (int i = 0; i < COUNT; i++) {
        uint64_t x = T2(&a, HOLR_VAR, first + (uint64_t)i, yA), r = H1(&a, HOLR_REFL, x);
        REC1(&a, label ? HOLR_LABEL : HOLR_EMIT, r);
        if (label) uv(&a, first + (uint64_t)i);
        REC1(&a, HOLR_DROP_THM, r);
        REC1(&a, HOLR_DROP_TERM, x);
    }
    uint64_t anew = a.h;
    for (int i = 0; i < COUNT; i++) H1(&a, HOLR_REFL, T2(&a, HOLR_VAR, first + (uint64_t)i, yA));
    size_t n;
    uint8_t *b = asm_finish(&a, &n);
    HolKernel *k = hol_kernel_new(NULL);
    HolReplay *r = hol_replay_new(k, NULL, HOL_AXIOMS_OPEN);
    hol_replay_feed(r, b, n, true);
    HolReplayState st;
    do {
        st = hol_replay_resume(r, budget);
        if (budget) hol_gc(k);
    } while (st == HOL_REPLAY_RUNNING);
    CHECK(st == HOL_REPLAY_ACCEPTED);
    unsigned other = 0;
    for (int i = 0; i < COUNT; i++) {
        HolRef got, want;
        uint64_t ord;
        bool same = false;
        HolStatus have = label ? hol_replay_label_thm(r, (size_t)i, &got) : hol_replay_next(r, &got, &ord);
        if (have != HOL_OK || hol_replay_thm(r, anew + (uint64_t)i, &want) != HOL_OK ||
            hol_thm_same_payload(k, got, want, &same) != HOL_OK || !same)
            other++;
    }
    CHECK(other == 0);
    hol_replay_free(r);
    hol_kernel_free(k);
    free(b);
}

static void test_outputs_stay_what_they_were(void) {
    SECTION("outputs stay what they were");
    for (int label = 0; label < 2; label++) {
        check_outputs_after_drop(label, 0);
        check_outputs_after_drop(label, 997);
    }
}

static void test_truncation_and_prefixes(void) {
    SECTION("truncation");
    unsigned bad = 0;
    for (size_t cut = 0; cut < SAMPLE_LEN; cut++) {
        if (cut % 5 == 0) save_fixture("trunc-%d", (int)cut, 0, SAMPLE, cut);
        /* as final input: always malformed (truncated or missing END) */
        HolReason why;
        HolReplayState st = replay_bytes(SAMPLE, cut, &why);
        if (st != HOL_REPLAY_MALFORMED) bad++;
        /* as a non-final prefix: never malformed; completing it gives the
         * reference history */
        Run u;
        run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
        hol_replay_feed(u.r, SAMPLE, cut, false);
        st = hol_replay_resume(u.r, 0);
        if (st != HOL_REPLAY_NEED_INPUT) bad++;
        hol_replay_feed(u.r, SAMPLE + cut, SAMPLE_LEN - cut, true);
        st = hol_replay_resume(u.r, 0);
        if (st != HOL_REPLAY_ACCEPTED || !log_equal(&REF, &u.log, 0)) bad++;
        run_close(&u);
    }
    CHECK(bad == 0);
    printf("  truncation: %zu cut points, each rejected when final and resumable when not\n", SAMPLE_LEN);
}

static void test_bit_flips(void) {
    SECTION("bit-flips");
    uint8_t *m = (uint8_t *)malloc(SAMPLE_LEN);
    unsigned accepted = 0, total = 0;
    unsigned by_state[6] = {0};
    for (size_t i = 0; i < SAMPLE_LEN; i++)
        for (int b = 0; b < 8; b++) {
            memcpy(m, SAMPLE, SAMPLE_LEN);
            m[i] ^= (uint8_t)(1u << b);
            if ((i * 8 + (size_t)b) % 3 == 0) save_fixture("flip-%d-%d", (int)i, b, m, SAMPLE_LEN);
            HolReplayState st = replay_bytes(m, SAMPLE_LEN, NULL);
            by_state[st]++;
            if (st == HOL_REPLAY_ACCEPTED) accepted++;
            total++;
        }
    CHECK(accepted == 0); /* the END checksum covers every byte */
    printf("  bit flips: %u single-bit mutants: %u malformed, %u refused, %u accepted\n", total,
           by_state[HOL_REPLAY_MALFORMED], by_state[HOL_REPLAY_REFUSED], accepted);
    free(m);
}

static void test_garbage(void) {
    SECTION("garbage");
    uint64_t seed = 0x9e3779b97f4a7c15ULL;
    size_t hdr = 44; /* magic + sha + four one-byte varints */
    uint8_t buf[512];
    unsigned crashes_avoided = 0;
    for (int it = 0; it < 20000; it++) {
        size_t n = hdr + xorshift(&seed) % (sizeof buf - hdr);
        memcpy(buf, SAMPLE, hdr);
        for (size_t i = hdr; i < n; i++) buf[i] = (uint8_t)xorshift(&seed);
        /* bias towards valid opcodes */
        if (n > hdr && (it & 1)) buf[hdr] = (uint8_t)(xorshift(&seed) % 0x43);
        if (it % 50 == 0) save_fixture("garbage-%d", it, 0, buf, n);
        HolReplayState st = replay_bytes(buf, n, NULL);
        CHECK(st != HOL_REPLAY_ACCEPTED && st != HOL_REPLAY_RUNNING && st != HOL_REPLAY_NEED_INPUT);
        crashes_avoided++;
    }
    /* garbage spliced into the middle of the valid sample */
    for (int it = 0; it < 5000; it++) {
        size_t at = hdr + xorshift(&seed) % (SAMPLE_LEN - hdr), k = 1 + xorshift(&seed) % 6;
        uint8_t *m = (uint8_t *)malloc(SAMPLE_LEN + k);
        memcpy(m, SAMPLE, at);
        for (size_t i = 0; i < k; i++) m[at + i] = (uint8_t)xorshift(&seed);
        memcpy(m + at + k, SAMPLE + at, SAMPLE_LEN - at);
        if (it % 25 == 0) save_fixture("splice-%d", it, 0, m, SAMPLE_LEN + k);
        CHECK(replay_bytes(m, SAMPLE_LEN + k, NULL) != HOL_REPLAY_ACCEPTED);
        free(m);
    }
    printf("  garbage: %u random streams and 5000 splices rejected\n", crashes_avoided);
}

static void test_splits(void) {
    SECTION("splits");
    size_t chunks[] = {1, 2, 3, 5, 7, 16, 64, 333};
    unsigned bad = 0;
    for (size_t c = 0; c < sizeof chunks / sizeof chunks[0]; c++)
        for (uint64_t budget = 0; budget <= 3; budget++) {
            Run u;
            run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
            size_t fed = 0;
            HolReplayState st = HOL_REPLAY_NEED_INPUT;
            for (int guard = 0; guard < 1 << 20; guard++) {
                if (st == HOL_REPLAY_NEED_INPUT) {
                    size_t n = SAMPLE_LEN - fed < chunks[c] ? SAMPLE_LEN - fed : chunks[c];
                    st = hol_replay_feed(u.r, SAMPLE + fed, n, fed + n == SAMPLE_LEN);
                    fed += n;
                }
                st = hol_replay_resume(u.r, budget);
                if (st != HOL_REPLAY_RUNNING && st != HOL_REPLAY_NEED_INPUT) break;
            }
            if (st != HOL_REPLAY_ACCEPTED || !log_equal(&REF, &u.log, 0)) bad++;
            run_close(&u);
        }
    /* random splits of both */
    uint64_t seed = 12345;
    for (int it = 0; it < 300; it++) {
        Run u;
        run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
        size_t fed = 0;
        HolReplayState st = HOL_REPLAY_NEED_INPUT;
        for (int guard = 0; guard < 1 << 20; guard++) {
            if (st == HOL_REPLAY_NEED_INPUT || (xorshift(&seed) & 3) == 0) {
                if (fed < SAMPLE_LEN) {
                    size_t n = 1 + xorshift(&seed) % 40;
                    if (n > SAMPLE_LEN - fed) n = SAMPLE_LEN - fed;
                    st = hol_replay_feed(u.r, SAMPLE + fed, n, fed + n == SAMPLE_LEN);
                    fed += n;
                }
            }
            st = hol_replay_resume(u.r, xorshift(&seed) % 4);
            if (st != HOL_REPLAY_RUNNING && st != HOL_REPLAY_NEED_INPUT) break;
        }
        if (st != HOL_REPLAY_ACCEPTED || !log_equal(&REF, &u.log, 0)) bad++;
        run_close(&u);
    }
    CHECK(bad == 0);
}

static void test_resource_retry(void) {
    SECTION("resource-retry");
    /* count kernel allocations of a clean run */
    Run u;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    uint64_t a0 = hol_test_allocations(u.k);
    run_all(&u, SAMPLE, SAMPLE_LEN);
    uint64_t total = hol_test_allocations(u.k) - a0;
    run_close(&u);
    unsigned bad = 0, hit = 0;
    for (uint64_t n = 1; n <= total + 3; n++) {
        run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
        hol_test_fail_allocation(u.k, n, false);
        hol_replay_feed(u.r, SAMPLE, SAMPLE_LEN, true);
        HolReplayState st = hol_replay_resume(u.r, 0);
        if (st == HOL_REPLAY_RESOURCE) {
            hit++;
            if (hol_replay_status(u.r) != HOL_NOMEM) bad++;
            st = hol_replay_resume(u.r, 0); /* the failure was one-shot */
        }
        if (st != HOL_REPLAY_ACCEPTED || !log_equal(&REF, &u.log, 0)) bad++;
        run_close(&u);
    }
    CHECK(bad == 0);
    CHECK(hit > 20);
    /* sticky failure: stays RESOURCE, commits nothing more, then recovers */
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    hol_replay_feed(u.r, SAMPLE, SAMPLE_LEN, true);
    hol_replay_resume(u.r, 40);
    size_t before = u.log.n;
    hol_test_fail_allocation(u.k, 1, true);
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_RESOURCE);
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_RESOURCE);
    CHECK(u.log.n <= before + 40);
    hol_test_fail_allocation(u.k, 0, false);
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_ACCEPTED && log_equal(&REF, &u.log, 0));
    run_close(&u);
    /* fuel exhaustion and interrupts are retryable resource failures too;
     * they are checked every 1024 work units, so use one heavy record */
    Asm a;
    asm_init(&a, 0, HOL_AXIOMS_OPEN);
    uint64_t nA = NAME(&a, "A"), nfun = NAME(&a, "fun"), nx = NAME(&a, "x"), ny = NAME(&a, "y"),
             nf = NAME(&a, "f");
    uint64_t yA = TYVAR(&a, nA), yAA = FUN(&a, nfun, yA, yA);
    uint64_t x = T2(&a, HOLR_VAR, nx, yA), y = T2(&a, HOLR_VAR, ny, yA), f = T2(&a, HOLR_VAR, nf, yAA);
    uint64_t t = x;
    for (int i = 0; i < 5000; i++) t = T2(&a, HOLR_COMB, f, t);
    uint64_t th = H1(&a, HOLR_REFL, t);
    uint64_t pr[2] = {y, x};
    INSTR(&a, HOLR_INST, 1, pr, th);
    size_t hlen;
    uint8_t *heavy = asm_finish(&a, &hlen);
    save_fixture("heavy", 0, 0, heavy, hlen);
    Log ref2 = {0};
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    CHECK(run_all(&u, heavy, hlen) == HOL_REPLAY_ACCEPTED);
    ref2 = u.log;
    u.log.v = NULL;
    run_close(&u);
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    hol_set_fuel(u.k, 2000);
    hol_replay_feed(u.r, heavy, hlen, true);
    HolReplayState st = hol_replay_resume(u.r, 0);
    CHECK(st == HOL_REPLAY_RESOURCE && hol_replay_status(u.r) == HOL_INTERRUPTED &&
          hol_replay_reason(u.r) == HOL_R_FUEL);
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_RESOURCE); /* still not enough */
    hol_set_fuel(u.k, 0);
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_ACCEPTED && log_equal(&ref2, &u.log, 0));
    run_close(&u);
    volatile int flag = 1;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    hol_set_interrupt(u.k, &flag);
    hol_replay_feed(u.r, heavy, hlen, true);
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_RESOURCE && hol_replay_reason(u.r) == HOL_R_INTERRUPT);
    flag = 0;
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_ACCEPTED && log_equal(&ref2, &u.log, 0));
    run_close(&u);
    free(ref2.v);
    free(heavy);
    printf("  resource retry: %u injected allocation failures retried to the reference history\n", hit);
}

static void test_gc_and_collisions(void) {
    SECTION("gc-collisions");
    /* a full collection at every record boundary */
    Run u;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    hol_replay_feed(u.r, SAMPLE, SAMPLE_LEN, true);
    HolReplayState st;
    do {
        st = hol_replay_resume(u.r, 1);
        hol_gc(u.k);
    } while (st == HOL_REPLAY_RUNNING);
    CHECK(st == HOL_REPLAY_ACCEPTED && log_equal(&REF, &u.log, 0));
    HolStats s;
    hol_stats(u.k, &s);
    CHECK(s.gc_runs >= S_RECORDS);
    /* delivered references survive collections */
    HolRef d;
    uint64_t ord;
    CHECK(hol_replay_next(u.r, &d, &ord) == HOL_OK);
    hol_gc(u.k);
    uint64_t dg = 0;
    CHECK(hol_digest(u.k, d, &dg) == HOL_OK && dg == REF.v[S_H13_RECORD].digest[0]);
    run_close(&u);
    HolConfig cfg;
    memset(&cfg, 0, sizeof cfg);
    cfg.use_hash_mask = true;
    cfg.hash_mask = 0;
    run_open(&u, &cfg, HOL_AXIOMS_OPEN, NULL);
    CHECK(run_all(&u, SAMPLE, SAMPLE_LEN) == HOL_REPLAY_ACCEPTED && log_equal(&REF, &u.log, 0));
    run_close(&u);
}

static void test_clones(void) {
    SECTION("clones");
    unsigned bad = 0;
    for (uint64_t k = 0; k <= S_RECORDS; k++) {
        Run u;
        run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
        hol_replay_feed(u.r, SAMPLE, SAMPLE_LEN, true);
        if (k) hol_replay_resume(u.r, k);
        HolReplay *c = hol_replay_clone(u.r);
        Log cl = {0};
        hol_replay_set_observer(c, log_obs, &cl);
        HolReplayState s1 = hol_replay_resume(u.r, 0), s2 = hol_replay_resume(c, 0);
        if (s1 != HOL_REPLAY_ACCEPTED || s2 != HOL_REPLAY_ACCEPTED) bad++;
        if (!log_equal(&REF, &u.log, 0) || !log_equal(&REF, &cl, (size_t)k)) bad++;
        /* the type definition theorems: shared when the checkpoint is after
         * the definition, separate incompatible branches otherwise */
        HolRef t1, t2, mixed;
        hol_replay_thm(u.r, S_TYPEDEF1, &t1);
        hol_replay_thm(c, S_TYPEDEF1, &t2);
        bool same = false;
        hol_thm_same_payload(u.k, t1, t2, &same);
        HolStatus ms = hol_DEDUCT_ANTISYM_RULE(u.k, t1, t2, &mixed);
        bool after = false;
        for (size_t i = 0; i < REF.n && i < k; i++)
            if (REF.v[i].opcode == HOLR_NEW_TYPEDEF) after = true;
        if (after ? !(same && ms == HOL_OK) : !(!same && ms == HOL_FOREIGN)) bad++;
        hol_replay_free(c);
        free(cl.v);
        run_close(&u);
    }
    CHECK(bad == 0);
}

/* A probe-mode stream with refusals and dependent failures. */
static uint8_t *probe_stream(size_t *len, uint32_t flags) {
    Asm a;
    asm_init(&a, flags, HOL_AXIOMS_OPEN);
    uint64_t nA = NAME(&a, "A"), nx = NAME(&a, "x"), ny = NAME(&a, "y");
    uint64_t yA = TYVAR(&a, nA);
    uint64_t x = T2(&a, HOLR_VAR, nx, yA), y = T2(&a, HOLR_VAR, ny, yA);
    uint64_t rx = H1(&a, HOLR_REFL, x), ry = H1(&a, HOLR_REFL, y);
    uint64_t bad = H2(&a, HOLR_TRANS, rx, ry); /* refused: x <> y */
    op(&a, HOLR_EXPECT_REFUSED);
    uint64_t dep = H2(&a, HOLR_TRANS, bad, bad); /* dependent failure */
    op(&a, HOLR_EXPECT_REFUSED);
    uint64_t ok = H2(&a, HOLR_TRANS, rx, rx);
    (void)dep;
    op(&a, HOLR_EXPECT_REFUSED); /* check fails: the last record succeeded */
    T2(&a, HOLR_COMB, x, x);     /* term refused: x is not a function */
    op(&a, HOLR_EXPECT_REFUSED);
    REC1(&a, HOLR_DROP_THM, bad); /* dropping a FAILED id is allowed */
    REC1(&a, HOLR_EMIT, ok);
    return asm_finish(&a, len);
}

static void test_probe(void) {
    SECTION("probe");
    size_t len;
    uint8_t *b = probe_stream(&len, HOLR_FLAG_PROBE);
    save_fixture("probe", 0, 0, b, len);
    Run u;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    CHECK(run_all(&u, b, len) == HOL_REPLAY_ACCEPTED);
    HolReplayInfo info;
    hol_replay_info(u.r, &info);
    CHECK(info.failed == 4 && info.expectations_checked == 4);
    int refused = 0, dep = 0, failed_checks = 0;
    for (size_t i = 0; i < u.log.n; i++) {
        if (u.log.v[i].outcome == HOLR_OUT_REFUSED) refused++;
        if (u.log.v[i].outcome == HOLR_OUT_DEPFAIL) dep++;
        if (u.log.v[i].outcome == HOLR_OUT_CHECK && u.log.v[i].status == HOL_REFUSED) failed_checks++;
    }
    CHECK(refused == 2 && dep == 1 && failed_checks == 1);
    run_close(&u);
    free(b);
    /* strict mode: absorbing at the first refusal */
    b = probe_stream(&len, 0);
    save_fixture("probe-strict", 0, 0, b, len);
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    CHECK(run_all(&u, b, len) == HOL_REPLAY_REFUSED);
    CHECK(hol_replay_status(u.r) == HOL_REFUSED && hol_replay_reason(u.r) == HOL_R_TRANS);
    hol_replay_info(u.r, &info);
    CHECK(info.records == 8); /* NAME x3, TYVAR, VAR x2, REFL x2; TRANS does not commit */
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_REFUSED);
    CHECK(hol_replay_feed(u.r, b, 1, true) == HOL_REPLAY_REFUSED);
    run_close(&u);
    free(b);
}

/* Validation order: every id is checked before anything executes, so an
 * undefined id makes a record malformed even when an earlier operand is a
 * FAILED placeholder; with no bad id, a FAILED operand gives DEPFAIL. */
static void test_validation_order(void) {
    SECTION("validation-order");
    for (int variant = 0; variant < 4; variant++) {
        Asm a;
        asm_init(&a, HOLR_FLAG_PROBE, HOL_AXIOMS_OPEN);
        uint64_t nA = NAME(&a, "A"), nx = NAME(&a, "x"), ny = NAME(&a, "y");
        uint64_t yA = TYVAR(&a, nA);
        uint64_t x = T2(&a, HOLR_VAR, nx, yA), y = T2(&a, HOLR_VAR, ny, yA);
        uint64_t rx = H1(&a, HOLR_REFL, x), ry = H1(&a, HOLR_REFL, y);
        uint64_t bad = H2(&a, HOLR_TRANS, rx, ry);
        uint64_t future = 1000;
        switch (variant) {
        case 0: H2(&a, HOLR_TRANS, bad, future); break;
        case 1: H2(&a, HOLR_TRANS, future, bad); break;
        case 2: H2(&a, HOLR_TRANS, bad, rx); break;
        case 3: REC1(&a, HOLR_DROP_THM, rx); H2(&a, HOLR_TRANS, bad, rx); break;
        }
        size_t len;
        uint8_t *b = asm_finish(&a, &len);
        save_fixture("valorder-%d", variant, 0, b, len);
        HolReason why;
        HolReplayState st = replay_bytes(b, len, &why);
        if (variant == 2) CHECK(st == HOL_REPLAY_ACCEPTED);
        else if (variant == 3) CHECK(st == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_DROPPED_REF);
        else CHECK(st == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_FUTURE_REF);
        free(b);
    }
}

static void test_end_and_header(void) {
    SECTION("end-header");
    HolReason why;
    /* trailing byte after END */
    uint8_t *m = (uint8_t *)malloc(SAMPLE_LEN + 1);
    memcpy(m, SAMPLE, SAMPLE_LEN);
    m[SAMPLE_LEN] = 0;
    save_fixture("trailing", 0, 0, m, SAMPLE_LEN + 1);
    CHECK(replay_bytes(m, SAMPLE_LEN + 1, &why) == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_TRAILING);
    /* bytes after END in a later feed */
    Run u;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    hol_replay_feed(u.r, m, SAMPLE_LEN + 1, false);
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_MALFORMED &&
          hol_replay_reason(u.r) == HOL_R_STREAM_TRAILING);
    run_close(&u);
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    hol_replay_feed(u.r, SAMPLE, SAMPLE_LEN, false);
    CHECK(hol_replay_resume(u.r, 0) == HOL_REPLAY_ACCEPTED);
    CHECK(hol_replay_feed(u.r, m, 1, true) == HOL_REPLAY_MALFORMED &&
          hol_replay_reason(u.r) == HOL_R_STREAM_AFTER_END);
    run_close(&u);
    free(m);
    /* wrong count / checksum in END: rebuild the END record by hand */
    Asm a;
    asm_init(&a, 0, HOL_AXIOMS_OPEN);
    NAME(&a, "A");
    size_t dl;
    const uint8_t *data = hol_writer_data(a.w, &dl);
    uint8_t buf[256];
    memcpy(buf, data, dl);
    hol_writer_free(a.w);
    /* compute the proper checksum with a writer, then corrupt fields */
    asm_init(&a, 0, HOL_AXIOMS_OPEN);
    NAME(&a, "A");
    size_t full;
    uint8_t *good = asm_finish(&a, &full);
    CHECK(replay_bytes(good, full, NULL) == HOL_REPLAY_ACCEPTED);
    memcpy(buf, good, full);
    buf[dl + 1] = 2; /* record count 1 -> 2 */
    save_fixture("bad-count", 0, 0, buf, full);
    CHECK(replay_bytes(buf, full, &why) == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_COUNT);
    memcpy(buf, good, full);
    buf[full - 1] ^= 0x80; /* checksum */
    save_fixture("bad-checksum", 0, 0, buf, full);
    CHECK(replay_bytes(buf, full, &why) == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_CHECKSUM);
    /* missing END */
    save_fixture("missing-end", 0, 0, good, dl);
    CHECK(replay_bytes(good, dl, &why) == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_MISSING_END);
    /* header fields: magic, kernel id, version, profile, policy, flags */
    struct { size_t at; uint8_t val; HolReason why; } h[] = {
        {0, 'X', HOL_R_STREAM_MAGIC},   {8, 0x00, HOL_R_STREAM_HEADER},
        {40, 2, HOL_R_STREAM_VERSION},  {41, 1, HOL_R_STREAM_HEADER},
        {42, 3, HOL_R_STREAM_HEADER},   {43, 2, HOL_R_STREAM_HEADER},
    };
    for (size_t i = 0; i < sizeof h / sizeof h[0]; i++) {
        memcpy(buf, good, full);
        buf[h[i].at] = h[i].val;
        if (h[i].at != 42) save_fixture("header-%d", (int)h[i].at, 0, buf, full); /* policy: native only */
        CHECK(replay_bytes(buf, full, &why) == HOL_REPLAY_MALFORMED && why == h[i].why);
    }
    /* integers: at most 9 bytes, minimal, below 2^62 */
    memcpy(buf, good, 44);
    buf[44] = HOLR_NAME;
    for (int i = 0; i < 9; i++) buf[45 + i] = 0xff;
    save_fixture("int-%d", 0, 0, buf, 54);
    CHECK(replay_bytes(buf, 54, &why) == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_INTEGER);
    buf[45] = 0x81;
    buf[46] = 0x00; /* 1 encoded in two bytes */
    save_fixture("int-%d", 1, 0, buf, 47);
    CHECK(replay_bytes(buf, 47, &why) == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_INTEGER);
    for (int i = 0; i < 8; i++) buf[45 + i] = 0x80;
    buf[53] = 0x40; /* 2^62 */
    save_fixture("int-%d", 2, 0, buf, 54);
    CHECK(replay_bytes(buf, 54, &why) == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_INTEGER);
    buf[53] = 0x3f; /* 2^62 - 2^56: a well-formed integer, but too long a name */
    CHECK(replay_bytes(buf, 54, &why) == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_LIMIT);
    /* unknown opcode */
    memcpy(buf, good, 44);
    buf[44] = 0x50;
    save_fixture("bad-opcode", 0, 0, buf, 45);
    CHECK(replay_bytes(buf, 45, &why) == HOL_REPLAY_MALFORMED && why == HOL_R_STREAM_OPCODE);
    free(good);
}

static void test_limits(void) {
    SECTION("limits");
    HolReplayLimits lim;
    Run u;
    memset(&lim, 0, sizeof lim);
    lim.max_buffered_bytes = 100;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, &lim);
    CHECK(hol_replay_feed(u.r, SAMPLE, SAMPLE_LEN, true) == HOL_REPLAY_MALFORMED &&
          hol_replay_status(u.r) == HOL_LIMIT);
    run_close(&u);
    /* the buffer limit bounds unconsumed input only: a stream larger than
     * the limit streams through in small chunks */
    lim.max_buffered_bytes = 200;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, &lim);
    size_t fed = 0;
    HolReplayState st = HOL_REPLAY_NEED_INPUT;
    while (fed < SAMPLE_LEN && (st == HOL_REPLAY_NEED_INPUT || st == HOL_REPLAY_RUNNING)) {
        size_t n = SAMPLE_LEN - fed < 50 ? SAMPLE_LEN - fed : 50;
        st = hol_replay_feed(u.r, SAMPLE + fed, n, fed + n == SAMPLE_LEN);
        fed += n;
        if (st == HOL_REPLAY_NEED_INPUT || st == HOL_REPLAY_RUNNING) st = hol_replay_resume(u.r, 0);
    }
    CHECK(st == HOL_REPLAY_ACCEPTED && log_equal(&REF, &u.log, 0));
    run_close(&u);
    struct { int which; uint64_t v; } cases[] = {{0, 10}, {1, 3}, {2, 1}, {3, 1}};
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
        memset(&lim, 0, sizeof lim);
        if (cases[i].which == 0) lim.max_records = cases[i].v;
        if (cases[i].which == 1) lim.max_ids = cases[i].v;
        if (cases[i].which == 2) lim.max_name_bytes = (uint32_t)cases[i].v;
        if (cases[i].which == 3) lim.max_operands = (uint32_t)cases[i].v;
        run_open(&u, NULL, HOL_AXIOMS_OPEN, &lim);
        CHECK(run_all(&u, SAMPLE, SAMPLE_LEN) == HOL_REPLAY_MALFORMED && hol_replay_reason(u.r) == HOL_R_STREAM_LIMIT);
        run_close(&u);
    }
}

static void test_policy(void) {
    SECTION("policy");
    /* the sample has a user axiom: refused under a STANDARD host policy */
    Run u;
    run_open(&u, NULL, HOL_AXIOMS_STANDARD, NULL);
    CHECK(run_all(&u, SAMPLE, SAMPLE_LEN) == HOL_REPLAY_REFUSED && hol_replay_status(u.r) == HOL_POLICY);
    run_close(&u);
    /* a stream declaring SEALED in its header */
    Asm a;
    asm_init(&a, 0, HOL_AXIOMS_SEALED);
    uint64_t nb = NAME(&a, "bool"), nq = NAME(&a, "q");
    uint64_t yb = TYAPP(&a, nb, 0, NULL);
    uint64_t q = T2(&a, HOLR_VAR, nq, yb);
    H1(&a, HOLR_NEW_AXIOM, q);
    size_t len;
    uint8_t *b = asm_finish(&a, &len);
    CHECK(replay_bytes(b, len, NULL) == HOL_REPLAY_REFUSED);
    free(b);
    /* a POLICY record cannot loosen; tightening mid-stream applies */
    asm_init(&a, HOLR_FLAG_PROBE, HOL_AXIOMS_OPEN);
    nb = NAME(&a, "bool");
    nq = NAME(&a, "q");
    yb = TYAPP(&a, nb, 0, NULL);
    q = T2(&a, HOLR_VAR, nq, yb);
    H1(&a, HOLR_NEW_AXIOM, q);       /* ok */
    REC1(&a, HOLR_POLICY, HOL_AXIOMS_SEALED);
    REC1(&a, HOLR_POLICY, HOL_AXIOMS_OPEN); /* no-op: already tighter */
    H1(&a, HOLR_NEW_AXIOM, q);       /* refused */
    op(&a, HOLR_EXPECT_REFUSED);
    b = asm_finish(&a, &len);
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    CHECK(run_all(&u, b, len) == HOL_REPLAY_ACCEPTED);
    HolReplayInfo info;
    hol_replay_info(u.r, &info);
    CHECK(info.failed == 1);
    HolRef env;
    HolAxiomPolicy p;
    hol_replay_env(u.r, &env);
    CHECK(hol_env_policy(u.k, env, &p) == HOL_OK && p == HOL_AXIOMS_SEALED);
    run_close(&u);
    free(b);
}

static void test_expect_axioms_exactness(void) {
    SECTION("expect-axioms");
    /* EXPECT_AXIOMS lists NEW_AXIOM output ids as a set: order is free,
     * repetition fails, and a theorem with the same payload as an axiom is
     * not the axiom's id. */
    for (int variant = 0; variant < 5; variant++) {
        Asm a;
        asm_init(&a, HOLR_FLAG_PROBE, HOL_AXIOMS_OPEN);
        uint64_t nb = NAME(&a, "bool"), np = NAME(&a, "p"), nq = NAME(&a, "q");
        uint64_t yb = TYAPP(&a, nb, 0, NULL);
        uint64_t p = T2(&a, HOLR_VAR, np, yb), q = T2(&a, HOLR_VAR, nq, yb);
        uint64_t ap = H1(&a, HOLR_NEW_AXIOM, p), aq = H1(&a, HOLR_NEW_AXIOM, q);
        uint64_t both = H2(&a, HOLR_DEDUCT, ap, aq); /* |- p = q from both axioms */
        uint64_t rp = H1(&a, HOLR_REFL, p);
        uint64_t again = H2(&a, HOLR_EQ_MP, rp, ap); /* |- p: same payload as ap */
        uint64_t l[2];
        switch (variant) {
        case 0: l[0] = ap; l[1] = aq; EXPECT_AXIOMS(&a, both, 2, l); break;
        case 1: l[0] = aq; l[1] = ap; EXPECT_AXIOMS(&a, both, 2, l); break;
        case 2: l[0] = ap; l[1] = ap; EXPECT_AXIOMS(&a, both, 2, l); break;
        case 3: l[0] = again; EXPECT_AXIOMS(&a, again, 1, l); break;
        case 4: l[0] = ap; EXPECT_AXIOMS(&a, again, 1, l); break;
        }
        size_t len;
        uint8_t *b = asm_finish(&a, &len);
        save_fixture("axioms-%d", variant, 0, b, len);
        Run u;
        run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
        CHECK(run_all(&u, b, len) == HOL_REPLAY_ACCEPTED);
        HolReplayInfo info;
        hol_replay_info(u.r, &info);
        bool expect_ok = variant == 0 || variant == 1 || variant == 4;
        CHECK(info.failed == (expect_ok ? 0u : 1u));
        run_close(&u);
        free(b);
    }
}

static void test_streaming_memory(void) {
    SECTION("streaming");
    /* replay keeps only unconsumed bytes: offset keeps counting */
    Run u;
    run_open(&u, NULL, HOL_AXIOMS_OPEN, NULL);
    for (size_t fed = 0; fed < SAMPLE_LEN; fed += 10) {
        size_t n = SAMPLE_LEN - fed < 10 ? SAMPLE_LEN - fed : 10;
        hol_replay_feed(u.r, SAMPLE + fed, n, fed + n == SAMPLE_LEN);
        hol_replay_resume(u.r, 0);
    }
    HolReplayInfo info;
    hol_replay_info(u.r, &info);
    CHECK(hol_replay_state(u.r) == HOL_REPLAY_ACCEPTED && info.offset == SAMPLE_LEN);
    run_close(&u);
}

/* All four streams make true claims in their own theories and use the same
 * label. A caller requests |- pick = pick with pick defined as the first
 * projection. Check each part of that request outside the stream. */
static void test_requested_theorem(void) {
    SECTION("requested theorem and defining equation");
    enum { FIRST, SECOND, OTHER_GOAL, EXTRA_HYP };
    for (int variant = FIRST; variant <= EXTRA_HYP; variant++) {
        Asm a;
        asm_init(&a, 0, HOL_AXIOMS_SEALED);
        uint64_t nb = NAME(&a, "bool"), nf = NAME(&a, "fun"), neq = NAME(&a, "=");
        uint64_t np = NAME(&a, "pick"), label = NAME(&a, "PICK_REFL");
        uint64_t b = TYAPP(&a, nb, 0, NULL);
        uint64_t pair = FUN(&a, nf, b, FUN(&a, nf, b, b));
        uint64_t eqty = FUN(&a, nf, pair, FUN(&a, nf, pair, b));
        uint64_t eq = T2(&a, HOLR_CONST, neq, eqty);
        uint64_t x = T2(&a, HOLR_VAR, NAME(&a, "x"), b);
        uint64_t y = T2(&a, HOLR_VAR, NAME(&a, "y"), b);
        uint64_t body = T2(&a, HOLR_ABS, y, variant == SECOND ? y : x);
        uint64_t rhs = T2(&a, HOLR_ABS, x, body);
        uint64_t lhs = T2(&a, HOLR_VAR, np, pair);
        uint64_t def = T2(&a, HOLR_COMB, T2(&a, HOLR_COMB, eq, lhs), rhs);
        REC1(&a, HOLR_DROP_THM, H1(&a, HOLR_NEW_DEFINITION, def));
        uint64_t pick = T2(&a, HOLR_CONST, np, pair);
        uint64_t side = variant == OTHER_GOAL ? rhs : pick;
        uint64_t claim = T2(&a, HOLR_COMB, T2(&a, HOLR_COMB, eq, side), side);
        bool assumes = variant == EXTRA_HYP;
        uint64_t proof = assumes ? H1(&a, HOLR_ASSUME, claim) : H1(&a, HOLR_REFL, side);
        EXPECT(&a, HOLR_EXPECT_ALPHA, proof, assumes ? 1 : 0, &claim, claim);
        op(&a, HOLR_LABEL);
        uv(&a, proof);
        uv(&a, label);
        REC1(&a, HOLR_EMIT, proof);
        REC1(&a, HOLR_DROP_THM, proof);
        size_t length;
        uint8_t *bytes = asm_finish(&a, &length);
        Run u;
        run_open(&u, NULL, HOL_AXIOMS_SEALED, NULL);
        CHECK(run_all(&u, bytes, length) == HOL_REPLAY_ACCEPTED);
        free(bytes);
        hol_gc(u.k);

        /* Build the requested type, body and goal independently of stream IDs.
         * Different binder names deliberately exercise alpha comparison. */
        HolRef env = 0, boolean = 0, l = 0, r = 0, inner = 0, first = 0, ty = 0;
        HolRef constant = 0, equation = 0, goal = 0, decl = 0, answer = 0, term = 0;
        CHECK(hol_replay_env(u.r, &env) == HOL_OK);
        CHECK(hol_bool_ty(u.k, &boolean) == HOL_OK);
        CHECK(hol_mk_var(u.k, "l", boolean, &l) == HOL_OK);
        CHECK(hol_mk_var(u.k, "r", boolean, &r) == HOL_OK);
        CHECK(hol_mk_abs(u.k, r, l, &inner) == HOL_OK);
        CHECK(hol_mk_abs(u.k, l, inner, &first) == HOL_OK);
        CHECK(hol_type_of(u.k, first, &ty) == HOL_OK);
        CHECK(hol_mk_const_at(u.k, env, "pick", ty, &constant) == HOL_OK);
        CHECK(hol_mk_eq(u.k, constant, first, &equation) == HOL_OK);
        CHECK(hol_mk_eq(u.k, constant, constant, &goal) == HOL_OK);
        size_t count = 0;
        bool same_def = false, same_goal = false;
        CHECK(hol_env_definitions(u.k, env, &decl, 1, &count) == HOL_OK && count == 1);
        CHECK(hol_thm_concl(u.k, decl, &term) == HOL_OK);
        CHECK(hol_aconv(u.k, term, equation, &same_def) == HOL_OK);
        uint64_t ordinal = 0;
        CHECK(hol_replay_next(u.r, &answer, &ordinal) == HOL_OK && ordinal == 0);
        CHECK(hol_thm_concl(u.k, answer, &term) == HOL_OK);
        CHECK(hol_aconv(u.k, term, goal, &same_goal) == HOL_OK);
        CHECK(hol_thm_nhyps(u.k, answer, &count) == HOL_OK);
        CHECK(same_def == (variant != SECOND));
        CHECK(same_goal == (variant != OTHER_GOAL));
        CHECK(count == (size_t)assumes);
        CHECK((same_def && same_goal && !count) == (variant == FIRST));
        run_close(&u);
    }
}


/* Compares fast native replay (obs == NULL) against slow/observer replay
 * (obs != NULL) on the exact same stream bytes and options: terminal verdict,
 * status/reason, stream position, record/check/fail counts, committed
 * environment digest, emitted theorem digests & axiom dependencies, labels,
 * and sampled surviving/dropped theorem ids. */
static void compare_fast_vs_slow(const uint8_t *bytes, size_t len, const HolConfig *cfg,
                                 HolAxiomPolicy pol, const HolReplayLimits *lim,
                                 size_t chunk, uint64_t budget, bool gc_mid,
                                 const uint64_t *probe_thms, size_t nprobe_thms,
                                 HolReplayState expect_state, HolReason expect_reason) {
    HolKernel *kf = hol_kernel_new(cfg);
    HolKernel *ks = hol_kernel_new(cfg);
    CHECK(kf && ks);
    HolReplay *rf = hol_replay_new(kf, lim, pol);
    HolReplay *rs = hol_replay_new(ks, lim, pol);
    CHECK(rf && rs);
    Log slow_log = {0};
    hol_replay_set_observer(rs, log_obs, &slow_log);

    HolReplayState stf = HOL_REPLAY_NEED_INPUT, sts = HOL_REPLAY_NEED_INPUT;
    size_t step_chunk = chunk ? chunk : len;
    if (!step_chunk) step_chunk = 1;
    size_t fed = 0;
    uint64_t rounds = 0;
    while (stf == HOL_REPLAY_NEED_INPUT || stf == HOL_REPLAY_RUNNING ||
           sts == HOL_REPLAY_NEED_INPUT || sts == HOL_REPLAY_RUNNING) {
        if (fed < len && (stf == HOL_REPLAY_NEED_INPUT || sts == HOL_REPLAY_NEED_INPUT)) {
            size_t n = len - fed < step_chunk ? len - fed : step_chunk;
            bool fin = fed + n == len;
            if (stf == HOL_REPLAY_NEED_INPUT) stf = hol_replay_feed(rf, bytes + fed, n, fin);
            if (sts == HOL_REPLAY_NEED_INPUT) sts = hol_replay_feed(rs, bytes + fed, n, fin);
            fed += n;
        } else if (fed == len && (stf == HOL_REPLAY_NEED_INPUT || sts == HOL_REPLAY_NEED_INPUT)) {
            if (stf == HOL_REPLAY_NEED_INPUT) stf = hol_replay_feed(rf, bytes, 0, true);
            if (sts == HOL_REPLAY_NEED_INPUT) sts = hol_replay_feed(rs, bytes, 0, true);
        }
        if (stf == HOL_REPLAY_RUNNING || stf == HOL_REPLAY_NEED_INPUT)
            stf = hol_replay_resume(rf, budget);
        if (sts == HOL_REPLAY_RUNNING || sts == HOL_REPLAY_NEED_INPUT)
            sts = hol_replay_resume(rs, budget);
        if (gc_mid && (++rounds % 7u == 0)) {
            hol_gc(kf);
            hol_gc(ks);
        }
        if (stf != HOL_REPLAY_NEED_INPUT && stf != HOL_REPLAY_RUNNING &&
            sts != HOL_REPLAY_NEED_INPUT && sts != HOL_REPLAY_RUNNING)
            break;
    }

    CHECK(stf == sts && stf == expect_state);
    CHECK(hol_replay_status(rf) == hol_replay_status(rs));
    CHECK(hol_replay_reason(rf) == hol_replay_reason(rs));
    if (expect_reason != HOL_R_NONE) CHECK(hol_replay_reason(rf) == expect_reason);

    HolReplayInfo inf_f, inf_s;
    hol_replay_info(rf, &inf_f);
    hol_replay_info(rs, &inf_s);
    CHECK(inf_f.records == inf_s.records);
    CHECK(inf_f.offset == inf_s.offset);
    CHECK(inf_f.names == inf_s.names && inf_f.types == inf_s.types &&
          inf_f.terms == inf_s.terms && inf_f.thms == inf_s.thms);
    CHECK(inf_f.emitted == inf_s.emitted && inf_f.failed == inf_s.failed &&
          inf_f.expectations_checked == inf_s.expectations_checked);

    HolRef ef = 0, es = 0;
    uint64_t df = 0, ds = 0;
    CHECK(hol_replay_env(rf, &ef) == HOL_OK && hol_replay_env(rs, &es) == HOL_OK);
    CHECK(hol_env_digest(kf, ef, &df) == HOL_OK && hol_env_digest(ks, es, &ds) == HOL_OK &&
          df == ds);

    for (uint64_t i = 0; i < inf_f.emitted; i++) {
        HolRef tf = 0, ts = 0;
        uint64_t of = 0, os = 0, hdgf = 0, hdgs = 0;
        CHECK(hol_replay_next(rf, &tf, &of) == HOL_OK &&
              hol_replay_next(rs, &ts, &os) == HOL_OK && of == os);
        CHECK(hol_digest(kf, tf, &hdgf) == HOL_OK &&
              hol_digest(ks, ts, &hdgs) == HOL_OK && hdgf == hdgs);
        size_t nhf = 0, nhs = 0, naf = 0, nas = 0;
        bool stdf = false, stds = false;
        CHECK(hol_thm_nhyps(kf, tf, &nhf) == HOL_OK &&
              hol_thm_nhyps(ks, ts, &nhs) == HOL_OK && nhf == nhs);
        CHECK(hol_thm_standard(kf, tf, &stdf) == HOL_OK &&
              hol_thm_standard(ks, ts, &stds) == HOL_OK && stdf == stds);
        HolRef axf[16], axs[16];
        CHECK(hol_thm_axioms(kf, tf, axf, 16, &naf) == HOL_OK &&
              hol_thm_axioms(ks, ts, axs, 16, &nas) == HOL_OK && naf == nas && naf <= 16);
        for (size_t j = 0; j < naf; j++) {
            uint64_t adf = 0, ads = 0;
            CHECK(hol_digest(kf, axf[j], &adf) == HOL_OK &&
                  hol_digest(ks, axs[j], &ads) == HOL_OK && adf == ads);
        }
    }

    CHECK(hol_replay_nlabels(rf) == hol_replay_nlabels(rs));
    for (size_t i = 0; i < hol_replay_nlabels(rf); i++) {
        uint64_t thf = 0, ths = 0, ldf = 0, lds = 0;
        const char *nf = NULL, *ns = NULL;
        size_t lf = 0, ls = 0;
        HolRef ltf = 0, lts = 0;
        CHECK(hol_replay_label(rf, i, &thf, &nf, &lf) &&
              hol_replay_label(rs, i, &ths, &ns, &ls) &&
              thf == ths && lf == ls && memcmp(nf, ns, lf) == 0);
        CHECK(hol_replay_label_thm(rf, i, &ltf) == HOL_OK &&
              hol_replay_label_thm(rs, i, &lts) == HOL_OK);
        CHECK(hol_digest(kf, ltf, &ldf) == HOL_OK &&
              hol_digest(ks, lts, &lds) == HOL_OK && ldf == lds);
    }

    for (size_t i = 0; i < nprobe_thms; i++) {
        HolRef tf = 0, ts = 0;
        HolStatus sf = hol_replay_thm(rf, probe_thms[i], &tf);
        HolStatus ss = hol_replay_thm(rs, probe_thms[i], &ts);
        CHECK(sf == ss);
        if (sf == HOL_OK) {
            uint64_t tdf = 0, tds = 0;
            CHECK(hol_digest(kf, tf, &tdf) == HOL_OK &&
                  hol_digest(ks, ts, &tds) == HOL_OK && tdf == tds);
        }
    }

    hol_replay_free(rf);
    hol_replay_free(rs);
    hol_kernel_free(kf);
    hol_kernel_free(ks);
    free(slow_log.v);
}

/* Builds a stream crossing page boundaries 1023/1024/1025 in types, terms and
 * theorems, dropping 0..1022 while page 0 is still partial, creating 1023..1025,
 * dropping 1023 to trigger full-page reclamation (HOL_PAGE_ALL_DROPPED), then
 * advancing into page 2 (>= 2048) to reuse the recycled page.
 * bad_mode: 0 valid, 1 ref dropped id 0, 2 ref dropped id 1023, 3 ref future id 2100. */
static uint8_t *build_paged_boundary_stream(size_t *out_len, int bad_mode,
                                            uint64_t *id_1023_out, uint64_t *id_1024_out,
                                            uint64_t *id_1025_out, uint64_t *id_last_out) {
    Asm a;
    asm_init(&a, 0, HOL_AXIOMS_OPEN);
    uint64_t nbool = NAME(&a, "bool");
    uint64_t nfun = NAME(&a, "fun");
    uint64_t nlab = NAME(&a, "PAGED_AX");
    uint64_t nvars[2100];
    char nm[32];
    for (unsigned i = 0; i < 2100; i++) {
        snprintf(nm, sizeof nm, "v%u", i);
        nvars[i] = NAME(&a, nm);
    }
    uint64_t yb = TYAPP(&a, nbool, 0, NULL); /* ty id 0 */
    /* Fill page 0 of ty/tm/th up to id 1022 (ids 0..1022). */
    uint64_t t0 = T2(&a, HOLR_VAR, nvars[0], yb); /* tm id 0 */
    uint64_t h0 = H1(&a, HOLR_REFL, t0);          /* th id 0 */
    for (unsigned i = 1; i <= 1022; i++) {
        uint64_t y = TYVAR(&a, nvars[i]);
        uint64_t t = T2(&a, HOLR_VAR, nvars[i], y);
        uint64_t h = H1(&a, HOLR_REFL, t);
        (void)y; (void)t; (void)h;
    }
    /* Drop 0..1022 BEFORE 1023 exists: page 0 is partial and must NOT reclaim yet. */
    for (unsigned i = 1; i <= 1022; i++) {
        REC1(&a, HOLR_DROP_THM, i);
        REC1(&a, HOLR_DROP_TERM, i);
        REC1(&a, HOLR_DROP_TYPE, i);
    }
    /* Create exact boundary ids 1023, 1024, 1025. */
    uint64_t y1023 = FUN(&a, nfun, yb, yb);              /* ty 1023 */
    uint64_t t1023 = T2(&a, HOLR_VAR, nvars[1023], y1023); /* tm 1023 */
    uint64_t h1023 = H1(&a, HOLR_REFL, t1023);           /* th 1023 */

    uint64_t y1024 = TYVAR(&a, nvars[1024]);             /* ty 1024 (first of page 1) */
    uint64_t t1024 = T2(&a, HOLR_VAR, nvars[1024], yb);  /* tm 1024 (bool var) */
    uint64_t h1024 = H1(&a, HOLR_NEW_AXIOM, t1024);      /* th 1024 (axiom |- v1024) */

    uint64_t y1025 = TYVAR(&a, nvars[1025]);             /* ty 1025 */
    uint64_t t1025 = T2(&a, HOLR_VAR, nvars[1025], yb);  /* tm 1025 (bool var) */
    uint64_t h1025 = H2(&a, HOLR_DEDUCT, h1024, H1(&a, HOLR_REFL, t1025)); /* th 1026 uses ax */
    (void)y1024; (void)y1025;

    /* Drop remaining page-0 ids (0 and 1023) AFTER page 1 started -> reclaims page 0! */
    REC1(&a, HOLR_DROP_THM, h0);
    REC1(&a, HOLR_DROP_THM, h1023);
    REC1(&a, HOLR_DROP_TERM, t0);
    REC1(&a, HOLR_DROP_TERM, t1023);
    REC1(&a, HOLR_DROP_TYPE, yb);
    REC1(&a, HOLR_DROP_TYPE, y1023);

    /* Advance past 2048 so page 2 pops and reuses the recycled page-0 memory. */
    uint64_t last_h = h1025;
    for (unsigned i = 1026; i < 2080; i++) {
        uint64_t y = TYVAR(&a, nvars[i]);
        uint64_t t = T2(&a, HOLR_VAR, nvars[i], y);
        uint64_t r = H1(&a, HOLR_REFL, t);
        if (i < 2070) {
            REC1(&a, HOLR_DROP_THM, r);
            REC1(&a, HOLR_DROP_TERM, t);
            REC1(&a, HOLR_DROP_TYPE, y);
        } else {
            last_h = r;
        }
    }
    if (bad_mode == 1) {
        H1(&a, HOLR_REFL, t0); /* dropped id 0 on reclaimed page */
    } else if (bad_mode == 2) {
        H2(&a, HOLR_TRANS, h1023, last_h); /* dropped id 1023 on reclaimed page */
    } else if (bad_mode == 3) {
        H1(&a, HOLR_REFL, 9999); /* future id */
    } else {
        op(&a, HOLR_LABEL);
        uv(&a, h1025);
        uv(&a, nlab);
        REC1(&a, HOLR_EMIT, h1025);
        REC1(&a, HOLR_EMIT, last_h);
    }
    if (id_1023_out) *id_1023_out = h1023;
    if (id_1024_out) *id_1024_out = h1024;
    if (id_1025_out) *id_1025_out = h1025;
    if (id_last_out) *id_last_out = last_h;
    return asm_finish(&a, out_len);
}

static void test_fast_slow_differential(void) {
    SECTION("fast-vs-slow differential (pages 1023/1024/1025, clone, retry, expect, fuel/interrupt)");
    /* 1. Sample stream under normal & hash_mask=0 collision mode, full & chunked */
    compare_fast_vs_slow(SAMPLE, SAMPLE_LEN, NULL, HOL_AXIOMS_OPEN, NULL, 0, 0, false,
                         NULL, 0, HOL_REPLAY_ACCEPTED, HOL_R_NONE);
    {
        HolConfig col = {0};
        col.use_hash_mask = true;
        col.hash_mask = 0;
        compare_fast_vs_slow(SAMPLE, SAMPLE_LEN, &col, HOL_AXIOMS_OPEN, NULL, 17, 3, true,
                             NULL, 0, HOL_REPLAY_ACCEPTED, HOL_R_NONE);
    }

    /* 2. Page 1023/1024/1025 boundary + full page recycle + page reuse + negative controls */
    uint64_t h1023 = 0, h1024 = 0, h1025 = 0, hlast = 0;
    size_t plen = 0;
    uint8_t *pbytes = build_paged_boundary_stream(&plen, 0, &h1023, &h1024, &h1025, &hlast);
    uint64_t probes[4] = {0, h1023, h1024, hlast};
    compare_fast_vs_slow(pbytes, plen, NULL, HOL_AXIOMS_OPEN, NULL, 0, 0, false,
                         probes, 4, HOL_REPLAY_ACCEPTED, HOL_R_NONE);
    compare_fast_vs_slow(pbytes, plen, NULL, HOL_AXIOMS_OPEN, NULL, 257, 113, true,
                         probes, 4, HOL_REPLAY_ACCEPTED, HOL_R_NONE);

    /* Negative controls on reclaimed HOL_PAGE_ALL_DROPPED page 0 and future id */
    for (int mode = 1; mode <= 3; mode++) {
        size_t blen = 0;
        uint8_t *bb = build_paged_boundary_stream(&blen, mode, NULL, NULL, NULL, NULL);
        HolReason want = mode == 3 ? HOL_R_STREAM_FUTURE_REF : HOL_R_STREAM_DROPPED_REF;
        compare_fast_vs_slow(bb, blen, NULL, HOL_AXIOMS_OPEN, NULL, 0, 0, false,
                             NULL, 0, HOL_REPLAY_MALFORMED, want);
        free(bb);
    }

    /* 3. Checkpoint GC + hol_replay_clone after page-0 reclamation (fast vs slow) */
    {
        HolKernel *kf = hol_kernel_new(NULL), *ks = hol_kernel_new(NULL);
        HolReplay *rf = hol_replay_new(kf, NULL, HOL_AXIOMS_OPEN);
        HolReplay *rs = hol_replay_new(ks, NULL, HOL_AXIOMS_OPEN);
        Log slog = {0};
        hol_replay_set_observer(rs, log_obs, &slog);
        hol_replay_feed(rf, pbytes, plen, true);
        hol_replay_feed(rs, pbytes, plen, true);
        /* Stop after page 0 is reclaimed and page 1/2 are in progress (~9000 records). */
        CHECK(hol_replay_resume(rf, 9000) == HOL_REPLAY_RUNNING);
        CHECK(hol_replay_resume(rs, 9000) == HOL_REPLAY_RUNNING);
        hol_gc(kf);
        hol_gc(ks);
        HolReplay *cf = hol_replay_clone(rf);
        HolReplay *cs = hol_replay_clone(rs);
        CHECK(cf && cs);
        hol_replay_set_observer(cs, NULL, NULL); /* clone runs independently */
        hol_gc(kf);
        hol_gc(ks);
        CHECK(hol_replay_resume(cf, 0) == HOL_REPLAY_ACCEPTED);
        CHECK(hol_replay_resume(cs, 0) == HOL_REPLAY_ACCEPTED);
        CHECK(hol_replay_resume(rf, 0) == HOL_REPLAY_ACCEPTED);
        CHECK(hol_replay_resume(rs, 0) == HOL_REPLAY_ACCEPTED);
        HolReplayInfo icf, ics, irf;
        hol_replay_info(cf, &icf);
        hol_replay_info(cs, &ics);
        hol_replay_info(rf, &irf);
        CHECK(icf.records == ics.records && icf.offset == ics.offset &&
              icf.records == irf.records && icf.emitted == 2 && ics.emitted == 2);
        HolRef gone = 0, alive_f = 0, alive_s = 0;
        CHECK(hol_replay_thm(cf, h1023, &gone) == HOL_STALE);
        CHECK(hol_replay_thm(cf, h1025, &alive_f) == HOL_OK &&
              hol_replay_thm(cs, h1025, &alive_s) == HOL_OK);
        uint64_t df = 0, ds = 0;
        CHECK(hol_digest(kf, alive_f, &df) == HOL_OK &&
              hol_digest(ks, alive_s, &ds) == HOL_OK && df == ds);
        hol_replay_free(cf);
        hol_replay_free(cs);
        hol_replay_free(rf);
        hol_replay_free(rs);
        hol_kernel_free(kf);
        hol_kernel_free(ks);
        free(slog.v);
    }

    /* 4. Replay resource retry across page boundary 1023/1024/1025 (fast vs slow) */
    {
        HolKernel *kf = hol_kernel_new(NULL), *ks = hol_kernel_new(NULL);
        HolReplay *rf = hol_replay_new(kf, NULL, HOL_AXIOMS_OPEN);
        HolReplay *rs = hol_replay_new(ks, NULL, HOL_AXIOMS_OPEN);
        Log slog = {0};
        hol_replay_set_observer(rs, log_obs, &slog);
        hol_replay_feed(rf, pbytes, plen, true);
        hol_replay_feed(rs, pbytes, plen, true);
        /* Trigger faults right around the page 0 -> page 1 boundary (~3070 allocs). */
        uint64_t fault_sites[4] = {1020, 3070, 3075, 4500};
        for (size_t fi = 0; fi < 4; fi++) {
            hol_test_fail_allocation(kf, fault_sites[fi], false);
            hol_test_fail_allocation(ks, fault_sites[fi], false);
            HolReplayState sf = hol_replay_resume(rf, 0);
            HolReplayState ss = hol_replay_resume(rs, 0);
            CHECK(sf == HOL_REPLAY_RESOURCE && ss == HOL_REPLAY_RESOURCE);
            hol_test_fail_allocation(kf, 0, false);
            hol_test_fail_allocation(ks, 0, false);
        }
        CHECK(hol_replay_resume(rf, 0) == HOL_REPLAY_ACCEPTED);
        CHECK(hol_replay_resume(rs, 0) == HOL_REPLAY_ACCEPTED);
        HolReplayInfo ifa, isa;
        hol_replay_info(rf, &ifa);
        hol_replay_info(rs, &isa);
        CHECK(ifa.records == isa.records && ifa.offset == isa.offset && ifa.emitted == 2);
        for (int i = 0; i < 2; i++) {
            HolRef tf = 0, ts = 0;
            uint64_t of = 0, os = 0, df = 0, ds = 0;
            CHECK(hol_replay_next(rf, &tf, &of) == HOL_OK &&
                  hol_replay_next(rs, &ts, &os) == HOL_OK && of == os);
            CHECK(hol_digest(kf, tf, &df) == HOL_OK &&
                  hol_digest(ks, ts, &ds) == HOL_OK && df == ds);
        }
        hol_replay_free(rf);
        hol_replay_free(rs);
        hol_kernel_free(kf);
        hol_kernel_free(ks);
        free(slog.v);
    }
    free(pbytes);

    /* 5. Probe mode ST_FAILED ids at 1022/1023/1024 + drop ST_FAILED to recycle page 0 */
    for (int bad_after_drop = 0; bad_after_drop < 2; bad_after_drop++) {
        Asm a;
        asm_init(&a, HOLR_FLAG_PROBE, HOL_AXIOMS_OPEN);
        uint64_t nA = NAME(&a, "A"), nb = NAME(&a, "bool");
        uint64_t yA = TYVAR(&a, nA), yb = TYAPP(&a, nb, 0, NULL);
        uint64_t xA = T2(&a, HOLR_VAR, NAME(&a, "xA"), yA); /* non-bool */
        uint64_t pb = T2(&a, HOLR_VAR, NAME(&a, "pb"), yb); /* bool */
        for (unsigned i = 0; i < 1022; i++) {
            uint64_t h = H1(&a, HOLR_REFL, pb); /* th 0..1021 */
            (void)h;
        }
        uint64_t f1022 = H1(&a, HOLR_ASSUME, xA);   /* th 1022: ST_FAILED */
        uint64_t f1023 = H1(&a, HOLR_BETA, pb);     /* th 1023: ST_FAILED */
        uint64_t f1024 = H2(&a, HOLR_TRANS, f1022, f1023); /* th 1024: DEPFAIL (page 1) */
        uint64_t ok1025 = H1(&a, HOLR_REFL, xA);    /* th 1025: ST_OK */
        /* Drop 0..1022; 1023 is still ST_FAILED so page 0 must remain live. */
        for (unsigned i = 0; i <= 1022; i++) REC1(&a, HOLR_DROP_THM, i);
        uint64_t dep_still = H2(&a, HOLR_TRANS, f1023, ok1025); /* DEPFAIL, not DROPPED_REF */
        (void)f1024; (void)dep_still;
        /* Now drop ST_FAILED id 1023 -> non_dropped hits 0 -> page 0 reclaims! */
        REC1(&a, HOLR_DROP_THM, f1023);
        for (unsigned i = 0; i < 1060; i++) {
            uint64_t r = H1(&a, HOLR_REFL, pb); /* advances past 2048 -> reuses page 0 */
            REC1(&a, HOLR_DROP_THM, r);
        }
        if (bad_after_drop) {
            REC1(&a, HOLR_DROP_THM, f1023); /* double-drop on reclaimed page -> DROPPED_REF */
        } else {
            REC1(&a, HOLR_EMIT, ok1025);
        }
        size_t blen = 0;
        uint8_t *bb = asm_finish(&a, &blen);
        uint64_t pr[2] = {f1023, ok1025};
        compare_fast_vs_slow(bb, blen, NULL, HOL_AXIOMS_OPEN, NULL, 64, 37, true, pr, 2,
                             bad_after_drop ? HOL_REPLAY_MALFORMED : HOL_REPLAY_ACCEPTED,
                             bad_after_drop ? HOL_R_STREAM_DROPPED_REF : HOL_R_NONE);
        free(bb);
    }

    /* 6. Exact HOLR_EXPECT vs HOLR_EXPECT_ALPHA: exact, alpha-renamed, reordered,
     * duplicate hypotheses, nh > 8 fallback, and negative mismatches. */
    for (int v = 0; v < 9; v++) {
        Asm a;
        asm_init(&a, 0, HOL_AXIOMS_OPEN);
        uint64_t nb = NAME(&a, "bool"), nf = NAME(&a, "fun"), neq = NAME(&a, "=");
        uint64_t yb = TYAPP(&a, nb, 0, NULL);
        uint64_t ybb = FUN(&a, nf, yb, yb);
        uint64_t yeq = FUN(&a, nf, ybb, FUN(&a, nf, ybb, yb));
        uint64_t yeqb = FUN(&a, nf, yb, FUN(&a, nf, yb, yb));
        uint64_t eqfn = T2(&a, HOLR_CONST, neq, yeq);
        uint64_t eqb = T2(&a, HOLR_CONST, neq, yeqb);
        uint64_t x = T2(&a, HOLR_VAR, NAME(&a, "x"), yb);
        uint64_t y = T2(&a, HOLR_VAR, NAME(&a, "y"), yb);
        uint64_t f = T2(&a, HOLR_VAR, NAME(&a, "f"), ybb);
        uint64_t lam_x = T2(&a, HOLR_ABS, x, T2(&a, HOLR_COMB, f, x));
        uint64_t lam_y = T2(&a, HOLR_ABS, y, T2(&a, HOLR_COMB, f, y));
        uint64_t p_x = T2(&a, HOLR_COMB, T2(&a, HOLR_COMB, eqfn, lam_x), lam_x);
        uint64_t p_y = T2(&a, HOLR_COMB, T2(&a, HOLR_COMB, eqfn, lam_y), lam_y);
        uint64_t q = T2(&a, HOLR_VAR, NAME(&a, "q"), yb);
        uint64_t z = T2(&a, HOLR_VAR, NAME(&a, "z"), yb);
        uint64_t hp = H1(&a, HOLR_ASSUME, p_x);
        uint64_t hq = H1(&a, HOLR_ASSUME, q);
        uint64_t hax = H1(&a, HOLR_NEW_AXIOM, z);
        /* {q, p_x} |- p_x with hyps in alphaorder: q (Var) < p_x (Comb)! */
        uint64_t h_pq = H2(&a, HOLR_EQ_MP, H2(&a, HOLR_DEDUCT, hq, hp), hq);
        /* Build {q} |- p_x = p_x via TRANS(REFL p_x, DEDUCT(h_pq, h_pq)). */
        uint64_t h_both = H2(&a, HOLR_TRANS, H1(&a, HOLR_REFL, p_x),
                             H2(&a, HOLR_DEDUCT, h_pq, h_pq));
        /* Combine with hax so emissions also verify axiom dependency preservation. */
        uint64_t h_with_ax = H2(&a, HOLR_EQ_MP,
                                H2(&a, HOLR_DEDUCT, H1(&a, HOLR_ASSUME, z), h_pq), hax);
        /* Build a 10-hypothesis theorem to exercise nh > 8 fallback. */
        uint64_t h10_terms[10];
        uint64_t h10 = H1(&a, HOLR_REFL, q);
        for (unsigned i = 0; i < 10; i++) {
            char vn[16];
            snprintf(vn, sizeof vn, "h%u", i);
            h10_terms[i] = T2(&a, HOLR_VAR, NAME(&a, vn), yb);
            uint64_t ha = H1(&a, HOLR_ASSUME, h10_terms[i]);
            h10 = H2(&a, HOLR_EQ_MP, H2(&a, HOLR_DEDUCT, ha, h10), ha);
        }
        uint64_t ord_hyps[2] = {q, p_x};     /* exact kernel order: Var q < Comb p_x */
        uint64_t rev_hyps[2] = {p_x, q};     /* reversed order */
        uint64_t dup_hyps[3] = {p_x, q, p_y}; /* duplicate + alpha-renamed hyp */
        uint64_t alpha_hyps[2] = {q, p_y};
        bool expect_ok = true;
        switch (v) {
        case 0: EXPECT(&a, HOLR_EXPECT, h_pq, 2, ord_hyps, p_x); break;
        case 1: EXPECT(&a, HOLR_EXPECT, h_pq, 2, rev_hyps, p_x); expect_ok = false; break;
        case 2: EXPECT(&a, HOLR_EXPECT, h_pq, 2, ord_hyps, p_y); expect_ok = false; break;
        case 3: EXPECT(&a, HOLR_EXPECT_ALPHA, h_pq, 2, ord_hyps, p_x); break;
        case 4: EXPECT(&a, HOLR_EXPECT_ALPHA, h_pq, 2, rev_hyps, p_x); break;
        case 5: EXPECT(&a, HOLR_EXPECT_ALPHA, h_pq, 3, dup_hyps, p_y); break;
        case 6: EXPECT(&a, HOLR_EXPECT_ALPHA, h_pq, 2, alpha_hyps, p_y); break;
        case 7: EXPECT(&a, HOLR_EXPECT_ALPHA, h10, 10, h10_terms, T2(&a, HOLR_COMB, T2(&a, HOLR_COMB, eqb, q), q)); break;
        case 8: EXPECT(&a, HOLR_EXPECT_ALPHA, h_pq, 2, ord_hyps, q); expect_ok = false; break;
        }
        REC1(&a, HOLR_EMIT, h_with_ax);
        REC1(&a, HOLR_EMIT, h_both);
        size_t elen = 0;
        uint8_t *eb = asm_finish(&a, &elen);
        compare_fast_vs_slow(eb, elen, NULL, HOL_AXIOMS_OPEN, NULL, 0, 0, false, NULL, 0,
                             expect_ok ? HOL_REPLAY_ACCEPTED : HOL_REPLAY_REFUSED,
                             expect_ok ? HOL_R_NONE : HOL_R_STREAM_EXPECT);
        free(eb);
    }

    /* 7. Bounded fuel_per_call and interrupt flag equivalence (fast vs slow) */
    {
        Asm a;
        asm_init(&a, 0, HOL_AXIOMS_OPEN);
        uint64_t nA = NAME(&a, "A"), nf = NAME(&a, "fun");
        uint64_t yA = TYVAR(&a, nA), yAA = FUN(&a, nf, yA, yA);
        uint64_t x = T2(&a, HOLR_VAR, NAME(&a, "x"), yA);
        uint64_t y = T2(&a, HOLR_VAR, NAME(&a, "y"), yA);
        uint64_t f = T2(&a, HOLR_VAR, NAME(&a, "f"), yAA);
        uint64_t chain = x;
        for (int i = 0; i < 1200; i++) chain = T2(&a, HOLR_COMB, f, chain);
        uint64_t r = H1(&a, HOLR_REFL, chain);
        uint64_t pr[2] = {y, x};
        uint64_t inst = INSTR(&a, HOLR_INST, 1, pr, r);
        REC1(&a, HOLR_EMIT, inst);
        size_t flen = 0;
        uint8_t *fb = asm_finish(&a, &flen);

        /* (a) Fuel exhaustion mid-stream, then resume to acceptance */
        HolKernel *kf = hol_kernel_new(NULL), *ks = hol_kernel_new(NULL);
        hol_set_fuel(kf, 512);
        hol_set_fuel(ks, 512);
        HolReplay *rf = hol_replay_new(kf, NULL, HOL_AXIOMS_OPEN);
        HolReplay *rs = hol_replay_new(ks, NULL, HOL_AXIOMS_OPEN);
        Log slog = {0};
        hol_replay_set_observer(rs, log_obs, &slog);
        hol_replay_feed(rf, fb, flen, true);
        hol_replay_feed(rs, fb, flen, true);
        CHECK(hol_replay_resume(rf, 0) == HOL_REPLAY_RESOURCE &&
              hol_replay_resume(rs, 0) == HOL_REPLAY_RESOURCE);
        CHECK(hol_replay_status(rf) == HOL_INTERRUPTED &&
              hol_replay_status(rs) == HOL_INTERRUPTED);
        CHECK(hol_replay_reason(rf) == HOL_R_FUEL &&
              hol_replay_reason(rs) == HOL_R_FUEL);
        HolReplayInfo if1, is1;
        hol_replay_info(rf, &if1);
        hol_replay_info(rs, &is1);
        CHECK(if1.records == is1.records && if1.offset == is1.offset);
        hol_set_fuel(kf, 0);
        hol_set_fuel(ks, 0);
        CHECK(hol_replay_resume(rf, 0) == HOL_REPLAY_ACCEPTED &&
              hol_replay_resume(rs, 0) == HOL_REPLAY_ACCEPTED);
        HolRef tf = 0, ts = 0;
        uint64_t of = 0, os = 0, df = 0, ds = 0;
        CHECK(hol_replay_next(rf, &tf, &of) == HOL_OK &&
              hol_replay_next(rs, &ts, &os) == HOL_OK);
        CHECK(hol_digest(kf, tf, &df) == HOL_OK &&
              hol_digest(ks, ts, &ds) == HOL_OK && df == ds);
        hol_replay_free(rf); hol_replay_free(rs);
        hol_kernel_free(kf); hol_kernel_free(ks);
        free(slog.v);

        /* (b) Armed interrupt flag stops both at exact same record/offset, then resumes */
        volatile int stop_flag = 1;
        kf = hol_kernel_new(NULL); ks = hol_kernel_new(NULL);
        hol_set_interrupt(kf, &stop_flag);
        hol_set_interrupt(ks, &stop_flag);
        rf = hol_replay_new(kf, NULL, HOL_AXIOMS_OPEN);
        rs = hol_replay_new(ks, NULL, HOL_AXIOMS_OPEN);
        memset(&slog, 0, sizeof slog);
        hol_replay_set_observer(rs, log_obs, &slog);
        hol_replay_feed(rf, fb, flen, true);
        hol_replay_feed(rs, fb, flen, true);
        CHECK(hol_replay_resume(rf, 0) == HOL_REPLAY_RESOURCE &&
              hol_replay_resume(rs, 0) == HOL_REPLAY_RESOURCE);
        CHECK(hol_replay_status(rf) == HOL_INTERRUPTED &&
              hol_replay_status(rs) == HOL_INTERRUPTED);
        CHECK(hol_replay_reason(rf) == HOL_R_INTERRUPT &&
              hol_replay_reason(rs) == HOL_R_INTERRUPT);
        hol_replay_info(rf, &if1);
        hol_replay_info(rs, &is1);
        CHECK(if1.records == is1.records && if1.offset == is1.offset);
        stop_flag = 0;
        CHECK(hol_replay_resume(rf, 0) == HOL_REPLAY_ACCEPTED &&
              hol_replay_resume(rs, 0) == HOL_REPLAY_ACCEPTED);
        CHECK(hol_replay_next(rf, &tf, &of) == HOL_OK &&
              hol_replay_next(rs, &ts, &os) == HOL_OK);
        CHECK(hol_digest(kf, tf, &df) == HOL_OK &&
              hol_digest(ks, ts, &ds) == HOL_OK && df == ds);
        hol_replay_free(rf); hol_replay_free(rs);
        hol_kernel_free(kf); hol_kernel_free(ks);
        free(slog.v);
        free(fb);
    }
}

int main(void) {
    SAMPLE = sample_stream(&SAMPLE_LEN);
    printf("  sample stream: %zu bytes, %llu records\n", SAMPLE_LEN, (unsigned long long)S_RECORDS);
    save_fixture("sample", 0, 0, SAMPLE, SAMPLE_LEN);
    test_reference();
    test_requested_theorem();
    test_outputs_survive_drop();
    test_outputs_stay_what_they_were();
    test_truncation_and_prefixes();
    test_bit_flips();
    test_garbage();
    test_splits();
    test_resource_retry();
    test_gc_and_collisions();
    test_clones();
    test_probe();
    test_validation_order();
    test_end_and_header();
    test_limits();
    test_policy();
    test_expect_axioms_exactness();
    test_streaming_memory();
    test_fast_slow_differential();
    free(SAMPLE);
    free(REF.v);
    return test_summary("test-stream");
}
