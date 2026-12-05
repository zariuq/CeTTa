/* test_mm0_holes.c - Phase A hole-ledger, planted-fault, and kernel-mode controls
 * for the rulec-compiled MM0 kernel (MM0Kernel.module + MMBStream.module).
 *
 * Exercises:
 *   1. Strict default refusal of MMB_PROOF_SORRY (0x20)
 *   2. Unconditional refusal of MMB_PROOF_SORRY in MODE_DEF (even with allow_holes)
 *   3. Unconditional refusal of MMB_PROOF_SORRY on a non-provable sort
 *   4. Hole admission via MMB_PROOF_SORRY in allow_holes mode: ADMITTED vs DEPENDENT vs VERIFIED
 *   5. Planted-fault control: a proof with valid MMB_PROOF_SORRY AND a kernel fault
 *      (Refl mismatch or DV violation) is still REFUSED (no error masking)
 *   6. Anti-circular hole fills (self-loop and 2-cycle) refused by BOTH MM0Kernel and RcHoleLedger
 *   7. Valid fill upgrades ADMITTED and DEPENDENT theorems to VERIFIED without rechecking,
 *      with identical transitive (axioms, open_holes) from MM0Kernel.module and RcHoleLedger
 *   8. Kernel mode controls through the entry kernel.mm0 of checked execution (checked, fast and
 *      reference map to the kernel modes; native, compiled, diff and native-oracle refused)
 */
#include "mm0.h"
#include "mm0_kernel.h"
#include "native/rule_module/rc_hole_ledger.h"
#include "native/rule_module/rc_kernel_mode.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int g_pass = 0;
static int g_fail = 0;

#define MMB_MOD_PROVABLE 4u

#define CHECK(cond, ...)                                                           \
    do {                                                                           \
        if (cond) {                                                                \
            ++g_pass;                                                              \
        } else {                                                                   \
            ++g_fail;                                                              \
            fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__);                   \
            fprintf(stderr, __VA_ARGS__);                                          \
            fputc('\n', stderr);                                                   \
        }                                                                          \
    } while (0)

/* ── Minimal in-memory MMB builder ─────────────────────────────────────── */

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} Buf;

static void buf_reserve(Buf *b, size_t need) {
    if (b->len + need <= b->cap) return;
    size_t ncap = b->cap ? b->cap * 2u : 256u;
    while (ncap < b->len + need) ncap *= 2u;
    uint8_t *nd = (uint8_t *)realloc(b->data, ncap);
    if (!nd) abort();
    b->data = nd;
    b->cap = ncap;
}

static void buf_u8(Buf *b, uint8_t v) {
    buf_reserve(b, 1);
    b->data[b->len++] = v;
}

static void buf_u16(Buf *b, uint16_t v) {
    buf_reserve(b, 2);
    b->data[b->len++] = (uint8_t)(v & 0xffu);
    b->data[b->len++] = (uint8_t)((v >> 8) & 0xffu);
}

static void buf_u32(Buf *b, uint32_t v) {
    buf_reserve(b, 4);
    b->data[b->len++] = (uint8_t)(v & 0xffu);
    b->data[b->len++] = (uint8_t)((v >> 8) & 0xffu);
    b->data[b->len++] = (uint8_t)((v >> 16) & 0xffu);
    b->data[b->len++] = (uint8_t)((v >> 24) & 0xffu);
}

static void buf_u64(Buf *b, uint64_t v) {
    buf_u32(b, (uint32_t)(v & 0xffffffffu));
    buf_u32(b, (uint32_t)(v >> 32));
}

static void buf_bytes(Buf *b, const uint8_t *src, size_t n) {
    buf_reserve(b, n);
    if (n) memcpy(b->data + b->len, src, n);
    b->len += n;
}

static void buf_align8(Buf *b) {
    while (b->len & 7u) buf_u8(b, 0);
}

static void buf_cmd(Buf *b, uint8_t op, uint32_t data) {
    if (data == 0) {
        buf_u8(b, op);
    } else if (data <= 0xffu) {
        buf_u8(b, (uint8_t)(op | 0x40u));
        buf_u8(b, (uint8_t)data);
    } else {
        buf_u8(b, (uint8_t)(op | 0xc0u));
        buf_u32(b, data);
    }
}

static void buf_stmt(Buf *b, uint8_t op, const uint8_t *body, size_t body_len) {
    if (op == 0x04u) {
        /* StmtSort: 2-byte command, data=2 */
        buf_u8(b, (uint8_t)(op | 0x40u));
        buf_u8(b, 2u);
        return;
    }
    uint32_t total = (uint32_t)(5u + body_len);
    buf_u8(b, (uint8_t)(op | 0xc0u));
    buf_u32(b, total);
    buf_bytes(b, body, body_len);
}

static uint64_t ty_word(bool bound, uint8_t sort, uint64_t deps) {
    return (bound ? (UINT64_C(1) << 63) : 0u) | ((uint64_t)sort << 56) | deps;
}

typedef struct {
    uint8_t sorts[8];
    uint32_t nsorts;
    struct {
        uint16_t nargs;
        uint8_t sort;
        bool is_def;
        uint64_t tys[8];   /* nargs + 1 */
        uint8_t ucmds[32];
        size_t ulen;
    } terms[8];
    uint32_t nterms;
    struct {
        uint16_t nargs;
        uint64_t tys[8];
        uint8_t ucmds[32];
        size_t ulen;
    } thms[8];
    uint32_t nthms;
    Buf proof;
} MmbMini;

static void mmb_mini_free(MmbMini *m) {
    free(m->proof.data);
    memset(m, 0, sizeof *m);
}

static uint8_t mmb_add_sort(MmbMini *m, uint8_t mods) {
    uint8_t id = (uint8_t)m->nsorts++;
    m->sorts[id] = mods;
    buf_stmt(&m->proof, 0x04u, NULL, 0);
    return id;
}

static uint32_t mmb_add_term(MmbMini *m, uint16_t nargs, const uint64_t *arg_tys, uint64_t ret_ty) {
    uint32_t id = m->nterms++;
    m->terms[id].nargs = nargs;
    m->terms[id].sort = (uint8_t)((ret_ty >> 56) & 0x7fu);
    m->terms[id].is_def = false;
    for (uint16_t i = 0; i < nargs; ++i) m->terms[id].tys[i] = arg_tys[i];
    m->terms[id].tys[nargs] = ret_ty;
    m->terms[id].ulen = 0;
    buf_stmt(&m->proof, 0x05u, NULL, 0);
    return id;
}

static uint32_t mmb_add_def(MmbMini *m, uint16_t nargs, const uint64_t *arg_tys, uint64_t ret_ty,
                            const uint8_t *ucmds, size_t ulen,
                            const uint8_t *pcmds, size_t plen) {
    uint32_t id = m->nterms++;
    m->terms[id].nargs = nargs;
    m->terms[id].sort = (uint8_t)((ret_ty >> 56) & 0x7fu);
    m->terms[id].is_def = true;
    for (uint16_t i = 0; i < nargs; ++i) m->terms[id].tys[i] = arg_tys[i];
    m->terms[id].tys[nargs] = ret_ty;
    memcpy(m->terms[id].ucmds, ucmds, ulen);
    m->terms[id].ulen = ulen;
    buf_stmt(&m->proof, 0x05u, pcmds, plen);
    return id;
}

static uint32_t mmb_add_thm_stmt(MmbMini *m, uint8_t stmt_op, uint16_t nargs,
                                 const uint64_t *arg_tys,
                                 const uint8_t *ucmds, size_t ulen,
                                 const uint8_t *pcmds, size_t plen) {
    uint32_t id = m->nthms++;
    m->thms[id].nargs = nargs;
    for (uint16_t i = 0; i < nargs; ++i) m->thms[id].tys[i] = arg_tys[i];
    memcpy(m->thms[id].ucmds, ucmds, ulen);
    m->thms[id].ulen = ulen;
    buf_stmt(&m->proof, stmt_op, pcmds, plen);
    return id;
}

static Buf mmb_build(const MmbMini *m) {
    Buf out = {0};
    /* Reserve 40-byte header */
    for (int i = 0; i < 40; ++i) buf_u8(&out, 0);
    for (uint32_t i = 0; i < m->nsorts; ++i) buf_u8(&out, m->sorts[i]);
    buf_align8(&out);

    uint32_t p_terms = (uint32_t)out.len;
    for (uint32_t i = 0; i < m->nterms * 8u; ++i) buf_u8(&out, 0);
    buf_align8(&out);

    uint32_t p_thms = (uint32_t)out.len;
    for (uint32_t i = 0; i < m->nthms * 8u; ++i) buf_u8(&out, 0);
    buf_align8(&out);

    /* Args + unify pool */
    uint32_t term_pargs[8] = {0};
    uint32_t thm_pargs[8] = {0};
    for (uint32_t i = 0; i < m->nterms; ++i) {
        buf_align8(&out);
        term_pargs[i] = (uint32_t)out.len;
        for (uint16_t j = 0; j <= m->terms[i].nargs; ++j)
            buf_u64(&out, m->terms[i].tys[j]);
        if (m->terms[i].is_def) {
            buf_bytes(&out, m->terms[i].ucmds, m->terms[i].ulen);
            buf_u8(&out, 0x00u);
        }
    }
    for (uint32_t i = 0; i < m->nthms; ++i) {
        buf_align8(&out);
        thm_pargs[i] = (uint32_t)out.len;
        for (uint16_t j = 0; j < m->thms[i].nargs; ++j)
            buf_u64(&out, m->thms[i].tys[j]);
        buf_bytes(&out, m->thms[i].ucmds, m->thms[i].ulen);
        buf_u8(&out, 0x00u);
    }

    uint32_t p_proof = (uint32_t)out.len;
    buf_bytes(&out, m->proof.data, m->proof.len);
    buf_u8(&out, 0x00u);
    /* MMB 5-byte command read-ahead trailer */
    for (int i = 0; i < 4; ++i) buf_u8(&out, 0x00u);

    /* Patch header */
    out.data[0] = 'M'; out.data[1] = 'M'; out.data[2] = '0'; out.data[3] = 'B';
    out.data[4] = 1u;
    out.data[5] = (uint8_t)m->nsorts;
    Buf hdr = {0};
    buf_u32(&hdr, m->nterms);
    buf_u32(&hdr, m->nthms);
    buf_u32(&hdr, p_terms);
    buf_u32(&hdr, p_thms);
    buf_u32(&hdr, p_proof);
    memcpy(out.data + 8, hdr.data, 20);
    free(hdr.data);

    /* Patch term & thm tables */
    for (uint32_t i = 0; i < m->nterms; ++i) {
        Buf ent = {0};
        buf_u16(&ent, m->terms[i].nargs);
        buf_u8(&ent, (uint8_t)(m->terms[i].sort | (m->terms[i].is_def ? 0x80u : 0u)));
        buf_u8(&ent, 0u);
        buf_u32(&ent, term_pargs[i]);
        memcpy(out.data + p_terms + i * 8u, ent.data, 8);
        free(ent.data);
    }
    for (uint32_t i = 0; i < m->nthms; ++i) {
        Buf ent = {0};
        buf_u16(&ent, m->thms[i].nargs);
        buf_u16(&ent, 0u);
        buf_u32(&ent, thm_pargs[i]);
        memcpy(out.data + p_thms + i * 8u, ent.data, 8);
        free(ent.data);
    }
    return out;
}

/* ── Test 1 & 4 & 6 & 7: Strict refusal, hole lifecycle, cycles, upgrade ─ */

static void test_sorry_lifecycle(void) {
    /* Theory:
     *   sort 0: wff (provable)
     *   term 0: p () : wff
     *   thm 0 (axiom A0): |- p
     *   thm 1 (T1): proves |- p via ProofSorry (introduces hole H0)
     *   thm 2 (T2): proves |- p by citing T1 (no own sorry -> DEPENDENT on H0)
     *   thm 3 (T3): proves |- p by citing A0 (clean -> VERIFIED, depends on A0)
     */
    MmbMini m = {0};
    uint8_t wff = mmb_add_sort(&m, MMB_MOD_PROVABLE);
    uint32_t t_p = mmb_add_term(&m, 0, NULL, ty_word(false, wff, 0));

    Buf u_p = {0};
    buf_cmd(&u_p, 0x30u, t_p); /* UTerm p */

    /* Axiom 0: Term p, END */
    Buf p_ax = {0};
    buf_cmd(&p_ax, 0x10u, t_p);
    buf_u8(&p_ax, 0x00u);
    uint32_t ax0 = mmb_add_thm_stmt(&m, 0x02u, 0, NULL, u_p.data, u_p.len, p_ax.data, p_ax.len);

    /* T1: Term p, Sorry, END */
    Buf p_t1 = {0};
    buf_cmd(&p_t1, 0x10u, t_p);
    buf_u8(&p_t1, 0x20u); /* ProofSorry */
    buf_u8(&p_t1, 0x00u);
    uint32_t t1 = mmb_add_thm_stmt(&m, 0x06u, 0, NULL, u_p.data, u_p.len, p_t1.data, p_t1.len);

    /* T2: Term p, Thm T1, END */
    Buf p_t2 = {0};
    buf_cmd(&p_t2, 0x10u, t_p);
    buf_cmd(&p_t2, 0x14u, t1); /* ProofThm T1 */
    buf_u8(&p_t2, 0x00u);
    uint32_t t2 = mmb_add_thm_stmt(&m, 0x06u, 0, NULL, u_p.data, u_p.len, p_t2.data, p_t2.len);

    /* T3: Term p, Thm A0, END */
    Buf p_t3 = {0};
    buf_cmd(&p_t3, 0x10u, t_p);
    buf_cmd(&p_t3, 0x14u, ax0); /* ProofThm A0 */
    buf_u8(&p_t3, 0x00u);
    uint32_t t3 = mmb_add_thm_stmt(&m, 0x06u, 0, NULL, u_p.data, u_p.len, p_t3.data, p_t3.len);

    Buf mmb = mmb_build(&m);
    free(u_p.data);
    free(p_ax.data);
    free(p_t1.data);
    free(p_t2.data);
    free(p_t3.data);
    mmb_mini_free(&m);

    /* 1. Strict default mode MUST REFUSE ProofSorry */
    {
        Mm0Theory *th = mm0_theory_new();
        Mm0Options opt;
        mm0_options_init(&opt);
        opt.without_spec = true;
        Mm0Error err = {0};
        Mm0Status st = mm0_load_mmb(th, mmb.data, mmb.len, NULL, 0, &opt, &err);
        CHECK(st == MM0_REFUSED, "strict default refuses ProofSorry (got %s)", mm0_status_name(st));
        CHECK(err.reason && strstr(err.reason, "Sorry") != NULL,
              "strict refusal mentions Sorry (got '%s')", err.reason ? err.reason : "");
        mm0_theory_free(th);
    }

    /* 4, 6, 7. Hole-aware mode with RcHoleLedger + Mm0CompiledSession */
    {
        RcHoleLedger *ledger = rc_hole_ledger_new(NULL);
        Mm0CompiledSession *sess = mm0_compiled_session_new(ledger);
        Mm0Theory *th = mm0_theory_new();
        Mm0Options opt;
        mm0_options_init(&opt);
        opt.without_spec = true;
        opt.allow_holes = true;
        opt.hole_ledger = ledger;
        Mm0Error err = {0};

        Mm0Status st = mm0_compiled_session_load_mmb(sess, th, mmb.data, mmb.len, NULL, 0, &opt, &err);
        CHECK(st == MM0_OK, "allow_holes loads sorry theorem chain (got %s: %s)",
              mm0_status_name(st), err.reason ? err.reason : "");
        CHECK(rc_hole_ledger_len(ledger) == 1u && rc_hole_ledger_open_count(ledger) == 1u,
              "ledger recorded exactly 1 open hole (len=%u open=%u)",
              rc_hole_ledger_len(ledger), rc_hole_ledger_open_count(ledger));

        RcHoleView hv0 = {0};
        CHECK(rc_hole_ledger_get(ledger, 0u, &hv0) && hv0.status == RC_HOLE_OPEN &&
              hv0.owner_id == t1 && strcmp(hv0.kind, "sorry") == 0,
              "hole 0 belongs to T1 with kind 'sorry'");

        uint32_t axs = 99, hs = 99;
        CHECK(mm0_compiled_session_thm_verdict(sess, ax0, &axs, &hs) == MM0_VERDICT_AXIOM &&
              axs == 1u && hs == 0u, "A0 is AXIOM (1 ax, 0 holes)");
        CHECK(mm0_compiled_session_thm_verdict(sess, t1, &axs, &hs) == MM0_VERDICT_ADMITTED &&
              axs == 0u && hs == 1u, "T1 is ADMITTED (0 ax, 1 open hole)");
        CHECK(mm0_compiled_session_thm_verdict(sess, t2, &axs, &hs) == MM0_VERDICT_DEPENDENT &&
              axs == 0u && hs == 1u, "T2 citing T1 is DEPENDENT (0 ax, 1 open hole)");
        CHECK(mm0_compiled_session_thm_verdict(sess, t3, &axs, &hs) == MM0_VERDICT_VERIFIED &&
              axs == 1u && hs == 0u, "T3 citing A0 is VERIFIED (1 ax, 0 open holes)");

        /* Admit a second hole H1 to test multi-hop chaining and 2-cycle refusal */
        uint32_t h1_thm_id = 0, h1_id = 99;
        CHECK(mm0_compiled_session_admit_hole(sess, "aux.hole", "(mmb-aux)", &h1_thm_id, &h1_id) &&
              h1_id == 1u, "admitted second hole H1");

        /* 6a. Self-loop H0 -> H0 MUST be refused */
        uint32_t self_h[1] = {0u};
        CHECK(!mm0_compiled_session_fill_hole(sess, 0u, NULL, 0u, self_h, 1u),
              "self-loop fill H0 -> H0 refused");

        /* Acyclic H0 -> H1 MUST succeed */
        uint32_t dep_h1[1] = {h1_id};
        CHECK(mm0_compiled_session_fill_hole(sess, 0u, NULL, 0u, dep_h1, 1u),
              "acyclic fill H0 -> H1 accepted");
        CHECK(rc_hole_ledger_open_count(ledger) == 1u && rc_hole_ledger_filled_count(ledger) == 1u,
              "ledger has 1 filled (H0) and 1 open (H1)");

        /* 6b. 2-cycle H1 -> H0 MUST be refused! */
        uint32_t dep_h0[1] = {0u};
        CHECK(!mm0_compiled_session_fill_hole(sess, h1_id, NULL, 0u, dep_h0, 1u),
              "2-cycle fill H1 -> H0 refused");

        /* T2 still DEPENDENT (now transitively on H1) */
        CHECK(mm0_compiled_session_thm_verdict(sess, t2, &axs, &hs) == MM0_VERDICT_DEPENDENT &&
              axs == 0u && hs == 1u, "T2 remains DEPENDENT while H1 is open");

        /* 7. Fill H1 with axiom A0 (0 holes) -> T1 & T2 upgrade to VERIFIED without rechecking! */
        uint32_t fill_ax[1] = {ax0};
        CHECK(mm0_compiled_session_fill_hole(sess, h1_id, fill_ax, 1u, NULL, 0u),
              "valid fill H1 -> {A0} accepted");
        CHECK(rc_hole_ledger_open_count(ledger) == 0u && rc_hole_ledger_filled_count(ledger) == 2u,
              "ledger has 0 open, 2 filled holes");

        /* Double-fill of H1 MUST be refused */
        CHECK(!mm0_compiled_session_fill_hole(sess, h1_id, fill_ax, 1u, NULL, 0u),
              "double-fill of already-filled H1 refused");

        /* Check T1 & T2 upgraded directly in MM0Kernel.module */
        CHECK(mm0_compiled_session_thm_verdict(sess, t1, &axs, &hs) == MM0_VERDICT_VERIFIED &&
              axs == 1u && hs == 0u, "T1 upgraded to VERIFIED (1 ax, 0 open holes)");
        CHECK(mm0_compiled_session_thm_verdict(sess, t2, &axs, &hs) == MM0_VERDICT_VERIFIED &&
              axs == 1u && hs == 0u, "T2 upgraded to VERIFIED without rechecking (1 ax, 0 open holes)");

        /* Cross-check RcHoleLedger resolution matches MM0Kernel.module */
        uint32_t base_h[1] = {0u};
        uint32_t *res_axs = NULL, res_naxs = 0, *res_hs = NULL, res_nhs = 0;
        CHECK(rc_hole_ledger_resolve(ledger, NULL, 0u, base_h, 1u,
                                     &res_axs, &res_naxs, &res_hs, &res_nhs) &&
              res_naxs == 1u && res_axs[0] == ax0 && res_nhs == 0u,
              "RcHoleLedger transitive resolve agrees with MM0Kernel.module");
        rc_hole_ledger_free_buf(ledger, res_axs);
        rc_hole_ledger_free_buf(ledger, res_hs);

        mm0_theory_free(th);
        mm0_compiled_session_free(sess);
        rc_hole_ledger_free(ledger);
    }

    free(mmb.data);
}

/* ── Test 2: ProofSorry in MODE_DEF is ALWAYS refused even with allow_holes ─ */

static void test_sorry_in_def_refused(void) {
    MmbMini m = {0};
    uint8_t wff = mmb_add_sort(&m, MMB_MOD_PROVABLE);
    uint32_t t_p = mmb_add_term(&m, 0, NULL, ty_word(false, wff, 0));

    Buf u_p = {0};
    buf_cmd(&u_p, 0x30u, t_p);

    /* Def body tries Term p, Sorry, END */
    Buf p_def = {0};
    buf_cmd(&p_def, 0x10u, t_p);
    buf_u8(&p_def, 0x20u); /* ProofSorry in MODE_DEF */
    buf_u8(&p_def, 0x00u);
    mmb_add_def(&m, 0, NULL, ty_word(false, wff, 0), u_p.data, u_p.len, p_def.data, p_def.len);

    Buf mmb = mmb_build(&m);
    free(u_p.data);
    free(p_def.data);
    mmb_mini_free(&m);

    RcHoleLedger *ledger = rc_hole_ledger_new(NULL);
    Mm0CompiledSession *sess = mm0_compiled_session_new(ledger);
    Mm0Theory *th = mm0_theory_new();
    Mm0Options opt;
    mm0_options_init(&opt);
    opt.without_spec = true;
    opt.allow_holes = true;
    opt.hole_ledger = ledger;
    Mm0Error err = {0};

    Mm0Status st = mm0_compiled_session_load_mmb(sess, th, mmb.data, mmb.len, NULL, 0, &opt, &err);
    CHECK(st == MM0_REFUSED, "ProofSorry in MODE_DEF refused even with allow_holes (got %s)",
          mm0_status_name(st));
    CHECK(err.reason && strstr(err.reason, "Sorry") != NULL,
          "MODE_DEF Sorry reason mentions Sorry (got '%s')", err.reason ? err.reason : "");
    CHECK(rc_hole_ledger_len(ledger) == 0u, "refused def added 0 holes");

    mm0_theory_free(th);
    mm0_compiled_session_free(sess);
    rc_hole_ledger_free(ledger);
    free(mmb.data);
}

/* ── Test 3: ProofSorry on non-provable sort is ALWAYS refused ─────────── */

static void test_sorry_nonprovable_refused(void) {
    MmbMini m = {0};
    uint8_t set = mmb_add_sort(&m, 0u); /* NOT provable */
    uint32_t t_c = mmb_add_term(&m, 0, NULL, ty_word(false, set, 0));

    Buf u_c = {0};
    buf_cmd(&u_c, 0x30u, t_c);

    Buf p_bad = {0};
    buf_cmd(&p_bad, 0x10u, t_c);
    buf_u8(&p_bad, 0x20u); /* Sorry on non-provable sort */
    buf_u8(&p_bad, 0x00u);
    mmb_add_thm_stmt(&m, 0x06u, 0, NULL, u_c.data, u_c.len, p_bad.data, p_bad.len);

    Buf mmb = mmb_build(&m);
    free(u_c.data);
    free(p_bad.data);
    mmb_mini_free(&m);

    RcHoleLedger *ledger = rc_hole_ledger_new(NULL);
    Mm0CompiledSession *sess = mm0_compiled_session_new(ledger);
    Mm0Theory *th = mm0_theory_new();
    Mm0Options opt;
    mm0_options_init(&opt);
    opt.without_spec = true;
    opt.allow_holes = true;
    opt.hole_ledger = ledger;
    Mm0Error err = {0};

    Mm0Status st = mm0_compiled_session_load_mmb(sess, th, mmb.data, mmb.len, NULL, 0, &opt, &err);
    CHECK(st == MM0_REFUSED, "ProofSorry on non-provable sort refused (got %s)",
          mm0_status_name(st));
    CHECK(err.reason && strstr(err.reason, "provable sort") != NULL,
          "non-provable Sorry reason mentions provable sort (got '%s')", err.reason ? err.reason : "");
    CHECK(rc_hole_ledger_len(ledger) == 0u, "refused non-provable sorry added 0 holes");

    mm0_theory_free(th);
    mm0_compiled_session_free(sess);
    rc_hole_ledger_free(ledger);
    free(mmb.data);
}

/* ── Test 5: Planted-fault control (sorry never masks other kernel faults) */

static void test_sorry_does_not_mask_faults(void) {
    /* Subtest 5a: valid ProofSorry followed by bad Refl on two freshly allocated copies of p */
    {
        MmbMini m = {0};
        uint8_t wff = mmb_add_sort(&m, MMB_MOD_PROVABLE);
        uint32_t t_p = mmb_add_term(&m, 0, NULL, ty_word(false, wff, 0));

        Buf u_p = {0};
        buf_cmd(&u_p, 0x30u, t_p);

        /* Stack: Term p (copy1), Term p (copy2), Sorry -> [copy1, |- copy2],
         * Conv -> [|- copy1, copy1 =?= copy2], Refl -> MUST FAIL (distinct alloc ids)! */
        Buf p_bad = {0};
        buf_cmd(&p_bad, 0x10u, t_p);
        buf_cmd(&p_bad, 0x10u, t_p);
        buf_u8(&p_bad, 0x20u); /* valid Sorry */
        buf_u8(&p_bad, 0x17u); /* Conv */
        buf_u8(&p_bad, 0x18u); /* Refl -> planted fault! */
        buf_u8(&p_bad, 0x00u);
        mmb_add_thm_stmt(&m, 0x06u, 0, NULL, u_p.data, u_p.len, p_bad.data, p_bad.len);

        Buf mmb = mmb_build(&m);
        free(u_p.data);
        free(p_bad.data);
        mmb_mini_free(&m);

        RcHoleLedger *ledger = rc_hole_ledger_new(NULL);
        Mm0CompiledSession *sess = mm0_compiled_session_new(ledger);
        Mm0Theory *th = mm0_theory_new();
        Mm0Options opt;
        mm0_options_init(&opt);
        opt.without_spec = true;
        opt.allow_holes = true;
        opt.hole_ledger = ledger;
        Mm0Error err = {0};

        Mm0Status st = mm0_compiled_session_load_mmb(sess, th, mmb.data, mmb.len, NULL, 0, &opt, &err);
        CHECK(st == MM0_REFUSED, "planted Refl fault alongside Sorry refused (got %s)",
              mm0_status_name(st));
        CHECK(err.reason && strstr(err.reason, "Refl") != NULL,
              "planted Refl fault reports Refl failure (got '%s')", err.reason ? err.reason : "");
        CHECK(rc_hole_ledger_len(ledger) == 0u, "rolled-back sorry+fault theorem added 0 holes");

        mm0_theory_free(th);
        mm0_compiled_session_free(sess);
        rc_hole_ledger_free(ledger);
        free(mmb.data);
    }

    /* Subtest 5b: valid ProofSorry + DV violation citing axiom {x: set} (a: wff): |- a */
    {
        MmbMini m = {0};
        uint8_t wff = mmb_add_sort(&m, MMB_MOD_PROVABLE);
        uint8_t set = mmb_add_sort(&m, 0u);
        uint32_t t_p = mmb_add_term(&m, 0, NULL, ty_word(false, wff, 0));

        /* Axiom A0 {x: set} (a: wff): |- a   (a does NOT depend on x -> DV(x, a)!) */
        uint64_t ax_tys[2] = {ty_word(true, set, 1u), ty_word(false, wff, 0u)};
        Buf u_ax = {0};
        buf_cmd(&u_ax, 0x32u, 1u); /* URef 1 (a) */
        Buf p_ax = {0};
        buf_cmd(&p_ax, 0x12u, 1u); /* Ref 1 (a) */
        buf_u8(&p_ax, 0x00u);
        uint32_t ax0 = mmb_add_thm_stmt(&m, 0x02u, 2, ax_tys, u_ax.data, u_ax.len, p_ax.data, p_ax.len);

        /* Theorem T1 {x: set} (a: wff x): tries Sorry on p, then cites A0 with (x, a) -> DV fault! */
        uint64_t t1_tys[2] = {ty_word(true, set, 1u), ty_word(false, wff, 1u)};
        Buf u_t1 = {0};
        buf_cmd(&u_t1, 0x32u, 1u); /* URef 1 */
        Buf p_t1 = {0};
        buf_cmd(&p_t1, 0x10u, t_p); /* Term p */
        buf_u8(&p_t1, 0x20u);       /* valid Sorry on p (leaves |- p on stack) */
        buf_cmd(&p_t1, 0x12u, 0u);  /* Ref 0 (x) */
        buf_cmd(&p_t1, 0x12u, 1u);  /* Ref 1 (a, depends on x!) */
        buf_cmd(&p_t1, 0x12u, 1u);  /* goal a */
        buf_cmd(&p_t1, 0x14u, ax0); /* ProofThm A0 -> DV violation! */
        buf_u8(&p_t1, 0x00u);
        mmb_add_thm_stmt(&m, 0x06u, 2, t1_tys, u_t1.data, u_t1.len, p_t1.data, p_t1.len);

        Buf mmb = mmb_build(&m);
        free(u_ax.data);
        free(p_ax.data);
        free(u_t1.data);
        free(p_t1.data);
        mmb_mini_free(&m);

        RcHoleLedger *ledger = rc_hole_ledger_new(NULL);
        Mm0CompiledSession *sess = mm0_compiled_session_new(ledger);
        Mm0Theory *th = mm0_theory_new();
        Mm0Options opt;
        mm0_options_init(&opt);
        opt.without_spec = true;
        opt.allow_holes = true;
        opt.hole_ledger = ledger;
        Mm0Error err = {0};

        Mm0Status st = mm0_compiled_session_load_mmb(sess, th, mmb.data, mmb.len, NULL, 0, &opt, &err);
        CHECK(st == MM0_REFUSED, "planted DV fault alongside Sorry refused (got %s)",
              mm0_status_name(st));
        CHECK(err.reason && strstr(err.reason, "disjoint variable violation") != NULL,
              "planted DV fault reports DV violation (got '%s')", err.reason ? err.reason : "");
        CHECK(rc_hole_ledger_len(ledger) == 0u, "rolled-back sorry+DV theorem added 0 holes");

        mm0_theory_free(th);
        mm0_compiled_session_free(sess);
        rc_hole_ledger_free(ledger);
        free(mmb.data);
    }
}

/* ── Test 8: Kernel mode controls (the entry kernel.mm0 of checked execution) ── */

/* Runs last: it changes the entry's mode, and a mode set again starts its counts afresh. */
static void test_mode_controls(void) {
    RcKernelMode initial = mm0_kernel_get_mode();
    CHECK(initial == RC_KERNEL_COMPILED || initial == RC_KERNEL_DIFF || initial == RC_KERNEL_NATIVE_ORACLE,
          "current kernel mode is valid");
    FILE *quiet = tmpfile();
    CHECK(quiet != NULL, "a stream for the refusals");
    if (!quiet) return;
    CHECK(!cetta_check_configure("kernel.mm0=native", "test", quiet), "kernel.mm0=native refused");
    CHECK(!cetta_check_configure("kernel.mm0=compiled", "test", quiet), "kernel.mm0=compiled refused");
    CHECK(!cetta_check_configure("kernel.mm0=diff", "test", quiet), "kernel.mm0=diff refused");
    CHECK(!cetta_check_configure("kernel.mm0=native-oracle", "test", quiet), "kernel.mm0=native-oracle refused");
    CHECK(!cetta_check_configure("kernel.mm0=sampled:2", "test", quiet), "kernel.mm0 is never sampled");
    CHECK(mm0_kernel_get_mode() == initial, "a refused setting changes nothing");
    CHECK(cetta_check_configure("kernel.mm0=checked", "test", quiet) && mm0_kernel_get_mode() == RC_KERNEL_DIFF,
          "kernel.mm0=checked runs both kernels");
    CHECK(cetta_check_configure("kernel.mm0=fast", "test", quiet) &&
          mm0_kernel_get_mode() == RC_KERNEL_NATIVE_ORACLE, "kernel.mm0=fast runs the native kernel alone");
    CHECK(cetta_check_configure("kernel.mm0=reference", "test", quiet) &&
          mm0_kernel_get_mode() == RC_KERNEL_COMPILED, "kernel.mm0=reference runs the compiled kernel");
    fclose(quiet);
    const char *restore = initial == RC_KERNEL_DIFF ? "kernel.mm0=checked"
                        : initial == RC_KERNEL_NATIVE_ORACLE ? "kernel.mm0=fast" : "kernel.mm0=reference";
    CHECK(cetta_check_configure(restore, "test", stderr) && mm0_kernel_get_mode() == initial,
          "the mode the run started with is restored");
}

int main(void) {
    test_sorry_lifecycle();
    test_sorry_in_def_refused();
    test_sorry_nonprovable_refused();
    test_sorry_does_not_mask_faults();
    test_mode_controls();
    printf("Mm0HolesSummary %d %d\n", g_pass + g_fail, g_fail);
    return g_fail ? 1 : 0;
}
