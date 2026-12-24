/* hol_qdag.h - HOLR v2 (Q-DAG instantiation for HOL Light).
 *
 * Implements:
 *   - 1-pass static resource validator (hol_qdag_validate, Theorem 2)
 *   - Streaming HOLR v2 replay engine (HolQdagReplay) reusing HolKernel's
 *     exact native inference rules, anchors, axiom policies, and GC.
 *   - Canonical opcode map for HOL Light over Q-DAG Layer 0+1. */
#ifndef HOL_QDAG_H
#define HOL_QDAG_H

#include "hol_replay.h"
#include "../mam/cetta_qdag_frame.h"
#include "../mam/cetta_qdag_bank.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Sort indices in HOLR v2 (nsorts = 3; names N are append-only). */
enum {
    HOL_QDAG_SORT_Y = 0, /* Type */
    HOL_QDAG_SORT_T = 1, /* Term */
    HOL_QDAG_SORT_H = 2, /* Thm  */
    HOL_QDAG_NSORTS = 3
};

/* Per-port output destination modes (2 bits). */
enum {
    HOL_QDAG_OUT_DISCARD = 0,
    HOL_QDAG_OUT_STACK   = 1,
    HOL_QDAG_OUT_BANK    = 2
};

/* Observer theorem operand modes (2 bits). */
enum {
    HOL_QDAG_OBS_BORROW = 0, /* peek S_H[top] without popping (&H) */
    HOL_QDAG_OBS_POP    = 1, /* pop S_H[top] (linear consume) */
    HOL_QDAG_OBS_BANK   = 2  /* read Ref_H from B_H (KEEP or TAKE) */
};

/* HOLR v2 fast 1-byte opcode bases.
 * Hot binary ops (7 x 8 = 56 codes, 0x00..0x37):
 *   base + ((save_bank << 2) | (arg1_bank << 1) | arg0_bank)
 * Hot unary ops (5 x 4 = 20 codes, 0x40..0x53):
 *   base + ((save_bank << 1) | arg0_bank) */
enum {
    HOL2_COMB_BASE        = 0x00, /* 0x00..0x07 */
    HOL2_ABS_BASE         = 0x08, /* 0x08..0x0F */
    HOL2_TRANS_BASE       = 0x10, /* 0x10..0x17 */
    HOL2_MK_COMB_BASE     = 0x18, /* 0x18..0x1F */
    HOL2_EQ_MP_BASE       = 0x20, /* 0x20..0x27 */
    HOL2_DEDUCT_BASE      = 0x28, /* 0x28..0x2F */
    HOL2_ABS_RULE_BASE    = 0x30, /* 0x30..0x37 */

    HOL2_REFL_BASE        = 0x40, /* 0x40..0x43 */
    HOL2_BETA_BASE        = 0x44, /* 0x44..0x47 */
    HOL2_ASSUME_BASE      = 0x48, /* 0x48..0x4B */
    HOL2_NEW_AXIOM_BASE   = 0x4C, /* 0x4C..0x4F */
    HOL2_NEW_DEF_BASE     = 0x50, /* 0x50..0x53 */

    HOL2_INST_1_BASE      = 0x60, /* 0x60..0x61 (+save) */
    HOL2_INST_2_BASE      = 0x62, /* 0x62..0x63 */
    HOL2_INST_3_BASE      = 0x64, /* 0x64..0x65 */
    HOL2_INST_N_BASE      = 0x66, /* 0x66..0x67 */
    HOL2_INST_TYPE_1_BASE = 0x68, /* 0x68..0x69 */
    HOL2_INST_TYPE_2_BASE = 0x6A, /* 0x6A..0x6B */
    HOL2_INST_TYPE_N_BASE = 0x6C, /* 0x6C..0x6D */

    HOL2_NAME             = 0x70,
    HOL2_TYVAR_BASE       = 0x71, /* 0x71..0x72 (+save) */
    HOL2_TYAPP_0_BASE     = 0x73, /* 0x73..0x74 (+save) */
    HOL2_TYAPP_1_BASE     = 0x75, /* 0x75..0x78 (+save*2 + arg0_bank) */
    HOL2_TYAPP_N_BASE     = 0x79, /* 0x79..0x7A (+save) */
    HOL2_VAR_BASE         = 0x7B, /* 0x7B..0x7E (+save*2 + ty_bank) */
    HOL2_CONST_BASE       = 0x80, /* 0x80..0x83 (+save*2 + ty_bank) */

    HOL2_EMIT_BASE        = 0x84, /* 0x84..0x86 (+obs_mode: 0=BORROW,1=POP,2=BANK) */
    HOL2_LABEL_BASE       = 0x87, /* 0x87..0x89 */
    HOL2_EXPECT_BASE      = 0x8A, /* 0x8A..0x8C */
    HOL2_EXPECT_ALPHA_BASE= 0x8D, /* 0x8D..0x8F */
    HOL2_EXPECT_AXIOMS_BASE=0x90, /* 0x90..0x92 */
    HOL2_EXPECT_REFUSED   = 0x93,

    HOL2_NEW_TYPE         = 0x94,
    HOL2_NEW_CONST_BASE   = 0x95, /* 0x95..0x96 (+ty_bank) */
    HOL2_NEW_TYPEDEF      = 0x97, /* port_byte, n0, n1, n2, H */
    HOL2_POLICY           = 0x98,
    HOL2_NOP              = 0x99, /* exact-mode probe boundary marker (resets last_refused=false) */

    HOL2_GENERIC          = 0xFE  /* generic escape: holr1_op, port_flags, ... */
};

typedef struct HolQdagReplay HolQdagReplay;

typedef struct {
    uint64_t records;
    uint64_t frames_verified;
    uint64_t expectations_checked;
    uint64_t names;
    uint64_t emitted;
    uint64_t delivered;
    uint64_t failed;
    uint32_t peak_stack[HOL_QDAG_NSORTS];
    uint32_t peak_slots[HOL_QDAG_NSORTS];
    uint32_t live_stack[HOL_QDAG_NSORTS];
    uint32_t live_slots[HOL_QDAG_NSORTS];
    bool use_mru;
    bool probe_mode;
} HolQdagInfo;

/* 1-pass static linear resource validator (Theorem 2): verifies header,
 * all frame/trailer hashes, exact stack/slot bounds, KEEP-before-TAKE
 * discipline, and zero leaks at END without executing any kernel rules. */
typedef struct {
    bool ok;
    CettaQdagFrameStatus frame_err;
    uint64_t records;
    uint64_t fail_record;
    const char *reason;
    uint32_t peak_stack[HOL_QDAG_NSORTS];
    uint32_t peak_slots[HOL_QDAG_NSORTS];
} HolQdagValidateResult;

HolQdagValidateResult hol_qdag_validate(const uint8_t *bytes, size_t len,
                                        bool require_empty_end);

/* Streaming HOLR v2 replay engine */
HolQdagReplay *hol_qdag_replay_new(HolKernel *k, const HolReplayLimits *limits,
                                   HolAxiomPolicy host_policy);
void hol_qdag_replay_free(HolQdagReplay *r);
HolReplayState hol_qdag_replay_feed(HolQdagReplay *r, const void *bytes, size_t n, bool final);
HolReplayState hol_qdag_replay_resume(HolQdagReplay *r, uint64_t budget);
HolReplayState hol_qdag_replay_state(const HolQdagReplay *r);
HolStatus hol_qdag_replay_status(const HolQdagReplay *r);
HolReason hol_qdag_replay_reason(const HolQdagReplay *r);
void hol_qdag_replay_info(const HolQdagReplay *r, HolQdagInfo *out);

/* Delivery, environment, label, and axiom inspection (matches HolReplay) */
HolRef hol_qdag_replay_env(HolQdagReplay *r);
HolRef hol_qdag_replay_next(HolQdagReplay *r);
HolRef hol_qdag_replay_label_thm(HolQdagReplay *r, const char *name, size_t len);
size_t hol_qdag_replay_nlabels(const HolQdagReplay *r);
bool hol_qdag_replay_label_at(const HolQdagReplay *r, size_t i, const char **name, size_t *len);
HolRef hol_qdag_replay_label_thm_at(HolQdagReplay *r, size_t i);
size_t hol_qdag_replay_axioms(const HolQdagReplay *r, uint64_t *out, size_t cap);

#ifdef __cplusplus
}
#endif

#endif /* HOL_QDAG_H */
