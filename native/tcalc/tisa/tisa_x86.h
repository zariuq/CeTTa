/*
 * tisa_x86.h -- t-ISA to x86-64 (SysV LP64).
 *
 * An admitted program becomes one image with the reference's observable
 * behaviour (tisa_x86.c says how). The image starts with the public entry; its
 * spans name the statement behind every byte range, and each counted loop that
 * a run can reach has a record of the checks decided at its entry.
 */
#pragma once

#include "tisa_ref.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Where a statement stands in the program: as child `child` of what stands at
 * the path `up` (SEQ first 0, second 1; IF then 1, else 2; a loop's body 0, a
 * funded loop's pause 1). Path 0 is the root. */
typedef struct { uint32_t up; uint8_t child; } TcIsaX86Path;

typedef struct {
    uint32_t         offset, length;   /* a byte range of the image */
    const char      *template_name;    /* what the statement has become, as "ADDR-DIRECT" for one without a check */
    const TcIsaStmt *stmt;             /* the statement whose turn it was when the bytes were made; NULL for the
                                          wrapper and handlers. A value may be written later than its statement, or
                                          be part of another instruction: then its statement has no bytes. */
    uint32_t         path;             /* where it stands; one statement may stand in several places */
    bool             fast;             /* in a loop's copy without its entry-decided checks, or a branch out of it */
} TcIsaX86Span;

/* What became of one counted loop: whether its checks were decided at its entry
 * (hoisted) and, if not, why. */
typedef struct {
    const TcIsaStmt *loop;
    uint32_t         path;
    bool             hoisted;
    const char      *reason;          /* why not hoisted; NULL when hoisted */
    uint32_t         hoisted_checks;  /* region accesses the fast copy runs unchecked */
    uint32_t         kept_checks;     /* region accesses it still checks */
    uint64_t         fund_units;      /* FUND units per iteration tested at entry; 0 if none */
    /* What the entry test establishes, for x from 0 to n - 1: each range's
     * pointer base + k*x + c, for every c in [lo, hi], lies in its region
     * (base is a register, or 0xFE for the region's own base). */
    uint32_t         nranges;
    struct { uint8_t region, base; uint32_t k; int64_t lo, hi; } ranges[16];
} TcIsaX86Loop;

typedef struct {
    uint8_t      *bytes;  size_t len;     /* the exact image; the entry is offset 0 */
    TcIsaX86Span *spans;  size_t nspans;
    TcIsaX86Path *paths;  size_t npaths;
    void         *code;   size_t mapped;  /* an executable copy after tisa_x86_load, else NULL */
    TcIsaX86Loop *loops;  size_t nloops;  /* one record per counted loop, in emission order */
} TcIsaX86;

/* Emits an admitted program. False, with a reason in err, if it is not. */
bool tisa_x86_emit(const TcIsaProgram *prog, TcIsaX86 *out, char *err, size_t cap);

/* Maps the image executable (written, then made read-only and executable). */
bool tisa_x86_load(TcIsaX86 *x, char *err, size_t cap);

/* Validates the entry (section 6) and runs the loaded image: the native
 * counterpart of tisa_run. */
TcIsaOutcome tisa_x86_run(const TcIsaProgram *prog, const TcIsaX86 *x,
                          TcIsaRuntimeFrame *frame, uint64_t regs[TISA_NUM_VREGS]);

/* The same, for one of several runs with one frame, as after a pause: `known`,
 * {0} before the first, makes the later ones cheaper (tisa_ref.h). */
TcIsaOutcome tisa_x86_run_again(const TcIsaProgram *prog, const TcIsaX86 *x, TcIsaRuntimeFrame *frame,
                                uint64_t regs[TISA_NUM_VREGS], TcIsaLayout *known);

void tisa_x86_free(TcIsaX86 *x);

#ifdef __cplusplus
}
#endif
