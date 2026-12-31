/*
 * tisa_x86.h -- t-ISA to x86-64 (SysV LP64).
 *
 * The entry is at offset zero. For inspection, tisa_x86_emit records the
 * byte pattern and source statement for each span and the checks decided
 * at each loop entry. Callers that only run the code use tisa_x86_compile.
 *
 * Two writers have the same observable behaviour. That of tisa_x86.c gives
 * each statement bytes of its own, and its images can be recorded. That of
 * tisa_code.c writes a value only where an instruction needs it in a register;
 * its images are made to run.
 */
#pragma once

#include "tisa_ref.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    uint32_t         offset, length;   /* a byte range of the image */
    const char      *template_name;    /* the template these bytes instantiate */
    const TcIsaStmt *stmt;             /* the statement realized; NULL for the wrapper and handlers. In code made to
                                          run, the statement whose turn it was: it may have no bytes at all, when its
                                          value is part of a later instruction. */
    bool             fast;             /* in a loop's copy without its entry-decided checks */
    size_t           occurrence;      /* preorder index, omitting SEQ nodes */
} TcIsaX86Span;

/* What became of one loop: whether its checks were decided at its entry
 * (hoisted) and, if not, why. */
typedef struct {
    const TcIsaStmt *loop;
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
    size_t           occurrence;      /* same numbering as the spans */
} TcIsaX86Loop;

typedef struct {
    uint8_t      *bytes;  size_t len;     /* inspection copy, if requested; image size */
    TcIsaX86Span *spans;  size_t nspans;
    void         *code;   size_t mapped;  /* executable after load or compile, else NULL */
    TcIsaX86Loop *loops;  size_t nloops;  /* one record per loop, in emission order */
} TcIsaX86;

/* Emits an admitted program. False, with a reason in err, if it is not. */
bool tisa_x86_emit(const TcIsaProgram *prog, TcIsaX86 *out, char *err, size_t cap);

/* Use shorter fields and element-count tests where possible. The regular
 * entry point preserves the byte layout of previously linked images. */
bool tisa_x86_emit_compact(const TcIsaProgram *prog, TcIsaX86 *out, char *err, size_t cap);

/* The code that tisa_x86_compile makes, for inspection. */
bool tisa_x86_emit_fast(const TcIsaProgram *prog, TcIsaX86 *out, char *err, size_t cap);

/* Maps the image executable (written, then made read-only and executable). */
bool tisa_x86_load(TcIsaX86 *x, char *err, size_t cap);

/* Admit, emit and load for execution. The mapping owns its bytes and
 * retains no source pointers. Keep the program's entry declarations for
 * tisa_x86_run. Its statement tree may be released after this call. */
bool tisa_x86_compile(const TcIsaProgram *prog, TcIsaX86 *out, char *err, size_t cap);

/* Validates the entry (section 6) and runs the loaded image: the native
 * counterpart of tisa_run. */
TcIsaOutcome tisa_x86_run(const TcIsaProgram *prog, const TcIsaX86 *x,
                          TcIsaRuntimeFrame *frame, uint64_t regs[TISA_NUM_VREGS]);

/* The same, for one of several runs with one frame, as after a pause: `known`,
 * {0} before the first, makes the later ones cheaper (tisa_ref.h). */
TcIsaOutcome tisa_x86_run_again(const TcIsaProgram *prog, const TcIsaX86 *x, TcIsaRuntimeFrame *frame,
                                uint64_t regs[TISA_NUM_VREGS], TcIsaLayout *known);

/* The same behind such a run with the same registers, if it returned and nothing but the
 * bytes of the regions, the allowance and fuel_used has changed since, and these are in
 * order: then there is nothing to validate. */
TcIsaOutcome tisa_x86_run_on(const TcIsaX86 *x, TcIsaRuntimeFrame *frame,
                             const uint64_t regs[TISA_NUM_VREGS]);

void tisa_x86_free(TcIsaX86 *x);

#ifdef __cplusplus
}
#endif
