/*
 * tisa_code.c -- t-ISA to x86-64 (SysV LP64), as code to run.
 *
 * The image has the reference's observable behaviour: outcome, status, ret_val,
 * fuel_used and every region byte, as the images of tisa_x86.c, where each
 * statement has bytes of its own. v0, the frame, is rdi throughout. The other
 * registers of the program, the remaining allowance (fuel_budget - fuel_used)
 * and two scratch registers get machine registers in `assign`; of those that
 * belong to its caller the image saves the ones it uses, and every exit writes
 * fuel_used back. A run that stops on a failure jumps to a shared handler, which
 * writes the outcome code to status and ret_val (SEMANTICS.txt, section 7).
 *
 * Places. A register's value is written into its machine register only where an
 * instruction needs it there. Until then its place is a constant, a sum base +
 * index * 2^scale + disp of machine registers, the word in memory at such a
 * sum, the bits of a register under a mask, or a condition of the flags; and an
 * instruction takes it from there: as its constant, its address, its memory
 * operand, or the condition of its jump. At every point the place of each
 * register, read in the machine's state at that point, gives the value that the
 * register has in t-ISA. `change` keeps this: before a machine register, the
 * flags or the words of a region change, it writes the values that depend on
 * them, unless nobody reads them any more. Where ways meet, and at the entries
 * of a loop, every register that is read there holds its value or is known to be
 * the same constant on every way.
 *
 * Checks are decided by facts gathered in one pass in execution order:
 *
 * Region facts. For each register, whether it holds a region's base plus a
 * known offset c (from the frame's base word, through constant ADDR and MOV),
 * or points into a region with at least `room` bytes after it; for each
 * region, a lower bound on its length (the declared minimum, which entry
 * validation guarantees, raised by each check passed). An access the facts
 * place inside its region runs unchecked; one at a known offset beyond the
 * bound needs one length test; any other gets the full check, each step with
 * one carry or borrow test. Branches join their facts; a loop forgets what its
 * body writes. A check stands where its statement stands, also when the word
 * itself is read later.
 *
 * Index facts. A register x whose value plus n is at most the number of words of a
 * region, in whole numbers, needs no check for the words x, x + 1 up to x + n - 1.
 * This is known after the check of an access at x + n - 1, and in the branch behind
 * a comparison of x + n with the region's size.
 *
 * Indexed ADDR. Its check covers, at once, the bytes that the loads and stores
 * through its result use before the next side effect (a store, FUND, return,
 * branch or loop): those accesses then run unchecked. The outcome cannot
 * differ: an access that would fail fails at the ADDR instead, and nothing
 * observable happens in between. Each register also has an upper bound on its
 * value's width (from load widths, types and arithmetic): when the scaled sum
 * cannot overflow it is compared with the length, and else the index with what
 * the length leaves room for.
 *
 * Loops. In a loop the index x runs from 0 to n - 1 and the body writes
 * neither x nor n (admission). An access whose pointer is b + k*x + c, with b
 * not written by the body, makes checks on partial sums that are monotone in
 * x, so one test at loop entry, at x = 0 and x = n - 1, decides them for every
 * iteration; FUND likewise, against F * n for F units per iteration. When the
 * entry test passes, a copy of the loop runs without those checks; when not,
 * the checked loop runs. Both test at the bottom. The copy is made when it
 * removes checks that depend on x, or the FUND checks of a small body.
 *
 * Funded loops. Subtracting the units from the allowance pays for an entry, and
 * the `jae` behind it is the way to the body: once in front of the loop, and
 * again wherever the body ends, so a turn has no other jump of the loop's own. An
 * entry that the allowance does not cover gives the units back and runs the
 * pause, which stands in front of the body. LEAVE is a jump behind the loop; as
 * a whole branch of an IF it is the IF's own jump. The body and the pause start
 * from the facts that every entry has: those in front of the loop without what
 * the body writes.
 *
 * Division. The processor's own takes its operands in rax and rdx, whose
 * contents are put aside where they are still read, and has no answer for the
 * divisor 0 nor for -2^63 by -1: a divisor in a register is compared first. A
 * constant one needs no division: powers of two are shifts, and for any other k
 * the quotient is the high word of x * M, shifted, with M = 2^p / k rounded up.
 *
 * Each span of the image names the statement whose turn it was when the bytes
 * were made: its own, and those that write the values it is the first to need.
 * A statement may have none.
 */
#define _DEFAULT_SOURCE
#include "tisa_x86.h"
#include "tisa_shapes.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__extension__ typedef unsigned __int128 wide;

/* ---- Registers and condition codes ---------------------------------------- */

enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15, NONE = 0xFF };
enum { SAVED_BY_THE_IMAGE = 1 << RBX | 1 << RBP | 1 << R12 | 1 << R13 | 1 << R14 | 1 << R15 };
enum { CC_O = 0, CC_B = 2, CC_AE = 3, CC_E = 4, CC_NE = 5, CC_BE = 6, CC_A = 7, CC_S = 8, CC_NS = 9, CC_L = 12, CC_GE = 13, CC_LE = 14, CC_G = 15 };

/* Frame words (tisa.h). */
#define AT_BASE(r)  ((int32_t)(16 * (r)))
#define AT_LEN(r)   ((int32_t)(16 * (r) + 8))
#define AT_STATUS   144
#define AT_RET_VAL  152
#define AT_BUDGET   160
#define AT_USED     168

/* ---- Facts and places ------------------------------------------------------- */

enum { F_NONE, F_BASE, F_ROOM, F_BYTES, F_WORDS, F_FITS };
typedef struct {
    uint8_t  kind, region;
    int64_t  c;      /* F_BASE: the register is the region's base plus c */
    uint64_t before; /* F_ROOM: the bytes [reg - before, reg) lie in the region; F_FITS: the register that is compared */
    uint64_t room;   /* F_ROOM: the bytes [reg, reg + room) lie in the region; F_FITS: how many words fit when this is 1 */
} Fact;                /* F_BYTES, F_WORDS: the length of the region, and how many whole words it has */

/* The value x of a register as the index of a word of a region: x + sure is at most the
 * number of its words. x + maybe is so too once x itself is known to be below that number:
 * a comparison has said it of the sum, which wraps only for an x that is no index of any
 * region, for none has 2^61 words. */
typedef struct { uint8_t region; uint32_t sure, maybe; } Reach;

/* An operand: a machine register, or memory at base + index * 2^scale + disp. */
typedef struct { uint8_t reg, base, index, scale; int32_t disp; } Rm;

/* Where a register's value is. In its machine register when `held`: then `at` is
 * that register plus 0, and a constant may be known besides. */
enum { P_REG, P_CONST, P_SUM, P_WORD, P_BITS, P_SREM2, P_FLAG };
enum { BF_NONE, BF_ZERO_BITS, BF_EQ_CONST };
typedef struct {
    uint8_t  kind;
    bool     held;
    uint8_t  region;  /* P_WORD: region; P_BITS/P_SREM2/P_FLAG: tracked source vreg (0 if none) */
    uint8_t  cc;      /* P_FLAG: 1 when this condition holds of the flags, else 0 */
    uint8_t  bfact;   /* P_FLAG: BF_NONE, BF_ZERO_BITS (vreg & k == 0), BF_EQ_CONST (vreg == k) */
    bool     on_true; /* P_FLAG: whether `bfact` holds on the true (1) branch */
    Rm       at;      /* P_SUM: sum; P_WORD: 64-bit word there; P_BITS/P_SREM2: base alone */
    uint64_t k;       /* P_CONST: constant; P_BITS/P_SREM2: mask (m - 1); P_FLAG: mask or constant */
} Place;

typedef struct {
    Fact     reg[TISA_NUM_VREGS];
    Place    val[TISA_NUM_VREGS];
    uint8_t  bits[TISA_NUM_VREGS];    /* each register's value is below 2^bits */
    Reach    reach[TISA_NUM_VREGS];   /* and what it is as an index */
    uint64_t zeros[TISA_NUM_VREGS];   /* bit b is 1 when bit b of register r is known to be 0 */
    uint64_t len[TISA_MAX_REGIONS];   /* each region's length is at least this */
    uint16_t uses, out;               /* the registers that the present statement reads, and those read behind it */
    bool     dead;                    /* no run reaches this point */
} Env;

/* Liveness, in all places where a statement stands: the registers read behind
 * it; per IF, those that its branches read before writing, and per loop, those
 * read at its entries (then_in). And what lies in it: the registers written, in
 * the whole statement and in a loop's body; per IF, whether control can come to
 * the ends of its branches; and how many statements there are, SEQ not counted. */
typedef struct {
    const TcIsaStmt *s;
    uint32_t size;
    uint16_t out, then_in, else_in, writes, body_writes;
    bool     then_ends, else_ends;
} Live;
typedef struct {
    Live *t; size_t cap;
    uint16_t behind;      /* the registers read behind the funded loop whose body is walked */
} LiveMap;

/* Branches that never come to their end, reached at a label with what is known
 * there. They stand behind the funded loop's body or behind the program, out of
 * the way of what goes on. */
typedef struct { const TcIsaStmt *s; uint32_t at; size_t label; bool fast; Env env; } Exit;
typedef struct { Exit *at; size_t n, cap; } Exits;

/* Direct-jump target in a funded loop's leading constant-dispatch chain. */
#define TISA_MAX_DISPATCH 64u
typedef struct {
    uint32_t occ;
    uint64_t k;
    size_t   label;
    bool     is_default;
} DispatchTarget;

/* The funded loop whose body is being emitted. */
typedef struct {
    size_t         top, unpaid, end;    /* the body, the entry not paid for, behind the loop */
    uint32_t       units;
    uint16_t       head, out;           /* the registers read at an entry, and behind the loop */
    uint16_t       same, still;         /* those with one constant in the body, and until behind the loop */
    uint8_t        disp_reg;            /* dispatch register at loop top, or 0 if none */
    uint8_t        ndisp;               /* direct-jump targets discovered in the leading dispatch chain */
    DispatchTarget disp[TISA_MAX_DISPATCH];
    Env            behind;              /* what holds where LEAVE has gone to the end */
} Funded;

typedef struct Hoist Hoist;

/* ---- The assembler -------------------------------------------------------- */

/* The code is made without its jumps: a point of it is behind so many bytes and
 * so many jumps, and `layout` gives the jumps their bytes. */
typedef struct { uint32_t at, jumps; } Mark;
enum { ALWAYS = 0x10, LINE = 0x11 };           /* in place of a condition */
typedef struct {
    uint32_t at;
    uint8_t  cc;       /* LINE is no jump: filler before a loop that ends at the label */
    uint8_t  size;
    size_t   label;
} Jump;
typedef struct { Mark from, to; TcIsaX86Span span; } Piece;

enum { L_INVALID, L_UNSUPPORTED, L_EXHAUSTED, L_OVERFLOW, L_FAIL, L_EPILOGUE, L_FIRST_FREE };
typedef struct {
    uint8_t      *b;      size_t len, cap;
    Piece        *pieces; size_t npieces, piece_cap;
    Mark         *labels; size_t nlabels, label_cap;
    Jump         *jumps;  size_t njumps, jump_cap;
    TcIsaX86Loop *loops;  size_t nloops, loop_cap;
    struct { uint32_t units; size_t label; } *unpaid; size_t nunpaid, unpaid_cap;   /* where a FUND goes that is not covered */
    const TcIsaProgram *prog;
    LiveMap       live;
    uint8_t       hw[TISA_NUM_VREGS];  /* the machine registers of v0 to v11, */
    uint8_t       s0, s1, left;        /* two for passing values, and that of the remaining allowance */
    uint32_t      touched;        /* the machine registers that occur in the image */
    uint16_t      counted;        /* the regions whose length in words is kept, see WORDS */
    uint8_t       base_in[TISA_MAX_REGIONS];  /* the machine register that has the region's base all the time, or NONE, */
    uint16_t      based;          /* and those of them that somebody has read */
    const Hoist  *hoist;          /* the loop whose unchecked copy is being emitted, else NULL */
    bool          fast;           /* in such a copy, or in a branch out of it */
    Exits        *exits;          /* for the branches that never come to their end */
    Funded       *funded;         /* the loop whose body is being emitted, else NULL; NULL in a
                                     counted loop there */
    bool          ends_body;      /* the statement being emitted is the end of that body */
    bool          failed;
} Asm;

static void *grow(void *items, size_t *cap, size_t need, size_t size, bool *failed) {
    if (need <= *cap) return items;
    size_t next = *cap ? *cap * 2 : 64;
    while (next < need) next *= 2;
    void *bigger = realloc(items, next * size);
    if (!bigger) { *failed = true; return items; }
    *cap = next;
    return bigger;
}
static void put(Asm *a, uint8_t x) {
    a->b = grow(a->b, &a->cap, a->len + 1, 1, &a->failed);
    if (!a->failed) a->b[a->len++] = x;
}
static void put32(Asm *a, uint32_t x) { for (unsigned i = 0; i < 4; ++i) put(a, (uint8_t)(x >> (8 * i))); }
static void put64(Asm *a, uint64_t x) { for (unsigned i = 0; i < 8; ++i) put(a, (uint8_t)(x >> (8 * i))); }
static Mark mark(const Asm *a) { return (Mark){(uint32_t)a->len, (uint32_t)a->njumps}; }
static size_t new_label(Asm *a) {
    a->labels = grow(a->labels, &a->label_cap, a->nlabels + 1, sizeof *a->labels, &a->failed);
    if (a->failed) return 0;
    a->labels[a->nlabels] = (Mark){UINT32_MAX, 0};
    return a->nlabels++;
}
static void place(Asm *a, size_t label) { if (!a->failed) a->labels[label] = mark(a); }
static void jcc(Asm *a, uint8_t cc, size_t label) {
    a->jumps = grow(a->jumps, &a->jump_cap, a->njumps + 1, sizeof *a->jumps, &a->failed);
    if (!a->failed) a->jumps[a->njumps++] = (Jump){.at = (uint32_t)a->len, .cc = cc, .label = label};
}
static void jmp(Asm *a, size_t label) { jcc(a, ALWAYS, label); }
/* What was made from `from` on belongs to stmt. */
static void span(Asm *a, Mark from, const char *name, const TcIsaStmt *stmt, uint32_t n) {
    a->pieces = grow(a->pieces, &a->piece_cap, a->npieces + 1, sizeof *a->pieces, &a->failed);
    if (!a->failed)
        a->pieces[a->npieces++] = (Piece){from, mark(a), {.template_name = name, .stmt = stmt, .occurrence = n, .fast = a->fast}};
}
static Rm in(uint8_t reg) { return (Rm){.reg = reg, .base = NONE, .index = NONE}; }
static Rm at(uint8_t base, int32_t disp) { return (Rm){.reg = NONE, .base = base, .index = NONE, .disp = disp}; }
static bool imm8(int64_t k) { return k == (int8_t)k; }
static bool imm32(uint64_t k) { return (uint64_t)(int64_t)(int32_t)k == k; }
static uint32_t one(uint8_t reg) { return reg == NONE ? 0 : UINT32_C(1) << reg; }

/* One instruction with an operand: its opcode (0x0Fxx for two bytes) and the
 * other register, or DIGIT plus the digit that belongs to the opcode. */
enum { DIGIT = 0x20 };
static void encode(Asm *a, bool w, unsigned op, uint8_t reg, Rm m) {
    a->touched |= (reg & DIGIT ? 0 : one(reg)) | one(m.reg);          /* what an address reads was written before */
    if (m.index != NONE && !m.scale && (m.base & 7) == 5) { const uint8_t t = m.base; m.base = m.index; m.index = t; }   /* rbp and r13 as a base need a displacement */
    uint8_t r = (uint8_t)((w ? 8 : 0) | (reg & 8 ? 4 : 0));
    if (m.reg != NONE) r |= m.reg & 8 ? 1 : 0;
    else r |= (uint8_t)((m.index != NONE && m.index & 8 ? 2 : 0) | (m.base != NONE && m.base & 8 ? 1 : 0));
    /* sil and dil exist only with a prefix */
    bool byte = op == 0x88 ? reg >= 4 : (op == 0xF6 || op == 0x0FB6 || op >> 4 == 0xF9) && m.reg != NONE && m.reg >= 4;
    if (r || byte) put(a, 0x40 | r);
    if (op > 0xFF) put(a, (uint8_t)(op >> 8));
    put(a, (uint8_t)op);
    uint8_t field = (uint8_t)((reg & 7) << 3);
    if (m.reg != NONE) { put(a, (uint8_t)(0xC0 | field | (m.reg & 7))); return; }
    if (m.base == NONE) {
        put(a, field | 4); put(a, (uint8_t)(m.scale << 6 | (m.index & 7) << 3 | 5)); put32(a, (uint32_t)m.disp);
        return;
    }
    uint8_t mod = m.disp == 0 && (m.base & 7) != 5 ? 0 : imm8(m.disp) ? 1 : 2;
    bool sib = m.index != NONE || (m.base & 7) == 4;
    put(a, (uint8_t)(mod << 6 | field | (sib ? 4 : m.base & 7)));
    if (sib) put(a, (uint8_t)(m.scale << 6 | ((m.index == NONE ? 4 : m.index) & 7) << 3 | (m.base & 7)));
    if (mod == 1) put(a, (uint8_t)m.disp); else if (mod == 2) put32(a, (uint32_t)m.disp);
}

/* Two-operand arithmetic d := d op m, and its digit for d := d op constant. */
enum { ADD = 0x03, OR = 0x0B, AND = 0x23, SUB = 0x2B, XOR = 0x33, CMP = 0x3B };
static void op(Asm *a, bool w, uint8_t code, uint8_t d, Rm m) { encode(a, w, code, d, m); }
static void op_const(Asm *a, bool w, uint8_t code, Rm d, int32_t k) {
    encode(a, w, imm8(k) ? 0x83 : 0x81, DIGIT | code >> 3, d);
    if (imm8(k)) put(a, (uint8_t)k); else put32(a, (uint32_t)k);
}
static void mov64(Asm *a, uint8_t d, uint8_t s) { if (d != s) encode(a, true, 0x8B, d, in(s)); }
static void mov32(Asm *a, uint8_t d, Rm m) { encode(a, false, 0x8B, d, m); }   /* zero-extends */
static void movsxd(Asm *a, uint8_t d, Rm m) { encode(a, true, 0x63, d, m); }
static void imul(Asm *a, bool w, uint8_t d, Rm m) { encode(a, w, 0x0FAF, d, m); }
static void imul_const(Asm *a, bool w, uint8_t d, Rm m, int32_t k) {
    encode(a, w, imm8(k) ? 0x6B : 0x69, d, m);
    if (imm8(k)) put(a, (uint8_t)k); else put32(a, (uint32_t)k);
}
static void test(Asm *a, bool w, uint8_t x, uint8_t y) { encode(a, w, 0x85, x, in(y)); }
/* group 3 on a 64-bit register: digit 3 neg, 5 imul (rdx:rax := rax * r), 7 idiv (of rdx:rax) */
static void op_one(Asm *a, uint8_t digit, uint8_t r) { encode(a, true, 0xF7, DIGIT | digit, in(r)); }
/* shifts by a constant: digit 4 shl, 5 shr, 7 sar */
static void shift(Asm *a, uint8_t digit, bool w, uint8_t d, uint8_t n) { encode(a, w, 0xC1, DIGIT | digit, in(d)); put(a, n); }
static void cmov(Asm *a, bool w, uint8_t cc, uint8_t d, Rm m) { encode(a, w, 0x0F40u | cc, d, m); }
static void setcc(Asm *a, uint8_t cc, uint8_t d) { encode(a, false, 0x0F90u | cc, DIGIT, in(d)); encode(a, false, 0x0FB6, d, in(d)); }
static void mov_imm(Asm *a, uint8_t d, uint64_t k) {
    a->touched |= one(d);
    if (k <= UINT32_MAX) { if (d & 8) put(a, 0x41); put(a, (uint8_t)(0xB8 | (d & 7))); put32(a, (uint32_t)k); }
    else if (imm32(k)) { encode(a, true, 0xC7, DIGIT, in(d)); put32(a, (uint32_t)k); }
    else { put(a, (uint8_t)(0x48 | (d & 8 ? 1 : 0))); put(a, (uint8_t)(0xB8 | (d & 7))); put64(a, k); }
}
/* the sum of an address, without the flags */
static void sum(Asm *a, uint8_t d, Rm m) {
    if (m.index == NONE && m.disp == 0) mov64(a, d, m.base); else encode(a, true, 0x8D, d, m);
}
static void load(Asm *a, unsigned width, uint8_t d, Rm m) { encode(a, width == 8, width == 1 ? 0x0FB6 : 0x8B, d, m); }
static void store(Asm *a, unsigned width, uint8_t s, Rm m) { encode(a, width == 8, width == 1 ? 0x88 : 0x89, s, m); }
/* the low bytes of k; for width 8 k is a sign-extended imm32 */
static void store_const(Asm *a, unsigned width, Rm m, uint32_t k) {
    encode(a, width == 8, width == 1 ? 0xC6 : 0xC7, DIGIT, m);
    if (width == 1) put(a, (uint8_t)k); else put32(a, k);
}
static void push(Asm *a, uint8_t r) { if (r & 8) put(a, 0x41); put(a, (uint8_t)(0x50 | (r & 7))); }
static void pop(Asm *a, uint8_t r) { if (r & 8) put(a, 0x41); put(a, (uint8_t)(0x58 | (r & 7))); }

/* ---- Layout -------------------------------------------------------------------- */

/* Where a point of the code is in the image, by the bytes in front of each jump. */
static uint32_t offset(const uint32_t *before, Mark m) { return m.at + before[m.jumps]; }
static bool same_point(Mark x, Mark y) { return x.at == y.at && x.jumps == y.jumps; }

/* Where control goes from a label: a jump that stands there is followed. */
static Mark goes_to(const Asm *a, size_t label) {
    for (unsigned steps = 0; steps < 64; ++steps) {
        const Mark m = a->labels[label];
        if (m.at == UINT32_MAX || m.jumps >= a->njumps || a->jumps[m.jumps].at != m.at || a->jumps[m.jumps].cc != ALWAYS) break;
        label = a->jumps[m.jumps].label;
    }
    return a->labels[label];
}

/* n bytes that do nothing: long NOPs. */
static uint8_t *filler(uint8_t *at, size_t n) {
    static const uint8_t nop[10][9] = {{0}, {0x90}, {0x66, 0x90}, {0x0F, 0x1F, 0x00}, {0x0F, 0x1F, 0x40}, {0x0F, 0x1F, 0x44},
                                       {0x66, 0x0F, 0x1F, 0x44}, {0x0F, 0x1F, 0x80}, {0x0F, 0x1F, 0x84}, {0x66, 0x0F, 0x1F, 0x84}};
    while (n) { const size_t k = n < 9 ? n : 9; memcpy(at, nop[k], k); at += k; n -= k; }
    return at;
}

/* Writes the image: what stands behind `code`, which is the prologue, and then
 * the code with its jumps, each in its shortest form. A jump to a jump goes where
 * that one goes, a jump to the next instruction has no bytes, and one to an
 * epilogue that is no longer than a jump is that epilogue. A loop starts on a
 * 64-byte line (the image is mapped page-aligned) when it then lies in fewer of
 * them. Jumps only grow from round to round, so this ends. */
static bool layout(Asm *a, Mark code, TcIsaX86 *out) {
    const size_t n = a->njumps, prologue = a->len - code.at;
    const Mark epilogue = a->labels[L_EPILOGUE];
    const uint32_t tail = code.at - epilogue.at;
    uint32_t *before = malloc((n + 1) * sizeof *before);
    if (!before) return false;
    before[0] = (uint32_t)prologue;
    for (bool again = true; again;) {
        again = false;
        for (size_t k = 0; k < n; ++k) {
            Jump *j = &a->jumps[k];
            if (j->cc == LINE) {
                const Mark end = a->labels[j->label];
                uint32_t top = j->at + before[k], length = end.at - j->at;
                for (size_t i = k + 1; i < end.jumps; ++i) length += a->jumps[i].size;
                j->size = (top % 64 + length + 63) / 64 > (length + 63) / 64 ? (uint8_t)(64 - top % 64) : 0;
            }
            before[k + 1] = before[k] + j->size;
        }
        for (size_t k = 0; k < n; ++k) {
            Jump *j = &a->jumps[k];
            if (j->cc == LINE) continue;
            const Mark to = goes_to(a, j->label);
            if (to.at == UINT32_MAX) { free(before); return false; }
            const int64_t far = (int64_t)offset(before, to) - (int64_t)(j->at + before[k + 1]);
            uint8_t size = !far ? 0 : imm8(far) ? 2 : j->cc == ALWAYS ? 5 : 6;
            if (size && j->cc == ALWAYS && tail <= 5 && same_point(to, epilogue)) size = (uint8_t)tail;
            if (size > j->size) { j->size = size; again = true; }
        }
    }
    out->len = code.at + before[n];
    uint8_t *to = out->bytes = malloc(out->len);
    out->spans = malloc((a->npieces + 1) * sizeof *out->spans);
    if (!to || !out->spans || out->len > INT32_MAX) { free(before); return false; }
    memcpy(to, a->b + code.at, prologue); to += prologue;
    for (size_t k = 0, from = 0; k <= n; ++k) {
        const size_t stop = k < n ? a->jumps[k].at : code.at;
        memcpy(to, a->b + from, stop - from); to += stop - from; from = stop;
        if (k == n) break;
        const Jump *j = &a->jumps[k];
        if (j->cc == LINE) { to = filler(to, j->size); continue; }
        const Mark there = goes_to(a, j->label);
        const uint32_t far = offset(before, there) - (j->at + before[k + 1]);
        if (j->size && j->cc == ALWAYS && tail <= 5 && same_point(there, epilogue)) { memcpy(to, a->b + epilogue.at, tail); to += tail; continue; }
        if (j->size == 2) { *to++ = j->cc == ALWAYS ? 0xEB : (uint8_t)(0x70 | j->cc); *to++ = (uint8_t)far; }
        else if (j->size) {
            if (j->cc == ALWAYS) *to++ = 0xE9; else { *to++ = 0x0F; *to++ = (uint8_t)(0x80 | j->cc); }
            for (unsigned i = 0; i < 4; ++i) *to++ = (uint8_t)(far >> (8 * i));
        }
    }
    for (size_t k = 0; k < a->npieces; ++k) {
        TcIsaX86Span s = a->pieces[k].span;
        s.offset = k ? offset(before, a->pieces[k].from) : 0;               /* the first is the prologue */
        s.length = k ? offset(before, a->pieces[k].to) - s.offset : (uint32_t)prologue;
        if (s.length) out->spans[out->nspans++] = s;
    }
    free(before);
    return true;
}

/* ---- Common pieces ------------------------------------------------------------ */

/* d := d op k, through s1 when k cannot be part of the instruction */
static void op_word(Asm *a, uint8_t code, uint8_t d, uint64_t k) {
    if (imm32(k)) op_const(a, true, code, in(d), (int32_t)k);
    else { mov_imm(a, a->s1, k); op(a, true, code, d, in(a->s1)); }
}
/* s0 := s0 + o, INVALID when that is no word */
static void add_offset(Asm *a, int32_t o) {
    if (o) { op_const(a, true, ADD, in(a->s0), o); jcc(a, o > 0 ? CC_B : CC_AE, L_INVALID); }
}
/* The full check of [s0 + o, s0 + o + width) against region r's frame words;
 * `known` is a lower bound of its length. */
static void bounds(Asm *a, uint8_t region, int32_t o, unsigned width, uint64_t known) {
    op(a, true, SUB, a->s0, at(RDI, AT_BASE(region)));
    add_offset(a, o);
    load(a, 8, a->s1, at(RDI, AT_LEN(region)));
    op_const(a, true, SUB, in(a->s1), (int32_t)width);
    if (width > known) jcc(a, CC_B, L_INVALID);
    op(a, true, CMP, a->s0, in(a->s1));
    jcc(a, CC_A, L_INVALID);
}
static uint8_t condition(TcIsaCmpCond c) {
    static const uint8_t cc[] = {[TISA_CMP_EQ] = CC_E, [TISA_CMP_NE] = CC_NE, [TISA_CMP_ULT] = CC_B,
                                 [TISA_CMP_ULE] = CC_BE, [TISA_CMP_SLT] = CC_L, [TISA_CMP_SLE] = CC_LE};
    return cc[c];
}
/* The condition on x cmp y as one on y cmp x. */
static uint8_t mirrored(uint8_t cc) {
    return cc == CC_B ? CC_A : cc == CC_BE ? CC_AE : cc == CC_L ? CC_G : cc == CC_LE ? CC_GE : cc;
}

/* ---- Liveness ------------------------------------------------------------- */

static uint16_t bit(uint8_t r) { return r < TISA_NUM_VREGS ? (uint16_t)(1u << r) : 0; }
static uint16_t uses(const TcIsaInstr *i) {
    switch (i->op) {
    case TISA_OP_IMM: return 0;
    case TISA_OP_MOV: case TISA_OP_SHIFT: case TISA_OP_EXTRACT: return bit(i->src1);
    case TISA_OP_BIN: case TISA_OP_CMP: return bit(i->src1) | (i->bit_width ? 0 : bit(i->src2));
    case TISA_OP_SELECT: return bit(i->src1) | bit(i->src2) | bit(i->src3);
    case TISA_OP_ADDR: return bit(i->src1) | (i->src2 != 0xFFu ? bit(i->src2) : 0);
    case TISA_OP_LOAD: return i->region_id == TISA_REGION_FRAME ? 0 : bit(i->src1);
    case TISA_OP_STORE: return bit(i->src1) | (i->bit_width ? 0 : bit(i->src2));
    }
    return 0xFFFF;
}
static uint16_t defs(const TcIsaInstr *i) { return i->op == TISA_OP_STORE ? 0 : bit(i->dst); }

static Live *live_slot(LiveMap *m, const TcIsaStmt *s) {
    size_t h = ((uintptr_t)s >> 4) * 0x9E3779B97F4A7C15ull >> 7;
    for (size_t k = 0; k < m->cap; ++k) {
        Live *l = &m->t[(h + k) & (m->cap - 1)];
        if (l->s == s || !l->s) { l->s = s; return l; }
    }
    return NULL;       /* the map has room for every statement */
}
static size_t statements(const TcIsaStmt *s) {
    if (!s) return 0;
    switch (s->kind) {
    case TISA_CTRL_SEQ: return statements(s->u.seq.first) + statements(s->u.seq.second);
    case TISA_CTRL_IF: return 1 + statements(s->u.if_cond.then_branch) + statements(s->u.if_cond.else_branch);
    case TISA_CTRL_COUNT_LOOP: return 1 + statements(s->u.count_loop.body);
    case TISA_CTRL_EARLY_EXIT_LOOP: return 1 + statements(s->u.early_exit_loop.body);
    case TISA_CTRL_FUNDED_LOOP: return 1 + statements(s->u.funded_loop.body) + statements(s->u.funded_loop.pause);
    default: return 1;
    }
}
/* The registers read before written when s runs and then code reading `out`. */
static uint16_t live_in(LiveMap *m, const TcIsaStmt *s, uint16_t out) {
    if (!s) return out;
    if (s->kind == TISA_CTRL_SEQ) return live_in(m, s->u.seq.first, live_in(m, s->u.seq.second, out));
    Live *l = live_slot(m, s);
    l->out |= out;
    switch (s->kind) {
    case TISA_CTRL_INSTR: return (uint16_t)((out & ~defs(&s->u.instr)) | uses(&s->u.instr));
    case TISA_CTRL_IF: {
        uint16_t t = live_in(m, s->u.if_cond.then_branch, out), e = live_in(m, s->u.if_cond.else_branch, out);
        l->then_in |= t; l->else_in |= e;
        return (uint16_t)(t | e | bit(s->u.if_cond.cond_reg));
    }
    case TISA_CTRL_COUNT_LOOP:
    case TISA_CTRL_EARLY_EXIT_LOOP: {
        bool early = s->kind == TISA_CTRL_EARLY_EXIT_LOOP;
        uint8_t x = early ? s->u.early_exit_loop.idx_reg : s->u.count_loop.idx_reg;
        uint8_t n = early ? s->u.early_exit_loop.bound_reg : s->u.count_loop.bound_reg;
        uint16_t k = early ? bit(s->u.early_exit_loop.cont_reg) : 0;
        const TcIsaStmt *body = early ? s->u.early_exit_loop.body : s->u.count_loop.body;
        uint16_t head = (uint16_t)(out | bit(x) | bit(n) | k);
        for (;;) {   /* the head reads what the exit and the next iteration read */
            uint16_t next = (uint16_t)(out | bit(x) | bit(n) | k | live_in(m, body, head));
            if (next == head) break;
            head = next;
        }
        l->then_in |= head;
        return (uint16_t)((head & ~bit(x)) | bit(n) | k);
    }
    case TISA_CTRL_RETURN: return bit(s->u.ret.ret_reg);
    case TISA_CTRL_FUND: return out;
    case TISA_CTRL_FUNDED_LOOP: {
        uint16_t paused = live_in(m, s->u.funded_loop.pause, out), head = paused, outer = m->behind;
        m->behind = out;
        for (;;) {   /* an entry reads what the pause reads and what the body does, whose end is an entry */
            uint16_t next = (uint16_t)(paused | live_in(m, s->u.funded_loop.body, head));
            if (next == head) break;
            head = next;
        }
        m->behind = outer;
        l->then_in |= head;
        return head;
    }
    case TISA_CTRL_LEAVE: return m->behind;
    default: return 0xFFFF;
    }
}

/* The statements in s. An occurrence has the number of the statements in front of
 * it, in the order IF, then, else and loop, body, pause. */
static uint32_t size_of(LiveMap *m, const TcIsaStmt *s) {
    if (!s) return 0;
    if (s->kind == TISA_CTRL_SEQ) return size_of(m, s->u.seq.first) + size_of(m, s->u.seq.second);
    return live_slot(m, s)->size;
}
static void measure(LiveMap *m, const TcIsaStmt *s) {
    if (!s) return;
    const TcIsaStmt *x = NULL, *y = NULL;
    switch (s->kind) {
    case TISA_CTRL_SEQ: measure(m, s->u.seq.first); measure(m, s->u.seq.second); return;
    case TISA_CTRL_IF: x = s->u.if_cond.then_branch; y = s->u.if_cond.else_branch; break;
    case TISA_CTRL_COUNT_LOOP: x = s->u.count_loop.body; break;
    case TISA_CTRL_EARLY_EXIT_LOOP: x = s->u.early_exit_loop.body; break;
    case TISA_CTRL_FUNDED_LOOP: x = s->u.funded_loop.body; y = s->u.funded_loop.pause; break;
    default: break;
    }
    measure(m, x); measure(m, y);
    live_slot(m, s)->size = 1 + size_of(m, x) + size_of(m, y);
}

/* Whether control can come to the end of s (of a loop it is taken to); w gets
 * the registers that s writes. Both are noted. */
static bool ends(LiveMap *m, const TcIsaStmt *s, uint16_t *w) {
    if (!s) return true;
    if (s->kind == TISA_CTRL_INSTR) { *w |= defs(&s->u.instr); return true; }
    if (s->kind == TISA_CTRL_SEQ) { const bool first = ends(m, s->u.seq.first, w); return ends(m, s->u.seq.second, w) && first; }
    uint16_t all = 0, body = 0;
    bool t = true, e = true;
    switch (s->kind) {
    case TISA_CTRL_IF:
        t = ends(m, s->u.if_cond.then_branch, &all);
        e = ends(m, s->u.if_cond.else_branch, &all);
        break;
    case TISA_CTRL_COUNT_LOOP: (void)ends(m, s->u.count_loop.body, &body); all = body | bit(s->u.count_loop.idx_reg); break;
    case TISA_CTRL_EARLY_EXIT_LOOP: (void)ends(m, s->u.early_exit_loop.body, &body); all = body | bit(s->u.early_exit_loop.idx_reg); break;
    case TISA_CTRL_FUNDED_LOOP:
        (void)ends(m, s->u.funded_loop.body, &body);
        all = body;
        (void)ends(m, s->u.funded_loop.pause, &all);
        break;
    case TISA_CTRL_RETURN: case TISA_CTRL_LEAVE: return false;
    default: return true;
    }
    Live *l = live_slot(m, s);
    l->writes = all; l->body_writes = body; l->then_ends = t; l->else_ends = e;
    *w |= all;
    return t || e;
}

/* ---- Statement lists -------------------------------------------------------- */

typedef struct { const TcIsaStmt *s; uint32_t n; } Item;      /* and its occurrence */
typedef struct { Item *at; size_t n, cap; } Items;
/* The statements of s, whose first has occurrence n; returns the one behind it. */
static uint32_t flatten(Asm *a, Items *it, const TcIsaStmt *s, uint32_t n) {
    if (!s) return n;
    if (s->kind == TISA_CTRL_SEQ) return flatten(a, it, s->u.seq.second, flatten(a, it, s->u.seq.first, n));
    it->at = grow(it->at, &it->cap, it->n + 1, sizeof *it->at, &a->failed);
    if (!a->failed) it->at[it->n++] = (Item){s, n};
    return n + live_slot(&a->live, s)->size;
}

/* The bytes, from register d (region r) on, that the loads and stores through d
 * use after item i and before the next side effect or a write of d. */
static uint64_t window_extent(const Items *it, size_t i, uint8_t d, uint8_t r) {
    uint64_t e = 0;
    for (size_t j = i + 1; j < it->n; ++j) {
        const TcIsaStmt *s = it->at[j].s;
        if (s->kind != TISA_CTRL_INSTR) break;
        const TcIsaInstr *x = &s->u.instr;
        if ((x->op == TISA_OP_LOAD || x->op == TISA_OP_STORE) && x->region_id == r && x->src1 == d && x->disp32 >= 0) {
            uint64_t need = (uint64_t)x->disp32 + x->subop;
            if (need > e) e = need;
        }
        bool checked_bin = x->op == TISA_OP_BIN && tisa_bin_checked(x->subop);
        if (x->op == TISA_OP_STORE || checked_bin || x->dst == d) break;
    }
    return e;
}

/* ---- Facts ------------------------------------------------------------------ */

/* In register r's own machine register, or read by nobody. */
static Place here(const Asm *a, uint8_t r) { return (Place){.kind = P_REG, .held = true, .at = at(a->hw[r], 0)}; }
/* Register r gets another value: what a comparison has said of it is over. */
static void compared_no_more(Env *e, uint8_t r) {
    for (uint8_t q = 1; q < TISA_NUM_VREGS; ++q) if (e->reg[q].kind == F_FITS && e->reg[q].before == r) e->reg[q] = (Fact){0};
}
static void forget(const Asm *a, Env *e, uint8_t r) {
    e->reg[r] = (Fact){0};
    e->val[r] = here(a, r);
    e->bits[r] = 64;
    e->zeros[r] = 0;
    e->reach[r] = (Reach){0};
    compared_no_more(e, r);
    for (uint8_t q = 1; q < TISA_NUM_VREGS; ++q)
        if ((e->val[q].kind == P_BITS || e->val[q].kind == P_SREM2 || e->val[q].kind == P_FLAG) && e->val[q].region == r) {
            e->val[q].region = 0;
            e->val[q].bfact = BF_NONE;
        }
}
/* Where two ways meet, both hold the registers that are read behind that place,
 * or know the same constant. */
static void join(const Asm *a, Env *e, const Env *f) {
    if (f->dead) return;
    if (e->dead) { *e = *f; return; }
    for (uint8_t r = 0; r < TISA_NUM_VREGS; ++r) {
        Fact *x = &e->reg[r]; const Fact *y = &f->reg[r];
        if (x->kind != y->kind || x->region != y->region || (x->kind == F_BASE && x->c != y->c) ||
            (x->kind == F_FITS && x->before != y->before)) *x = (Fact){0};
        else if (x->kind == F_FITS) { if (y->room < x->room) x->room = y->room; }
        else if (x->kind == F_ROOM) {
            if (y->room < x->room) x->room = y->room;
            if (y->before < x->before) x->before = y->before;
        }
        Place *p = &e->val[r]; const Place *q = &f->val[r];
        if (p->kind == P_CONST && q->kind == P_CONST && p->k == q->k) p->held = p->held && q->held;
        else *p = here(a, r);
        if (f->bits[r] > e->bits[r]) e->bits[r] = f->bits[r];
        Reach *u = &e->reach[r]; const Reach *v = &f->reach[r];
        if (u->region != v->region) *u = (Reach){0};
        else { if (v->sure < u->sure) u->sure = v->sure; if (v->maybe < u->maybe) u->maybe = v->maybe; }
        e->zeros[r] &= f->zeros[r];
    }
    for (unsigned q = 0; q < TISA_MAX_REGIONS; ++q) if (f->len[q] < e->len[q]) e->len[q] = f->len[q];
}

/* Widths. The value an instruction writes is below 2^bits, by its operands'
 * widths and the normalization its type makes. */
static uint8_t bitlen(uint64_t k) { return k ? (uint8_t)(64 - __builtin_clzll(k)) : 0; }
static uint8_t at_most(unsigned b) { return b < 64 ? (uint8_t)b : 64; }
static uint8_t typed_bits(TcIsaValType t, uint8_t b) {
    if (t == TISA_TYPE_BOOL) return 1;
    if (t == TISA_TYPE_U32Z) return b < 32 ? b : 32;
    if (t == TISA_TYPE_I32S) return b <= 31 ? b : 64;
    if (t == TISA_TYPE_PTR) return 64;
    return b;
}
static uint8_t result_bits(const Env *e, const TcIsaInstr *i) {
    uint8_t x = i->src1 < TISA_NUM_VREGS ? e->bits[i->src1] : 64, y = i->src2 < TISA_NUM_VREGS ? e->bits[i->src2] : 64;
    if (i->op == TISA_OP_BIN && i->bit_width) y = bitlen(i->imm64);
    bool narrow = i->ty == TISA_TYPE_U32Z || i->ty == TISA_TYPE_I32S;
    unsigned n = i->bit_width, b = 64;
    switch (i->op) {
    case TISA_OP_IMM: {
        uint64_t k = i->imm64;
        if (i->ty == TISA_TYPE_U32Z) k = (uint32_t)k;
        else if (i->ty == TISA_TYPE_I32S) k = (uint64_t)(int64_t)(int32_t)(uint32_t)k;
        b = bitlen(k); break;
    }
    case TISA_OP_MOV: b = x; break;
    case TISA_OP_BIN:
        switch (i->subop) {
        case TISA_BIN_ADD: b = at_most((x > y ? x : y) + 1u); break;
        case TISA_BIN_AND: b = x < y ? x : y; break;
        case TISA_BIN_OR: case TISA_BIN_XOR: b = x > y ? x : y; break;
        case TISA_BIN_MULLO: b = at_most((unsigned)x + y); break;
        case TISA_BIN_SREM: b = x; break;    /* that of x, when x is not negative */
        default: b = 64; break;
        }
        break;
    case TISA_OP_SHIFT: {
        unsigned w = narrow && x > 32 ? 32 : x;
        if (i->subop == TISA_SHIFT_SHL) b = at_most(x + n);
        else if (i->subop == TISA_SHIFT_SHRU) b = w > n ? w - n : 0;
        else b = x <= (narrow ? 31u : 63u) ? (x > n ? x - n : 0) : 64;
        break;
    }
    case TISA_OP_EXTRACT: b = n ? n : 64; break;
    case TISA_OP_CMP: b = 1; break;
    case TISA_OP_SELECT: b = x > y ? x : y; break;
    case TISA_OP_LOAD: b = i->region_id == TISA_REGION_FRAME ? 64 : i->subop == 1 ? 8 : i->subop == 4 ? 32 : 64; break;
    default: b = 64; break;
    }
    return typed_bits(i->ty, (uint8_t)b);
}
/* n more words from register x on lie in region r. A machine word x + n wraps only for an x
 * that is no index of any region. */
static void reaches(Env *e, uint8_t x, uint8_t r, uint32_t n, bool sure) {
    Reach *f = &e->reach[x];
    if (f->region != r) *f = (Reach){.region = r};
    if (!sure && (e->bits[x] <= 61 || f->sure)) sure = true;
    if (sure && n > f->sure) f->sure = n;
    if (!sure && n > f->maybe) f->maybe = n;
    if (f->sure && f->maybe > f->sure) f->sure = f->maybe;
}
/* The register and the constant of which the value of y is the sum. A constant below zero is
 * none. The machine register of one that nobody reads any more can have anything in it. */
static bool index_of(const Env *e, uint8_t y, uint8_t *x, uint32_t *k) {
    const Place *p = &e->val[y];
    *x = y; *k = 0;
    if (p->held) return true;
    if (p->kind != P_SUM || p->at.index != NONE || p->at.disp < 0) return false;
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r)
        if (((e->out | e->uses) & bit(r)) && e->val[r].held && e->val[r].at.base == p->at.base) { *x = r; *k = (uint32_t)p->at.disp; return true; }
    return false;
}

static uint64_t result_zeros(const Env *e, const TcIsaInstr *i, uint8_t width) {
    const uint64_t zx = i->src1 < TISA_NUM_VREGS ? e->zeros[i->src1] : 0;
    uint64_t zy = i->src2 < TISA_NUM_VREGS ? e->zeros[i->src2] : 0;
    if (i->op == TISA_OP_BIN && i->bit_width) zy = ~i->imm64;
    uint64_t z = 0;
    switch (i->op) {
    case TISA_OP_IMM: {
        uint64_t k = i->imm64;
        if (i->ty == TISA_TYPE_U32Z) k = (uint32_t)k;
        else if (i->ty == TISA_TYPE_I32S) k = (uint64_t)(int64_t)(int32_t)(uint32_t)k;
        return ~k;
    }
    case TISA_OP_MOV: z = zx; break;
    case TISA_OP_BIN:
        if (i->subop == TISA_BIN_AND) z = zx | zy;
        else if (i->subop == TISA_BIN_OR || i->subop == TISA_BIN_XOR) z = zx & zy;
        break;
    case TISA_OP_SHIFT: {
        const unsigned n = i->bit_width;
        if (i->subop == TISA_SHIFT_SHL && n < 64) z = (zx << n) | (n ? ((UINT64_C(1) << n) - 1u) : 0);
        else if (i->subop == TISA_SHIFT_SHRU && n < 64) z = (zx >> n) | (n ? (~UINT64_C(0) << (64u - n)) : 0);
        break;
    }
    case TISA_OP_SELECT: z = zx & zy; break;
    default: break;
    }
    if (i->ty == TISA_TYPE_U32Z) z |= ~UINT64_C(0) << 32;
    else if (i->ty == TISA_TYPE_I32S) z = (z & (UINT64_C(1) << 31)) ? (z | (~UINT64_C(0) << 32)) : (z & UINT32_MAX);
    if (width == 0) z = ~UINT64_C(0);
    else if (width < 64) z |= ~UINT64_C(0) << width;
    return z;
}
/* 2: the access [p + o, p + o + w) lies in region r by the facts; 1: it does
 * once r's length is at least *need; 0: it needs the full check. */
static int placed(const Env *e, uint8_t p, uint8_t r, int32_t o, unsigned w, uint64_t *need) {
    if (p >= TISA_NUM_VREGS || r >= TISA_MAX_REGIONS) return 0;
    const Fact *f = &e->reg[p];
    if (f->kind == F_NONE || f->region != r) return 0;
    if (f->kind == F_BASE) {
        int64_t lo = f->c + o;
        if (lo < 0) return 0;
        uint64_t hi = (uint64_t)lo + w;
        if (hi <= e->len[r]) return 2;
        if (hi <= INT32_MAX) { *need = hi; return 1; }
        return 0;
    }
    return o >= 0 && (uint64_t)o + w <= f->room ? 2 : 0;
}
static void length_test(Asm *a, Env *e, uint8_t r, uint64_t need) {
    op_const(a, true, CMP, at(RDI, AT_LEN(r)), (int32_t)need);
    jcc(a, CC_B, L_INVALID);
    if (need > e->len[r]) e->len[r] = need;
}

/* ---- Loops: checks decided at entry ------------------------------------------- */

enum { BASE_FRAME = 0xFE, REGION_ANY = 0xFF, MAX_HOISTED = 64, MAX_RANGES = 16 };

typedef struct {        /* the pointer b + k*x + c in a region; b invariant, or BASE_FRAME for q = 0 */
    bool     known;
    uint8_t  region, base;
    uint32_t k;
    int64_t  c;
} Affine;

typedef struct {        /* q + k*x + c' lies in [0, len] for every c' in [lo, hi] */
    uint8_t  region, base;
    uint32_t k;
    int64_t  lo, hi;
} Range;

struct Hoist {
    uint8_t           x;                /* the loop index */
    uint16_t          written;          /* registers the body writes */
    const TcIsaInstr *hoisted[MAX_HOISTED]; unsigned nhoisted;
    unsigned          indexed;          /* of those, accesses whose pointer depends on x */
    Range             ranges[MAX_RANGES];   unsigned nranges;
    uint64_t          fund;             /* FUND units per iteration, at most */
    const TcIsaInstr **kept_at;         /* the region accesses left checked */
    size_t            kept, kept_cap;
    const char       *reason;           /* why the loop has no unchecked copy */
};

static bool fund_hoisted(const Hoist *h) { return h->fund > 0 && h->fund <= UINT32_MAX; }

static bool invariant(const Hoist *h, uint8_t r) {
    return r != TISA_V0 && r != h->x && r < TISA_NUM_VREGS && !(h->written & (1u << r));
}

/* The pointer register p as an affine value in region r, or unknown. */
static Affine pointer(const Hoist *h, const Affine *env, uint8_t p, uint8_t r) {
    Affine none = {0};
    if (p >= TISA_NUM_VREGS) return none;
    if (env[p].known) {
        Affine v = env[p];
        if (v.region == REGION_ANY) v.region = r;
        return v.region == r ? v : none;
    }
    if (invariant(h, p)) return (Affine){.known = true, .region = r, .base = p};
    return none;
}

static bool same_affine(const Affine *u, const Affine *v) {
    return u->known == v->known && (!u->known || (u->region == v->region && u->base == v->base && u->k == v->k && u->c == v->c));
}

static bool among(const TcIsaInstr *const *list, size_t n, const TcIsaInstr *i) {
    while (n) if (list[--n] == i) return true;
    return false;
}
/* A statement may stand in several paths. What is decided at entry is decided
 * for each of them, so an access that is so in one place only stays checked. */
#define TWO_WAYS "an access that depends on its place in the body"

/* Access i stays checked. */
static bool keep(Hoist *h, const TcIsaInstr *i) {
    bool failed = false;
    h->kept_at = grow(h->kept_at, &h->kept_cap, h->kept + 1, sizeof *h->kept_at, &failed);
    if (failed) h->reason = "out of memory";
    else h->kept_at[h->kept++] = i;
    if (among(h->hoisted, h->nhoisted, i)) h->reason = TWO_WAYS;
    return false;
}

/* Records access i as checked at entry, for partial sums v + c' with c' in [lo, hi]. */
static bool hoist_access(Hoist *h, const TcIsaInstr *i, const Affine *v, int64_t lo, int64_t hi) {
    const int64_t far = INT64_C(1) << 40;
    if (!v->known || v->k > 65536 || lo < -far || hi > far || h->nhoisted == MAX_HOISTED) return keep(h, i);
    unsigned k = 0;
    while (k < h->nranges && !(h->ranges[k].region == v->region && h->ranges[k].base == v->base && h->ranges[k].k == v->k)) ++k;
    if (k == h->nranges) {
        if (k == MAX_RANGES) return keep(h, i);
        h->ranges[h->nranges++] = (Range){v->region, v->base, v->k, lo, hi};
    } else {
        if (lo < h->ranges[k].lo) h->ranges[k].lo = lo;
        if (hi > h->ranges[k].hi) h->ranges[k].hi = hi;
    }
    if (among(h->kept_at, h->kept, i)) h->reason = TWO_WAYS;
    h->hoisted[h->nhoisted++] = i;
    h->indexed += v->k > 0;
    return true;
}

static void span3(int64_t a, int64_t b, int64_t c, int64_t *lo, int64_t *hi) {
    *lo = a < b ? a : b; if (c < *lo) *lo = c;
    *hi = a > b ? a : b; if (c > *hi) *hi = c;
}

/* Walks the body in execution order; env holds what this iteration has
 * computed so far (registers the body writes start unknown). */
static void hoist_walk(Hoist *h, const TcIsaStmt *s, Affine *env) {
    if (!s || h->reason) return;
    switch (s->kind) {
    case TISA_CTRL_INSTR: {
        const TcIsaInstr *i = &s->u.instr;
        Affine out = {0};
        int64_t lo, hi;
        switch (i->op) {
        case TISA_OP_ADDR: {
            Affine v = pointer(h, env, i->src1, i->region_id);
            if (v.known && (i->src2 == 0xFFu || i->src2 == h->x)) {
                if (i->src2 != 0xFFu) v.k += 1u << i->scale_lg2;
                span3(v.c, v.c, v.c + i->disp32, &lo, &hi);
                if (hoist_access(h, i, &v, lo, hi)) { out = v; out.c += i->disp32; }
            } else keep(h, i);
            break;
        }
        case TISA_OP_LOAD:
            if (i->region_id == TISA_REGION_FRAME) {
                if (i->ty == TISA_TYPE_PTR && i->disp32 >= 0 && i->disp32 % 16 == 0 && i->disp32 / 16 < 9)
                    out = (Affine){.known = true, .region = (uint8_t)(i->disp32 / 16), .base = BASE_FRAME};
                break;
            }
            /* fall through */
        case TISA_OP_STORE: {
            Affine v = pointer(h, env, i->src1, i->region_id);
            if (v.known) {
                span3(v.c, v.c + i->disp32, v.c + i->disp32 + i->subop, &lo, &hi);
                hoist_access(h, i, &v, lo, hi);
            } else keep(h, i);
            break;
        }
        case TISA_OP_MOV:
            if (i->ty == TISA_TYPE_PTR && i->src1 < TISA_NUM_VREGS) {
                if (env[i->src1].known) out = env[i->src1];
                else if (invariant(h, i->src1)) out = (Affine){.known = true, .region = REGION_ANY, .base = i->src1};
            }
            break;
        default: break;
        }
        if (i->op != TISA_OP_STORE && i->dst < TISA_NUM_VREGS) env[i->dst] = out;
        return;
    }
    case TISA_CTRL_SEQ: hoist_walk(h, s->u.seq.first, env); hoist_walk(h, s->u.seq.second, env); return;
    case TISA_CTRL_IF: {
        Affine other[TISA_NUM_VREGS];
        memcpy(other, env, sizeof other);
        hoist_walk(h, s->u.if_cond.then_branch, env);
        hoist_walk(h, s->u.if_cond.else_branch, other);
        for (unsigned r = 0; r < TISA_NUM_VREGS; ++r) if (!same_affine(&env[r], &other[r])) env[r] = (Affine){0};
        return;
    }
    case TISA_CTRL_COUNT_LOOP:
    case TISA_CTRL_EARLY_EXIT_LOOP:
    case TISA_CTRL_FUNDED_LOOP: h->reason = "a loop in the body"; return;
    case TISA_CTRL_FUND: h->fund += s->u.fund.units; return;
    default: return;
    }
}

static bool is_hoisted(const Asm *a, const TcIsaInstr *i) {
    return a->hoist && among(a->hoist->hoisted, a->hoist->nhoisted, i);
}

/* The entry test, run with 0 < n: jumps to fail (the checked loop, x = 0)
 * unless every entry-decided check passes for every x in [0, n - 1] and the
 * allowance covers F * n. */
static void hoist_test(Asm *a, const Hoist *h, uint8_t n, size_t fail) {
    for (unsigned k = 0; k < h->nranges; ++k) {
        const Range *r = &h->ranges[k];
        if (r->base == BASE_FRAME) op(a, false, XOR, a->s0, in(a->s0));                          /* q = 0 */
        else { mov64(a, a->s0, a->hw[r->base]); op(a, true, SUB, a->s0, at(RDI, AT_BASE(r->region))); }  /* q = b - base */
        if (r->lo < 0) { op_word(a, CMP, a->s0, (uint64_t)-r->lo); jcc(a, CC_B, fail); }
        if (r->k) {                                                              /* q + k * (n - 1) */
            sum(a, a->s1, at(n, -1));
            if (r->k & (r->k - 1)) imul_const(a, true, a->s1, in(a->s1), (int32_t)r->k);
            else if (r->k > 1) shift(a, 4, true, a->s1, (uint8_t)__builtin_ctz(r->k));
            op(a, true, ADD, a->s0, in(a->s1));
            jcc(a, CC_B, fail);
        }
        if (r->hi > 0) { op_word(a, ADD, a->s0, (uint64_t)r->hi); jcc(a, CC_B, fail); }
        else if (r->hi < 0) { op_word(a, SUB, a->s0, (uint64_t)-r->hi); jcc(a, CC_B, fail); }
        op(a, true, CMP, a->s0, at(RDI, AT_LEN(r->region)));                        /* above len */
        jcc(a, CC_A, fail);
    }
    if (fund_hoisted(h)) {                                                       /* allowance below F * n < 2^64 */
        if (h->fund == 1) op(a, true, CMP, a->left, in(n));
        else {
            if (h->fund <= INT32_MAX) imul_const(a, true, a->s0, in(n), (int32_t)h->fund);
            else { mov_imm(a, a->s0, h->fund); imul(a, true, a->s0, in(n)); }
            op(a, true, CMP, a->left, in(a->s0));
        }
        jcc(a, CC_B, fail);
    }
}

/* ---- Places: where values are ------------------------------------------------- */

enum { NOWHERE = 0xFE };                     /* no region: the frame's words never change */

static bool pending(const Env *e, uint8_t r, uint8_t kind) { return !e->val[r].held && e->val[r].kind == kind; }
static bool read_later(const Env *e, uint8_t r) { return e->out & bit(r); }
static bool constant(const Env *e, uint8_t r, uint64_t *k) { *k = e->val[r].k; return e->val[r].kind == P_CONST; }

/* The value would be lost with the content of machine register hw. */
static bool lies_in(const Place *p, uint8_t hw) {
    return !p->held && p->kind != P_CONST && p->kind != P_FLAG && (p->at.base == hw || p->at.index == hw);
}

/* d := d & k. A returned value goes to rax, which can be s1. */
static void mask(Asm *a, uint8_t d, uint64_t k) {
    const uint8_t by = d == a->s1 ? a->s0 : a->s1;
    if (k <= UINT32_MAX) op_const(a, false, AND, in(d), (int32_t)(uint32_t)k);
    else if (imm32(k)) op_const(a, true, AND, in(d), (int32_t)k);
    else { mov_imm(a, by, k); op(a, true, AND, d, in(by)); }
}

static void divide_shift(Asm *a, bool rem, uint8_t d, uint8_t x, uint64_t k, uint64_t m, bool natural, bool exact);

/* The value of register r into machine register hw. The flags stay, but for
 * P_BITS and P_SREM2. */
static void into(Asm *a, const Env *e, uint8_t hw, uint8_t r) {
    const Place *p = &e->val[r];
    if (p->held) { mov64(a, hw, a->hw[r]); return; }
    switch (p->kind) {
    case P_CONST: mov_imm(a, hw, p->k); return;
    case P_SUM: sum(a, hw, p->at); return;
    case P_WORD: load(a, 8, hw, p->at); return;
    case P_BITS: mov64(a, hw, p->at.base); mask(a, hw, p->k); return;
    case P_SREM2: divide_shift(a, true, hw, p->at.base, p->k + 1, p->k + 1, false, false); return;
    case P_FLAG: setcc(a, p->cc, hw); return;
    }
}

static void hold(Asm *a, Env *e, uint8_t r);

/* The invariant: at every point the place of each register, read in the
 * machine's state at that point, gives the value that the register has in
 * t-ISA. Machine register hw (or NONE), the flags, or the words of a region (or
 * NOWHERE) are about to change: every value of the set `needed` that depends on
 * them is written into its own register first, but for that of register `but`.
 * An operand of the present instruction that is not in `needed` stays where it
 * is, for the instruction reads it before it changes anything; the others are
 * read by nobody.
 * This ends: a pending value that refers to the machine register of another
 * pending one was made after it, since `define` writes all that did before; so
 * the calls go to ever newer values. */
static void change(Asm *a, Env *e, uint8_t hw, bool flags, uint8_t region, uint16_t needed, uint8_t but) {
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) {
        const Place *p = &e->val[r];
        if (p->held || r == but) continue;
        if (!((hw != NONE && lies_in(p, hw)) || (flags && p->kind == P_FLAG) || (p->kind == P_WORD && p->region == region))) continue;
        if (needed & bit(r)) hold(a, e, r);
        else if (!(e->uses & bit(r))) e->val[r] = here(a, r);
    }
}
/* Register r's value is in its own machine register. */
static void hold(Asm *a, Env *e, uint8_t r) {
    if (e->val[r].held) return;
    change(a, e, a->hw[r], e->val[r].kind == P_BITS || e->val[r].kind == P_SREM2, NOWHERE, e->out | e->uses, r);
    into(a, e, a->hw[r], r);
    if (e->val[r].kind == P_CONST) { e->val[r].held = true; e->val[r].at = at(a->hw[r], 0); }
    else e->val[r] = here(a, r);
}
static void clear_tracked(Env *e, uint8_t r) {
    for (uint8_t q = 1; q < TISA_NUM_VREGS; ++q)
        if ((e->val[q].kind == P_BITS || e->val[q].kind == P_SREM2 || e->val[q].kind == P_FLAG) && e->val[q].region == r) {
            e->val[q].region = 0;
            e->val[q].bfact = BF_NONE;
        }
}
/* Register d gets a new value: its machine register may be written from now on. */
static void define(Asm *a, Env *e, uint8_t d) {
    clear_tracked(e, d);
    change(a, e, a->hw[d], false, NOWHERE, e->out, d);
}
static void flags_change(Asm *a, Env *e) { change(a, e, NONE, true, NOWHERE, e->out | e->uses, NONE); }
/* The flags are about to get a meaning: masks and deferred remainders, whose
 * writing would end it, are written before. */
static void flags_begin(Asm *a, Env *e) {
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r)
        if (read_later(e, r) && (pending(e, r, P_BITS) || pending(e, r, P_SREM2))) hold(a, e, r);
    flags_change(a, e);
}

/* The registers of the set hold their values, and nothing is known of the
 * others; but those of `same` have the same constant on every way that comes
 * here, and need not hold it. */
static void settle(Asm *a, Env *e, uint16_t set, uint16_t same) {
    e->out = set; e->uses = 0;
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) if (set & ~same & bit(r)) hold(a, e, r);
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) if (!(set & bit(r))) e->val[r] = here(a, r);
}
static bool settled(const Env *e, uint16_t set, uint16_t same) {
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) if ((set & ~same & bit(r)) && !e->val[r].held) return false;
    return true;
}

/* How an instruction reads its operands. The first three make sure of the form,
 * before anything is changed; the others give it. A word in memory and masked
 * bits that are read behind the instruction too are fetched once. */
static bool is_copy(const Place *p) { return !p->held && p->kind == P_SUM && p->at.index == NONE && !p->at.disp; }
static void as_register(Asm *a, Env *e, uint8_t r) { if (!is_copy(&e->val[r])) hold(a, e, r); }
static void as_sum(Asm *a, Env *e, uint8_t r) { if (!pending(e, r, P_SUM)) hold(a, e, r); }
static void as_operand(Asm *a, Env *e, uint8_t r) { if (!pending(e, r, P_WORD) || read_later(e, r)) as_register(a, e, r); }
static void once(Asm *a, Env *e, uint8_t r) {
    if (pending(e, r, P_SREM2) || (read_later(e, r) && (pending(e, r, P_WORD) || pending(e, r, P_BITS)))) hold(a, e, r);
}
static uint8_t reg(const Env *e, uint8_t r) { return e->val[r].at.base; }
static Rm sum_of(const Env *e, uint8_t r) { return e->val[r].at; }
static Rm operand(const Env *e, uint8_t r) { return pending(e, r, P_WORD) ? e->val[r].at : in(reg(e, r)); }

static bool add_const(Rm x, uint64_t k, Rm *m) {
    int64_t disp;
    *m = x;
    if (__builtin_add_overflow((int64_t)x.disp, (int64_t)k, &disp) || disp != (int32_t)disp) return false;
    m->disp = (int32_t)disp;
    return true;
}
/* x + y as one sum, when it has at most a base and one index */
static bool add_sums(Rm x, Rm y, Rm *m) {
    uint8_t base = NONE, index = NONE, scale = 0;
    const struct { uint8_t r, s; } part[4] = {{x.base, 0}, {x.index, x.scale}, {y.base, 0}, {y.index, y.scale}};
    for (unsigned k = 0; k < 4; ++k) {
        if (part[k].r == NONE) continue;
        if (!part[k].s && base == NONE) base = part[k].r;
        else if (index == NONE) { index = part[k].r; scale = part[k].s; }
        else return false;
    }
    if (!add_const(x, (uint64_t)(int64_t)y.disp, m)) return false;
    m->base = base; m->index = index; m->scale = scale;
    return true;
}

static void gives(Env *e, uint8_t d, Place p) { e->val[d] = p; }
static Place constant_place(uint64_t k) { return (Place){.kind = P_CONST, .k = k}; }
static Place sum_place(Rm m) { return (Place){.kind = P_SUM, .at = m}; }
static Place bits_place(uint8_t hw, uint64_t k) { return (Place){.kind = P_BITS, .at = at(hw, 0), .k = k}; }
static Place flag_place(uint8_t cc) { return (Place){.kind = P_FLAG, .cc = cc}; }

/* d := the value of x */
static void copy(Asm *a, Env *e, uint8_t d, uint8_t x) {
    if (d == x) return;
    once(a, e, x);
    define(a, e, d);
    Place p = e->val[x];
    if (p.kind == P_REG) p.kind = P_SUM;
    p.held = false;
    gives(e, d, p);
}

static bool narrow(TcIsaValType t) { return t == TISA_TYPE_U32Z || t == TISA_TYPE_I32S; }

/* ---- Division ------------------------------------------------------------------ */

/* The least p >= 64 with which the high word of x * M, M = 2^p / m rounded up,
 * shifted by p - 64, is x / m rounded down for every signed word x; m is above 2
 * and no power of two. */
static uint8_t reciprocal(uint64_t m, uint64_t *M) {
    const uint64_t top = UINT64_C(1) << 63, most = top - 1 - top % m;
    for (uint8_t p = 64;; ++p) {
        wide two = (wide)1 << p;
        uint64_t rest = m - (uint64_t)(two % m);
        if (two > (wide)most * rest) { *M = (uint64_t)((two + rest) / m); return (uint8_t)(p - 64); }
    }
}

/* d := x quo k or x rem k for a power of two or 0, 1, -1. With t = 2^n - 1 for a
 * negative x and else 0, x + t rounds towards zero. When `exact` holds, the low
 * n bits of x are already known to be 0, so signed quotient is a plain shift. */
static void divide_shift(Asm *a, bool rem, uint8_t d, uint8_t x, uint64_t k, uint64_t m, bool natural, bool exact) {
    if (m <= 1) {
        if (rem && m) mov_imm(a, d, 0);
        else if (!rem && !m) mov_imm(a, d, UINT64_MAX);
        else { mov64(a, d, x); if (!rem && k != 1) op_one(a, 3, d); }
        return;
    }
    const uint8_t n = (uint8_t)__builtin_ctzll(m);
    if (!rem && exact) {
        mov64(a, d, x);
        shift(a, natural ? 5 : 7, true, d, n);
        if ((int64_t)k < 0) op_one(a, 3, d);
        return;
    }
    if (natural) mov64(a, d, x);
    else if (!rem && d != x && m <= INT32_MAX) {     /* x + 2^n - 1, or x when it is not negative */
        sum(a, d, at(x, (int32_t)(m - 1)));
        test(a, true, x, x);
        cmov(a, true, CC_NS, d, in(x));
    }
    else if (!rem && d == x && n > 1 && m <= INT32_MAX) {
        sum(a, a->s0, at(x, (int32_t)(m - 1)));
        test(a, true, x, x);
        cmov(a, true, CC_S, d, in(a->s0));
    }
    else {
        mov64(a, a->s0, x);
        if (n > 1) shift(a, 7, true, a->s0, 63);
        shift(a, 5, true, a->s0, (uint8_t)(64 - n));
        if (d == x) op(a, true, ADD, d, in(a->s0)); else sum(a, d, (Rm){.reg = NONE, .base = x, .index = a->s0});
    }
    if (!rem) { shift(a, natural ? 5 : 7, true, d, n); if ((int64_t)k < 0) op_one(a, 3, d); return; }
    mask(a, d, m - 1);
    if (!natural) op(a, true, SUB, d, in(a->s0));
}

/* Whether machine register hw has a value that is read behind the instruction. */
static bool in_use(const Asm *a, const Env *e, uint8_t hw) {
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) if (a->hw[r] == hw) return read_later(e, r) && e->val[r].held;
    return false;
}

static void divide(Asm *a, Env *e, const TcIsaInstr *i) {
    const bool rem = i->subop == TISA_BIN_SREM, natural = e->bits[i->src1] < 64;      /* natural: x is not negative */
    uint64_t k = i->imm64;
    const bool fixed = i->bit_width != 0 || constant(e, i->src2, &k);
    const uint64_t m = (int64_t)k < 0 ? 0 - k : k;
    const bool shifts_only = fixed && !(m & (m - 1));
    const bool exact = shifts_only && m > 1 && (e->zeros[i->src1] & (m - 1)) == (m - 1);
    if (!fixed) as_register(a, e, i->src2);
    as_register(a, e, i->src1);
    if (!shifts_only) {
        change(a, e, RAX, true, NOWHERE, e->out | e->uses, NONE);
        change(a, e, RDX, true, NOWHERE, e->out | e->uses, NONE);
    }
    flags_change(a, e);
    define(a, e, i->dst);
    const uint8_t d = a->hw[i->dst], y = fixed ? a->s0 : reg(e, i->src2);
    uint8_t x = reg(e, i->src1), got;
    if (shifts_only) { divide_shift(a, rem, d, x, k, m, natural, exact); return; }
    size_t usual = new_label(a), end = new_label(a);
    if (!fixed) {                         /* for y = 0 and y = -1, with s0 = y + 1: x * s0, and -s0 | -x */
        sum(a, a->s0, at(y, 1));
        op_const(a, true, CMP, in(a->s0), 1);
        jcc(a, CC_A, usual);
        if (rem) imul(a, true, a->s0, in(x));
        else { op_one(a, 3, a->s0); mov64(a, a->s1, x); op_one(a, 3, a->s1); op(a, true, OR, a->s0, in(a->s1)); }
        mov64(a, d, a->s0);
        jmp(a, end);
        place(a, usual);
    }
    const bool save_rax = in_use(a, e, RAX), save_rdx = in_use(a, e, RDX);
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r)
        if (e->val[r].held && ((!save_rax && a->hw[r] == RAX) || (!save_rdx && a->hw[r] == RDX))) e->val[r] = here(a, r);
    if (save_rax || y == RAX || (fixed && x == RAX)) mov64(a, a->s0, RAX);
    if (save_rdx || y == RDX || (fixed && x == RDX)) mov64(a, a->s1, RDX);
    if (!fixed) {
        mov64(a, RAX, x);
        put(a, 0x48); put(a, 0x99);                                /* cqo: rdx:rax := rax */
        op_one(a, 7, y == RAX ? a->s0 : y == RDX ? a->s1 : y);
        got = rem ? RDX : RAX;
    } else {
        uint64_t M;
        const uint8_t shifts = reciprocal(m, &M);
        if (x == RAX) x = a->s0; else if (x == RDX) x = a->s1;
        mov_imm(a, RAX, M);
        op_one(a, 5, x);
        if (M >> 63) op(a, true, ADD, RDX, in(x));                  /* M was taken as M - 2^64 */
        if (shifts) shift(a, 7, true, RDX, shifts);
        if (!natural) { mov64(a, RAX, x); shift(a, 7, true, RAX, 63); op(a, true, SUB, RDX, in(RAX)); }
        got = RDX;                                                 /* x quo m */
        if (rem) {
            if (m <= INT32_MAX) imul_const(a, true, RDX, in(RDX), (int32_t)m);
            else { mov_imm(a, RAX, m); imul(a, true, RDX, in(RAX)); }
            got = d == RDX ? RAX : d;
            mov64(a, got, x);
            op(a, true, SUB, got, in(RDX));
        } else if ((int64_t)k < 0) op_one(a, 3, RDX);
    }
    mov64(a, d, got);
    if (save_rax) mov64(a, RAX, a->s0);
    if (save_rdx) mov64(a, RDX, a->s1);
    place(a, end);
}

/* ---- Instructions ---------------------------------------------------------------- */

/* d := x + y or x + c, without the flags; the sum stays pending. */
static void added(Asm *a, Env *e, const TcIsaInstr *i, uint8_t x, uint8_t y, bool fixed, uint64_t c) {
    const uint8_t d = i->dst;
    Rm m;
    as_sum(a, e, x);
    if (!fixed) as_sum(a, e, y);
    if (!(fixed ? add_const(sum_of(e, x), c, &m) : add_sums(sum_of(e, x), sum_of(e, y), &m))) {
        hold(a, e, x);
        if (!fixed) hold(a, e, y);
    }
    define(a, e, d);
    if (!(fixed ? add_const(sum_of(e, x), c, &m) : add_sums(sum_of(e, x), sum_of(e, y), &m))) a->failed = true;
    if (!narrow(i->ty)) { gives(e, d, sum_place(m)); return; }
    encode(a, false, 0x8D, a->hw[d], m);
    if (i->ty == TISA_TYPE_I32S) movsxd(a, a->hw[d], in(a->hw[d]));
    gives(e, d, here(a, d));
}

static const char *binary(Asm *a, Env *e, const TcIsaInstr *i) {
    static const uint8_t code[] = {[TISA_BIN_ADD] = ADD, [TISA_BIN_SUB] = SUB, [TISA_BIN_AND] = AND, [TISA_BIN_OR] = OR,
                                   [TISA_BIN_XOR] = XOR, [TISA_BIN_SADD_CHK] = ADD, [TISA_BIN_SSUB_CHK] = SUB};
    const uint8_t o = i->subop, d = i->dst;
    const bool w = i->ty == TISA_TYPE_U64;                /* else the 32-bit form, which clears the upper half of d */
    const bool checked = tisa_bin_checked(o), product = o == TISA_BIN_MULLO || o == TISA_BIN_SMUL_CHK;
    const bool commutes = o != TISA_BIN_SUB && o != TISA_BIN_SSUB_CHK;
    if (o == TISA_BIN_SDIV || o == TISA_BIN_SREM) {
        if (o == TISA_BIN_SREM && i->ty == TISA_TYPE_U64) {
            uint64_t k = i->imm64;
            const bool fixed = i->bit_width != 0 || constant(e, i->src2, &k);
            const uint64_t m = (int64_t)k < 0 ? 0 - k : k;
            if (fixed && m > 1 && !(m & (m - 1))) {
                const uint8_t src = i->src1;
                const bool natural = e->bits[src] < 64;
                if ((e->zeros[src] & (m - 1)) == (m - 1)) {
                    define(a, e, d);
                    gives(e, d, constant_place(0));
                    return "BIN-DIVIDE";
                }
                as_register(a, e, src);
                define(a, e, d);
                const uint8_t tracked = d == src ? 0 : src;
                gives(e, d, (Place){.kind = natural ? P_BITS : P_SREM2, .region = tracked, .at = at(reg(e, src), 0), .k = m - 1});
                return "BIN-DIVIDE";
            }
        }
        divide(a, e, i);
        if (i->ty == TISA_TYPE_U32Z) mov32(a, a->hw[d], in(a->hw[d]));
        else if (i->ty == TISA_TYPE_I32S) movsxd(a, a->hw[d], in(a->hw[d]));
        gives(e, d, here(a, d));
        return "BIN-DIVIDE";
    }
    uint8_t x = i->src1, y = i->src2;
    uint64_t k = i->imm64;
    bool fixed = i->bit_width || constant(e, y, &k);
    if (!fixed && commutes && constant(e, x, &k)) { x = y; fixed = true; }
    const char *name = fixed ? "BIN-IMM" : "BIN";

    if (o == TISA_BIN_ADD || (o == TISA_BIN_SUB && fixed)) {
        const uint64_t c = o == TISA_BIN_SUB ? 0 - k : k;
        if (!fixed || !w || imm32(c)) { added(a, e, i, x, y, fixed, w ? c : (uint64_t)(int64_t)(int32_t)(uint32_t)c); return name; }
    }
    if (o == TISA_BIN_AND && fixed && i->ty != TISA_TYPE_I32S) {
        if (!w) k = (uint32_t)k;
        const uint8_t b = e->bits[x];
        if (b == 64 ? k == UINT64_MAX : !(~k & ((UINT64_C(1) << b) - 1))) copy(a, e, d, x);
        else {
            as_register(a, e, x);
            define(a, e, d);
            Place p = bits_place(reg(e, x), k);
            p.region = d == x ? 0 : x;
            gives(e, d, p);
        }
        return name;
    }
    if (o == TISA_BIN_XOR && fixed && i->ty == TISA_TYPE_BOOL && pending(e, x, P_FLAG)) {
        define(a, e, d);                                   /* a mask written now ends the flags: x is in its register then */
        if (pending(e, x, P_FLAG)) {
            Place p = e->val[x];
            if (k & 1) { p.cc ^= 1; p.on_true = !p.on_true; }
            if (p.region == d) { p.region = 0; p.bfact = BF_NONE; }
            gives(e, d, p);
            return name;
        }
    }
    const bool small = fixed && (!w || imm32(k));          /* k is part of the instruction */
    if (!fixed && y == d && x != d && commutes) { y = x; x = d; }
    if (product && small) {
        as_operand(a, e, x);
        flags_change(a, e);
        define(a, e, d);
        imul_const(a, w, a->hw[d], operand(e, x), (int32_t)k);
    } else if (!fixed && y == d && x != d) {               /* a difference into its second operand */
        uint64_t c;
        const bool from = constant(e, x, &c) && (!w || imm32(c));
        hold(a, e, d);
        if (checked || !from) as_operand(a, e, x);
        if (lies_in(&e->val[x], a->hw[d])) hold(a, e, x);
        flags_change(a, e);
        define(a, e, d);
        if (checked) { into(a, e, a->s0, x); op(a, w, SUB, a->s0, in(a->hw[d])); mov64(a, a->hw[d], a->s0); }
        else {
            encode(a, w, 0xF7, DIGIT | 3, in(a->hw[d]));
            if (from) op_const(a, w, ADD, in(a->hw[d]), (int32_t)c); else op(a, w, ADD, a->hw[d], operand(e, x));
        }
    } else {                                               /* a->hw[d] := x, and then the other operand */
        const bool exchanged = fixed && !small && commutes && x != d;     /* a->hw[d] := k, and then x */
        const uint8_t second = exchanged ? x : y;
        if (!exchanged) once(a, e, x);
        if (exchanged || !fixed) {
            as_operand(a, e, second);
            if (lies_in(&e->val[second], a->hw[d])) hold(a, e, second);
        }
        flags_change(a, e);
        define(a, e, d);
        if (exchanged) mov_imm(a, a->hw[d], k);
        else { if (fixed && !small) mov_imm(a, a->s0, k); into(a, e, a->hw[d], x); }
        const Rm other = exchanged || !fixed ? operand(e, second) : in(a->s0);
        if (small) op_const(a, w, code[o], in(a->hw[d]), (int32_t)k);
        else if (product) imul(a, w, a->hw[d], other);
        else op(a, w, code[o], a->hw[d], other);
    }
    if (checked) jcc(a, CC_O, L_OVERFLOW);
    if (i->ty == TISA_TYPE_I32S) movsxd(a, a->hw[d], in(a->hw[d]));
    gives(e, d, here(a, d));
    return name;
}

/* c := whether bits k of machine register hw are all 0 (CC_E) or not (CC_NE):
 * the condition that then holds. */
static uint8_t test_bits(Asm *a, uint8_t cc, uint8_t hw, uint64_t k) {
    if (k <= UINT8_MAX) { encode(a, false, 0xF6, DIGIT, in(hw)); put(a, (uint8_t)k); }
    else if (k <= UINT32_MAX || imm32(k)) { encode(a, k > UINT32_MAX, 0xF7, DIGIT | 0, in(hw)); put32(a, (uint32_t)k); }
    else if (k & (k - 1)) { mov_imm(a, a->s0, k); test(a, true, hw, a->s0); }
    else {                                      /* one bit: bt puts it into the carry flag */
        encode(a, true, 0x0FBA, DIGIT | 4, in(hw)); put(a, (uint8_t)__builtin_ctzll(k));
        return cc == CC_E ? CC_AE : CC_B;
    }
    return cc;
}

/* c := x compared with y: a condition of the flags. */
static const char *compared(Asm *a, Env *e, const TcIsaInstr *i) {
    const uint8_t d = i->dst;
    const bool w = !narrow(i->ty);
    uint8_t x = i->src1, y = i->src2, cc = condition((TcIsaCmpCond)i->subop);
    uint64_t k = i->imm64;
    bool fixed = i->bit_width || constant(e, y, &k);
    if (!fixed && constant(e, x, &k)) { x = y; fixed = true; cc = mirrored(cc); }
    if (!w) k = (uint64_t)(int64_t)(int32_t)(uint32_t)k;
    const bool equality = cc == CC_E || cc == CC_NE;
    if (fixed && equality && k <= 1 && pending(e, x, P_FLAG)) {          /* a Bool or its opposite */
        const uint8_t opposite = (uint8_t)((k == 0) ^ (cc == CC_NE));
        define(a, e, d);                                                 /* as for XOR */
        if (pending(e, x, P_FLAG)) {
            Place p = e->val[x];
            p.cc ^= opposite;
            if (opposite) p.on_true = !p.on_true;
            if (p.region == d) { p.region = 0; p.bfact = BF_NONE; }
            gives(e, d, p);
            return "CMP";
        }
    }
    if (fixed && equality && !k && w && pending(e, x, P_SREM2) && !read_later(e, x)) {
        define(a, e, d);
        flags_begin(a, e);
        if (pending(e, x, P_SREM2) && !read_later(e, x)) {
            const uint8_t src = e->val[x].region;
            const uint64_t bits = e->val[x].k;
            Place f = flag_place(test_bits(a, cc, e->val[x].at.base, bits));
            if (src && src != d) { f.region = src; f.bfact = BF_ZERO_BITS; f.on_true = cc == CC_E; f.k = bits; }
            gives(e, d, f);
            return "TEST";
        }
    }
    if (fixed && equality && !k && pending(e, x, P_BITS)) {
        if (!read_later(e, x)) {
            define(a, e, d);
            flags_begin(a, e);
        } else if (w || e->val[x].k <= UINT32_MAX) {                     /* the AND of x sets the flags */
            e->out &= (uint16_t)~bit(x);
            flags_begin(a, e);
            e->out |= bit(x);
            define(a, e, d);
            if (pending(e, x, P_BITS)) {
                const uint8_t src = e->val[x].region;
                const uint64_t bits = w ? e->val[x].k : (uint32_t)e->val[x].k;
                hold(a, e, x);
                Place f = flag_place(cc);
                if (src && src != d) { f.region = src; f.bfact = BF_ZERO_BITS; f.on_true = cc == CC_E; f.k = bits; }
                gives(e, d, f);
                return "TEST";
            }
        }
        if (pending(e, x, P_BITS) && !read_later(e, x)) {
            const uint8_t src = e->val[x].region;
            const uint64_t bits = w ? e->val[x].k : (uint32_t)e->val[x].k;
            Place f = flag_place(test_bits(a, cc, e->val[x].at.base, bits));
            if (src && src != d) { f.region = src; f.bfact = BF_ZERO_BITS; f.on_true = cc == CC_E; f.k = bits; }
            gives(e, d, f);
            return "TEST";
        }
    }
    const uint8_t rem_src = (fixed && equality && !k && w && (pending(e, x, P_SREM2) || pending(e, x, P_BITS))) ? e->val[x].region : 0;
    const uint64_t rem_mask = rem_src ? e->val[x].k : 0;
    as_operand(a, e, x);
    if (!fixed) { if (pending(e, x, P_WORD)) as_register(a, e, y); else as_operand(a, e, y); }
    define(a, e, d);
    flags_begin(a, e);
    const Rm m = operand(e, x);
    if (!fixed) {
        const Rm n = operand(e, y);
        if (n.reg != NONE) encode(a, w, 0x39, n.reg, m); else op(a, w, CMP, m.reg, n);
    }
    else if (!imm32(k)) { mov_imm(a, a->s0, k); encode(a, w, 0x39, a->s0, m); }
    else if (!k && m.reg != NONE) encode(a, w, 0x85, m.reg, m);
    else op_const(a, w, CMP, m, (int32_t)k);
    Place f = flag_place(cc);
    if (fixed && equality && w && d != x) {
        if (rem_src && rem_src != d) { f.region = rem_src; f.bfact = BF_ZERO_BITS; f.on_true = cc == CC_E; f.k = rem_mask; }
        else { f.region = x; f.bfact = BF_EQ_CONST; f.on_true = cc == CC_E; f.k = k; }
    }
    gives(e, d, f);
    return "CMP";
}

/* d := c ? x : y */
static const char *selected(Asm *a, Env *e, const TcIsaInstr *i) {
    const uint8_t d = i->dst, c = i->src3;
    uint8_t x = i->src1, y = i->src2;
    uint64_t k, kx, ky;
    if (constant(e, c, &k) && !narrow(i->ty)) { copy(a, e, d, k ? x : y); return "SELECT"; }
    const bool bools = constant(e, x, &kx) && constant(e, y, &ky) && kx <= 1 && ky <= 1 && kx != ky;
    const bool swap = d == x && d != y;                 /* d has x already: then y is moved over it when c is 0 */
    if (swap) { const uint8_t t = x; x = y; y = t; }
    if (!bools) {
        if (pending(e, y, P_BITS) || pending(e, y, P_SREM2)) hold(a, e, y);       /* before the flags are read, as x */
        once(a, e, y);
        as_operand(a, e, x);
        if (lies_in(&e->val[x], a->hw[d])) hold(a, e, x);
    }
    uint8_t cc = CC_NE;
    if (!pending(e, c, P_FLAG)) { as_register(a, e, c); flags_begin(a, e); }
    define(a, e, d);
    if (pending(e, c, P_FLAG)) cc = e->val[c].cc; else test(a, false, reg(e, c), reg(e, c));
    if (bools) {
        if (pending(e, c, P_FLAG)) {
            Place p = e->val[c];
            if (!kx) { p.cc ^= 1; p.on_true = !p.on_true; }
            if (p.region == d) { p.region = 0; p.bfact = BF_NONE; }
            gives(e, d, p);
        } else {
            gives(e, d, flag_place((uint8_t)(kx ? cc : cc ^ 1)));
        }
        return "SELECT";
    }
    into(a, e, a->hw[d], y);
    cmov(a, i->ty != TISA_TYPE_U32Z, swap ? cc ^ 1 : cc, a->hw[d], operand(e, x));    /* the 32-bit form clears the upper half in both cases */
    if (i->ty == TISA_TYPE_I32S) movsxd(a, a->hw[d], in(a->hw[d]));
    gives(e, d, here(a, d));
    return "SELECT";
}

/* How many whole words a region has, computed once at the entry when an access asks for it. It
 * stands below the stack pointer: the image calls nothing, and the 128 bytes there are its own. */
#define WORDS(r) at(RSP, -8 * ((int32_t)(r) + 1))

/* d := the length of region r shifted by 3: the number of its words, which is kept */
static bool counts_words(Asm *a, Env *e, const TcIsaInstr *i, Fact *fact) {
    const Fact f = e->reg[i->src1];
    if (f.kind != F_BYTES || i->subop != TISA_SHIFT_SHRU || i->bit_width != 3 || narrow(i->ty)) return false;
    a->counted |= (uint16_t)bit(f.region);
    define(a, e, i->dst);
    gives(e, i->dst, (Place){.kind = P_WORD, .region = NONE, .at = WORDS(f.region)});
    *fact = (Fact){.kind = F_WORDS, .region = f.region};
    return true;
}
/* What it means when the comparison i holds: that so many words fit from a register on. Asked
 * before its operands are moved. */
static Fact fits(const Env *e, const TcIsaInstr *i) {
    uint8_t x;
    uint32_t k;
    const bool less = i->subop == TISA_CMP_ULT || i->subop == TISA_CMP_SLT;     /* for small numbers the sign changes nothing */
    if ((!less && i->subop != TISA_CMP_ULE && i->subop != TISA_CMP_SLE) || i->bit_width || narrow(i->ty)) return (Fact){0};
    if (e->reg[i->src2].kind != F_WORDS || !index_of(e, i->src1, &x, &k) || k >= INT32_MAX / 8 - 1) return (Fact){0};
    return (Fact){.kind = F_FITS, .region = e->reg[i->src2].region, .before = x, .room = k + less};
}

/* d := x + (y << s) + disp, a pointer into region r: e = x + (y << s) lies in
 * the region, e <= stop, and so does e + disp. When disp < 0, this proves
 * [d, d + (-disp)) <= stop. */
static const char *address(Asm *a, Env *e, const Items *it, size_t k, Fact *fact) {
    const TcIsaInstr *i = &it->at[k].s->u.instr;
    const uint8_t r = i->region_id, d = i->dst, x = i->src1, y = i->src2, s = i->scale_lg2;
    const Fact f = e->reg[x];
    const bool based = f.kind == F_BASE && f.region == r && r < TISA_MAX_REGIONS;
    const bool roomy = f.kind == F_ROOM && f.region == r;
    bool indexed = y != 0xFFu;
    const int64_t disp = i->disp32;
    int64_t off = 0;                          /* a constant index, scaled */
    uint64_t c;
    uint8_t z = 0;
    uint32_t steps = 0;                       /* the index is register z plus so many */
    const bool words = indexed && s == 3 && based && f.c == 0 && disp >= 0 && !(disp & 7) && index_of(e, y, &z, &steps) && steps < INT32_MAX / 8;
    const Place at_y = indexed ? e->val[y] : (Place){0};
    if (indexed && s == 3 && based && f.c == 0 && disp >= 0 && !(disp & 7) && !is_hoisted(a, i) &&
        (at_y.held || (at_y.kind == P_SUM && at_y.at.index == NONE && at_y.at.disp >= 0 && at_y.at.disp < INT32_MAX / 8))) {
        uint64_t sure = e->reach[y].region == r ? e->reach[y].sure : 0;           /* of the index itself, or of what it was made of */
        if (words && e->reach[z].region == r && e->reach[z].sure > steps && e->reach[z].sure - steps > sure) sure = e->reach[z].sure - steps;
        if (sure > (uint64_t)disp / 8) {
            const uint64_t k = at_y.held ? 0 : (uint64_t)at_y.at.disp;
            Rm m, at_word = {.reg = NONE, .base = NONE, .index = at_y.at.base, .scale = 3};
            as_sum(a, e, x);
            if (sum_of(e, x).index == NONE && add_const(sum_of(e, x), 8u * k + (uint64_t)disp, &m) && add_sums(m, at_word, &m)) {
                define(a, e, d);
                *fact = (Fact){.kind = F_ROOM, .region = r, .room = 8u * sure - (uint64_t)disp};
                gives(e, d, sum_place(m));
                return "ADDR-WORD";
            }
        }
    }
    if (indexed && based && constant(e, y, &c) && c <= (uint64_t)INT32_MAX >> s &&
        f.c + (int64_t)(c << s) <= INT32_MAX && f.c + (int64_t)(c << s) + disp >= 0 && f.c + (int64_t)(c << s) + disp <= INT32_MAX) {
        off = (int64_t)(c << s);
        indexed = false;
    }
    as_sum(a, e, x);
    if (indexed) as_register(a, e, y);
    const uint64_t back = disp < 0 ? (uint64_t)-disp : 0u;
    const char *name = "ADDR-DIRECT";
    if (is_hoisted(a, i)) {                                        /* decided at loop entry */
        if (back) *fact = (Fact){.kind = F_ROOM, .region = r, .room = back};
    } else if (based && !indexed && f.c + off + disp >= 0 && f.c + off + disp <= INT32_MAX) {
        const int64_t q = f.c + off + disp, most = off > 0 && disp < 0 ? f.c + off : q;    /* valid iff most <= len */
        if ((uint64_t)most > e->len[r]) { flags_change(a, e); length_test(a, e, r, (uint64_t)most); name = "ADDR-TEST"; }
        *fact = (Fact){.kind = F_BASE, .region = r, .c = q};
    } else if (roomy && !indexed && disp >= 0 && (uint64_t)disp <= f.room) {
        *fact = (Fact){.kind = F_ROOM, .region = r, .before = f.before + (uint64_t)disp, .room = f.room - (uint64_t)disp};
    } else if (roomy && !indexed && back && back <= f.before) {
        *fact = (Fact){.kind = F_ROOM, .region = r, .before = f.before - back, .room = f.room + back};
    } else {
        flags_change(a, e);
        const uint64_t ext = window_extent(it, k, d, r);
        int64_t most = f.c + disp + (int64_t)ext;
        if (most < f.c) most = f.c;
        if (based && indexed && f.c + disp >= 0 && ext <= INT32_MAX && most <= INT32_MAX) {
            /* checked with the extent that its accesses use: valid iff (y << s) + K <= len
               in whole numbers, K = max(c, c + disp + extent) */
            const uint8_t index = reg(e, y);
            uint8_t end = a->s1;
            uint8_t beyond = CC_A;
            if (s == 3 && most > 0 && !(most & 7) && (most == 8 || (e->bits[y] <= 62 && e->bits[y] + s > 62))) {
                /* in words: y + K / 8 <= len / 8, and y < len / 8 for a single one */
                a->counted |= (uint16_t)bit(r);
                if (most == 8) { end = index; beyond = CC_AE; }
                else sum(a, a->s1, at(index, (int32_t)(most >> 3)));
                op(a, true, CMP, end, WORDS(r));
            } else if (e->bits[y] + s <= 62) {                            /* (y << s) + K is a word */
                if (s) sum(a, a->s1, (Rm){.reg = NONE, .base = NONE, .index = index, .scale = s, .disp = (int32_t)most});
                else if (most) sum(a, a->s1, at(index, (int32_t)most));
                else end = index;
                op(a, true, CMP, end, at(RDI, AT_LEN(r)));
            } else {                                               /* y <= (len - K) >> s */
                load(a, 8, a->s1, at(RDI, AT_LEN(r)));
                if (most) op_const(a, true, SUB, in(a->s1), (int32_t)most);
                if ((uint64_t)most > e->len[r]) jcc(a, CC_B, L_INVALID);
                if (s) shift(a, 5, true, a->s1, s);
                op(a, true, CMP, index, in(a->s1));
            }
            jcc(a, beyond, L_INVALID);
            if ((uint64_t)most > e->len[r]) e->len[r] = (uint64_t)most;
            if (words && most > 0 && !(most & 7)) {
                /* z + steps + most / 8 <= the words; with steps, z may have wrapped */
                reaches(e, z, r, steps + (uint32_t)(most / 8), !steps);
            }
            *fact = (Fact){.kind = F_ROOM, .region = r, .before = (uint64_t)(f.c + disp), .room = back > ext ? back : ext};
            name = "ADDR-INDEX";
        } else {                                                   /* the full check, with s0 = x - base */
            into(a, e, a->s0, x);
            op(a, true, SUB, a->s0, at(RDI, AT_BASE(r)));
            if (indexed) {                                         /* y <= (len - s0) >> s */
                load(a, 8, a->s1, at(RDI, AT_LEN(r)));
                op(a, true, SUB, a->s1, in(a->s0));
                if (s) shift(a, 5, true, a->s1, s);
                op(a, true, CMP, reg(e, y), in(a->s1));
                jcc(a, CC_A, L_INVALID);
                if (disp) sum(a, a->s0, (Rm){.reg = NONE, .base = a->s0, .index = reg(e, y), .scale = s});
            }
            if (disp) {
                add_offset(a, i->disp32);
                if (disp > 0) { op(a, true, CMP, a->s0, at(RDI, AT_LEN(r))); jcc(a, CC_A, L_INVALID); }
            }
            if (back) *fact = (Fact){.kind = F_ROOM, .region = r, .room = back};
            name = "ADDR";
        }
    }
    /* the address itself is a sum of machine registers */
    Rm m, index = {.reg = NONE, .base = NONE, .index = NONE};
    for (unsigned round = 0;; ++round) {
        if (indexed) { index.index = reg(e, y); index.scale = s; }
        if (add_const(sum_of(e, x), (uint64_t)(disp + off), &m) && add_sums(m, index, &m)) { if (round) break; }
        else if (round) { a->failed = true; break; }
        else hold(a, e, x);
        define(a, e, d);                      /* after which x or y may be elsewhere */
    }
    gives(e, d, sum_place(m));
    return name;
}

/* The check of the access of i, in its place; the pointer is a sum to which the
 * displacement can be added. */
static const char *checked_access(Asm *a, Env *e, const TcIsaInstr *i, const char *const names[3]) {
    uint64_t need = 0;
    as_sum(a, e, i->src1);
    const int how = is_hoisted(a, i) ? 2 : placed(e, i->src1, i->region_id, i->disp32, i->subop, &need);
    if (how != 2) flags_change(a, e);
    if (how == 1) length_test(a, e, i->region_id, need);
    else if (how == 0) { into(a, e, a->s0, i->src1); bounds(a, i->region_id, i->disp32, i->subop, e->len[i->region_id]); }
    Rm m;
    if (!add_const(sum_of(e, i->src1), (uint64_t)(int64_t)i->disp32, &m)) hold(a, e, i->src1);
    return names[how];
}
static Rm accessed(const Env *e, const TcIsaInstr *i) {
    Rm m;
    add_const(sum_of(e, i->src1), (uint64_t)(int64_t)i->disp32, &m);
    return m;
}

static const char *loaded(Asm *a, Env *e, const TcIsaInstr *i, bool wanted, Fact *fact) {
    static const char *const names[] = {"LOAD", "LOAD-TEST", "LOAD-DIRECT"};
    const uint8_t d = i->dst;
    const bool frame = i->region_id == TISA_REGION_FRAME, used = frame && i->disp32 == AT_USED;
    const bool truth = i->ty == TISA_TYPE_BOOL;            /* INVALID unless it is 0 or 1 */
    const char *name = frame ? "LOAD-FRAME" : checked_access(a, e, i, names);
    if (frame && i->ty == TISA_TYPE_PTR && i->disp32 >= 0 && i->disp32 % 16 == 0 && (unsigned)(i->disp32 / 16) < a->prog->nregions)
        *fact = (Fact){.kind = F_BASE, .region = (uint8_t)(i->disp32 / 16), .c = 0};
    if (frame && i->ty == TISA_TYPE_U64 && i->disp32 >= 0 && i->disp32 % 16 == 8 && (unsigned)(i->disp32 / 16) < a->prog->nregions)
        *fact = (Fact){.kind = F_BYTES, .region = (uint8_t)(i->disp32 / 16)};
    if (!wanted && !truth) return name;                    /* only the check was asked for */
    if (fact->kind == F_BASE && a->base_in[fact->region] != NONE) {
        a->based |= (uint16_t)bit(fact->region);
        define(a, e, d);
        gives(e, d, sum_place(at(a->base_in[fact->region], 0)));
        return name;
    }
    if (truth || used) flags_change(a, e);
    define(a, e, d);
    const Rm m = frame ? at(RDI, i->disp32) : accessed(e, i);
    const unsigned width = frame ? 8 : i->subop;
    if (!used && !truth && width == 8 && !narrow(i->ty)) {
        gives(e, d, (Place){.kind = P_WORD, .region = frame ? NONE : i->region_id, .at = m});
        return name;
    }
    if (used) { load(a, 8, a->hw[d], at(RDI, AT_BUDGET)); op(a, true, SUB, a->hw[d], in(a->left)); }
    else if (width != 1 && i->ty == TISA_TYPE_I32S) movsxd(a, a->hw[d], m);
    else load(a, width == 8 && i->ty == TISA_TYPE_U32Z ? 4 : width, a->hw[d], m);
    if (truth) { op_const(a, true, CMP, in(a->hw[d]), 1); jcc(a, CC_A, L_INVALID); }
    if (used && i->ty == TISA_TYPE_U32Z) mov32(a, a->hw[d], in(a->hw[d]));
    if (used && i->ty == TISA_TYPE_I32S) movsxd(a, a->hw[d], in(a->hw[d]));
    gives(e, d, here(a, d));
    return name;
}

static const char *stored(Asm *a, Env *e, const TcIsaInstr *i) {
    static const char *const names[] = {"STORE", "STORE-TEST", "STORE-DIRECT"};
    uint64_t k = i->imm64;
    const bool fixed = i->bit_width || constant(e, i->src2, &k);
    if (!fixed) as_register(a, e, i->src2);
    const char *name = checked_access(a, e, i, names);
    change(a, e, NONE, false, i->region_id, e->out | e->uses, NONE);      /* words of the region that are still to be read */
    const Rm m = accessed(e, i);
    if (fixed && (i->subop < 8 || imm32(k))) { store_const(a, i->subop, m, (uint32_t)k); return name; }
    if (fixed) mov_imm(a, a->s0, k);
    store(a, i->subop, fixed ? a->s0 : reg(e, i->src2), m);
    return name;
}

static const char *shifted(Asm *a, Env *e, const TcIsaInstr *i) {
    static const uint8_t digit[] = {[TISA_SHIFT_SHL] = 4, [TISA_SHIFT_SHRU] = 5, [TISA_SHIFT_SHRS] = 7};
    const uint8_t d = i->dst, x = i->src1, n = i->bit_width;
    const bool w = !narrow(i->ty);
    if (w && !n) { copy(a, e, d, x); return "SHIFT"; }
    if (w && i->subop == TISA_SHIFT_SHL && n <= 3) {           /* x * 2^n is a sum */
        as_register(a, e, x);
        define(a, e, d);
        gives(e, d, sum_place((Rm){.reg = NONE, .base = NONE, .index = reg(e, x), .scale = n}));
        return "SHIFT";
    }
    once(a, e, x);
    flags_change(a, e);
    define(a, e, d);
    into(a, e, a->hw[d], x);
    if (n) shift(a, digit[i->subop], w, a->hw[d], n);
    if (i->ty == TISA_TYPE_I32S) movsxd(a, a->hw[d], in(a->hw[d]));
    else if (!n) mov32(a, a->hw[d], in(a->hw[d]));
    gives(e, d, here(a, d));
    return "SHIFT";
}

/* d := the w bits of x from bit `low` on */
static const char *extracted(Asm *a, Env *e, const TcIsaInstr *i) {
    const uint8_t d = i->dst, x = i->src1, low = i->scale_lg2, w = i->bit_width;
    const bool cut = (i->ty == TISA_TYPE_U32Z && w > 32) || (i->ty == TISA_TYPE_I32S && w > 31);
    const char *name = "EXTRACT";
    if (!cut && low == 0 && e->bits[x] <= w) { copy(a, e, d, x); return name; }
    if (low == 0 && (w == 8 || w == 32)) {                     /* a move of part of x */
        as_operand(a, e, x);
        define(a, e, d);
        if (cut) movsxd(a, a->hw[d], operand(e, x)); else load(a, w / 8, a->hw[d], operand(e, x));
        gives(e, d, here(a, d));
        return name;
    }
    if (low == 0 && w <= 31) {
        as_register(a, e, x);
        define(a, e, d);
        gives(e, d, bits_place(reg(e, x), (UINT64_C(1) << w) - 1));
        return name;
    }
    once(a, e, x);
    flags_change(a, e);
    define(a, e, d);
    into(a, e, a->hw[d], x);
    if (low) shift(a, 5, true, a->hw[d], low);
    gives(e, d, here(a, d));
    if (low + w < 64 && w <= 31) { gives(e, d, bits_place(a->hw[d], (UINT64_C(1) << w) - 1)); return name; }
    if (low + w < 64 && w == 32) mov32(a, a->hw[d], in(a->hw[d]));
    else if (low + w < 64) { shift(a, 4, true, a->hw[d], (uint8_t)(64 - w)); shift(a, 5, true, a->hw[d], (uint8_t)(64 - w)); }
    if (cut && i->ty == TISA_TYPE_I32S) movsxd(a, a->hw[d], in(a->hw[d]));
    else if (cut) mov32(a, a->hw[d], in(a->hw[d]));
    return name;
}

static const char *moved(Asm *a, Env *e, const TcIsaInstr *i, Fact *fact) {
    const uint8_t d = i->dst, x = i->src1, b = e->bits[x];
    uint64_t k;
    if (!narrow(i->ty)) *fact = e->reg[x];
    if (!narrow(i->ty) || b <= (i->ty == TISA_TYPE_U32Z ? 32 : 31)) copy(a, e, d, x);
    else if (constant(e, x, &k)) {
        define(a, e, d);
        gives(e, d, constant_place(i->ty == TISA_TYPE_U32Z ? (uint32_t)k : (uint64_t)(int64_t)(int32_t)(uint32_t)k));
    } else {
        as_operand(a, e, x);
        define(a, e, d);
        if (i->ty == TISA_TYPE_U32Z) mov32(a, a->hw[d], operand(e, x)); else movsxd(a, a->hw[d], operand(e, x));
        gives(e, d, here(a, d));
    }
    return "MOV";
}

static const char *instruction(Asm *a, Env *e, const Items *it, size_t k) {
    const TcIsaInstr *i = &it->at[k].s->u.instr;
    const uint16_t out = live_slot(&a->live, it->at[k].s)->out;
    const bool writes = i->op != TISA_OP_STORE, wanted = out & defs(i);
    e->out = out & (uint16_t)~defs(i);            /* those whose present values are read behind i */
    e->uses = uses(i);
    Fact fact = {0};
    Reach reach = {0};
    const uint8_t width = writes ? result_bits(e, i) : 64;
    if (i->op == TISA_OP_MOV && !narrow(i->ty)) reach = e->reach[i->src1];
    if (i->op == TISA_OP_BIN && i->subop == TISA_BIN_ADD && i->bit_width && !narrow(i->ty) && i->imm64 < e->reach[i->src1].sure) {
        reach = e->reach[i->src1];
        reach.sure -= (uint32_t)i->imm64;
        reach.maybe = 0;
    }
    if (i->op == TISA_OP_CMP) fact = fits(e, i);
    const uint64_t zero_mask = writes ? result_zeros(e, i, width) : 0;
    const char *name = "?";
    /* a value that nobody reads is not computed; checks and stores are made in any case */
    const bool acts = i->op == TISA_OP_STORE || i->op == TISA_OP_LOAD || i->op == TISA_OP_ADDR ||
                      (i->op == TISA_OP_BIN && tisa_bin_checked(i->subop));
    if (acts || wanted) switch (i->op) {
    case TISA_OP_IMM: {
        uint64_t c = i->imm64, known;
        if (i->ty == TISA_TYPE_U32Z) c = (uint32_t)c;
        else if (i->ty == TISA_TYPE_I32S) c = (uint64_t)(int64_t)(int32_t)(uint32_t)c;
        if (!(constant(e, i->dst, &known) && known == c)) { define(a, e, i->dst); gives(e, i->dst, constant_place(c)); }
        name = "IMM"; break;
    }
    case TISA_OP_MOV: name = moved(a, e, i, &fact); break;
    case TISA_OP_BIN: name = binary(a, e, i); break;
    case TISA_OP_SHIFT: name = counts_words(a, e, i, &fact) ? "SIZE" : shifted(a, e, i); break;
    case TISA_OP_EXTRACT: name = extracted(a, e, i); break;
    case TISA_OP_CMP: name = compared(a, e, i); break;
    case TISA_OP_SELECT: name = selected(a, e, i); break;
    case TISA_OP_ADDR: name = address(a, e, it, k, &fact); break;
    case TISA_OP_LOAD: name = loaded(a, e, i, wanted, &fact); break;
    case TISA_OP_STORE: name = stored(a, e, i); break;
    }
    if (writes) {
        compared_no_more(e, i->dst);
        e->reg[i->dst] = fact.kind == F_FITS && fact.before == i->dst ? (Fact){0} : fact;
        e->reach[i->dst] = reach;
        e->bits[i->dst] = width;
        e->zeros[i->dst] = zero_mask;
        if (e->val[i->dst].kind == P_CONST) {
            e->bits[i->dst] = bitlen(e->val[i->dst].k);
            e->zeros[i->dst] = ~e->val[i->dst].k;
        }
        clear_tracked(e, i->dst);
    }
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r)
        if (!(out & bit(r)) && !(e->val[r].held && e->val[r].kind == P_CONST)) e->val[r] = here(a, r);
    return name;
}

/* ---- Statements ---------------------------------------------------------------- */

static void block(Asm *a, Env *e, const TcIsaStmt *s, uint32_t n);

/* The registers that a statement writing w leaves with the constants they have. */
static uint16_t constants(const Env *e, uint16_t w) {
    uint16_t same = 0;
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) if (!(w & bit(r)) && e->val[r].kind == P_CONST) same |= bit(r);
    return same;
}
/* What holds at every entry of a loop that writes w: the registers read there
 * hold their values, but for constants that an instruction can contain. Returns
 * those with the same constant at every entry. */
static uint16_t every_entry(Asm *a, Env *e, uint16_t head, uint16_t w) {
    e->out = head; e->uses = 0;
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r)
        if ((head & bit(r)) && pending(e, r, P_CONST) && !imm32(e->val[r].k)) hold(a, e, r);
    const uint16_t same = constants(e, w);
    settle(a, e, head, same);
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) if (w & bit(r)) forget(a, e, r);
    return same;
}

/* s, which never comes to its end, is to be emitted out of the way. */
static void later(Asm *a, const TcIsaStmt *s, uint32_t n, size_t label, const Env *e) {
    Exits *x = a->exits;
    x->at = grow(x->at, &x->cap, x->n + 1, sizeof *x->at, &a->failed);
    if (!a->failed) x->at[x->n++] = (Exit){s, n, label, a->fast, *e};
}
static void emit_exits(Asm *a) {
    for (size_t k = 0; k < a->exits->n && !a->failed; ++k) {      /* these may bring more */
        Exit way = a->exits->at[k];
        place(a, way.label);
        a->fast = way.fast;
        block(a, &way.env, way.s, way.at);
    }
    a->fast = false;
    free(a->exits->at);
}

/* Leading constant-dispatch chain at a funded loop's entry: when the body starts
 * with `CMP (Eq/Ne) c, r, K; IF c` tests on one loop-head register r whose
 * condition registers are dead inside each target and at the loop head, a turn
 * that settles r to a constant can jump straight to its branch after paying. */
static size_t collect_head(const TcIsaStmt *s, const TcIsaStmt *out[3], size_t n) {
    if (!s || n >= 3) return n;
    if (s->kind == TISA_CTRL_SEQ) {
        n = collect_head(s->u.seq.first, out, n);
        return collect_head(s->u.seq.second, out, n);
    }
    out[n++] = s;
    return n;
}
static bool has_dispatch_k(const Funded *f, uint64_t k) {
    for (uint8_t i = 0; i < f->ndisp; ++i)
        if (!f->disp[i].is_default && f->disp[i].k == k) return true;
    return false;
}
static void scan_dispatch(Asm *a, Funded *f, const Env *entry, const TcIsaStmt *s, uint32_t occ, uint16_t skipped_defs, bool complete) {
    const TcIsaStmt *head[3];
    const size_t n = collect_head(s, head, 0);
    if (n >= 2 && head[0]->kind == TISA_CTRL_INSTR && head[1]->kind == TISA_CTRL_IF) {
        const TcIsaInstr *ci = &head[0]->u.instr;
        const TcIsaStmt *ifs = head[1];
        if (ci->op == TISA_OP_CMP && ci->ty == TISA_TYPE_U64 &&
            (ci->subop == TISA_CMP_EQ || ci->subop == TISA_CMP_NE) &&
            ifs->u.if_cond.cond_reg == ci->dst) {
            uint8_t x = ci->src1;
            uint64_t k = ci->imm64;
            bool fixed = ci->bit_width != 0 || constant(entry, ci->src2, &k);
            if (!fixed && constant(entry, ci->src1, &k)) { x = ci->src2; fixed = true; }
            if (fixed && x >= 1 && x < TISA_NUM_VREGS && ci->dst != x &&
                (f->disp_reg ? x == f->disp_reg : (bool)(f->head & ~f->same & bit(x))) &&
                !(f->head & bit(ci->dst))) {
                const uint16_t next_skipped = skipped_defs | bit(ci->dst);
                const Live *li = live_slot(&a->live, ifs);
                const bool eq = ci->subop == TISA_CMP_EQ;
                const TcIsaStmt *then_b = ifs->u.if_cond.then_branch, *else_b = ifs->u.if_cond.else_branch;
                const uint32_t then_occ = occ + 2, else_occ = occ + 2 + size_of(&a->live, then_b);
                const TcIsaStmt *match = eq ? then_b : else_b;
                const TcIsaStmt *other = eq ? else_b : then_b;
                const uint32_t match_occ = eq ? then_occ : else_occ;
                const uint32_t other_occ = eq ? else_occ : then_occ;
                const uint16_t match_in = eq ? li->then_in : li->else_in;
                const uint16_t other_in = eq ? li->else_in : li->then_in;
                f->disp_reg = x;
                if (!has_dispatch_k(f, k)) {
                    if (match && match->kind != TISA_CTRL_LEAVE && !(match_in & next_skipped) && f->ndisp < TISA_MAX_DISPATCH)
                        f->disp[f->ndisp++] = (DispatchTarget){.occ = match_occ, .k = k, .label = new_label(a), .is_default = false};
                    else complete = false;
                }
                if (other && !(other_in & next_skipped)) scan_dispatch(a, f, entry, other, other_occ, next_skipped, complete);
                return;
            }
        }
    }
    if (skipped_defs && complete && s && s->kind != TISA_CTRL_LEAVE && f->ndisp < TISA_MAX_DISPATCH)
        f->disp[f->ndisp++] = (DispatchTarget){.occ = occ, .k = 0, .label = new_label(a), .is_default = true};
}
static bool dispatch_label(const Funded *f, uint32_t occ, size_t *out) {
    if (!f) return false;
    for (uint8_t i = 0; i < f->ndisp; ++i)
        if (f->disp[i].occ == occ) { *out = f->disp[i].label; return true; }
    return false;
}
static size_t dispatch_dest(const Funded *f, bool known, uint64_t k) {
    if (!known || !f->disp_reg) return f->top;
    for (uint8_t i = 0; i < f->ndisp; ++i)
        if (f->disp[i].is_default || f->disp[i].k == k) return f->disp[i].label;
    return f->top;
}

/* Pays for an entry of the funded loop and runs its body at `dest`. What follows
 * here runs when the allowance does not cover it, with the units taken. */
static void enter_to(Asm *a, size_t dest) { op_word(a, SUB, a->left, a->funded->units); jcc(a, CC_AE, dest); }

/* The end of the funded loop's body, of the whole of it or of a branch: the next
 * entry. */
static void next_turn(Asm *a, Env *e, const TcIsaStmt *s, uint32_t n) {
    const Mark from = mark(a);
    uint64_t k = 0;
    const bool known = a->funded->disp_reg && constant(e, a->funded->disp_reg, &k);
    settle(a, e, a->funded->head, a->funded->same);
    enter_to(a, dispatch_dest(a->funded, known, k));
    jmp(a, a->funded->unpaid);
    span(a, from, "FUNDED-LOOP-LATCH", s, n);
    e->dead = true;
}

/* An IF. A value is written in the branches that need it there; where both ways
 * meet again they agree on every place, and an empty branch has no room for that
 * but in front of the jump. */
static void conditional(Asm *a, Env *e, const TcIsaStmt *s, uint32_t n) {
    const uint8_t c = s->u.if_cond.cond_reg;
    const TcIsaStmt *const way[2] = {s->u.if_cond.else_branch, s->u.if_cond.then_branch};    /* by the value of c */
    const uint32_t inside[2] = {n + 1 + size_of(&a->live, way[1]), n + 1};
    const Live l = *live_slot(&a->live, s);
    const bool meet = l.then_ends && l.else_ends;
    uint64_t k;
    if (constant(e, c, &k)) { block(a, e, way[k != 0], inside[k != 0]); return; }

    Mark from = mark(a);
    const uint16_t same = constants(e, l.writes), now = meet && !(way[0] && way[1]) ? l.out & (uint16_t)~same : 0;
    e->out = l.then_in | l.else_in; e->uses = bit(c);
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r)
        if ((now & bit(r)) && (pending(e, r, P_BITS) || pending(e, r, P_SREM2))) hold(a, e, r);
    const bool in_flags = pending(e, c, P_FLAG);
    const Place cp = e->val[c];
    uint8_t cc = in_flags ? cp.cc : CC_NE;               /* when c is 1; the rest is written without the flags */
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) if (now & bit(r)) hold(a, e, r);
    if (!in_flags) { as_register(a, e, c); flags_change(a, e); test(a, false, reg(e, c), reg(e, c)); }
    Env in_way[2] = {*e, *e};
    for (unsigned v = 0; v < 2; ++v) {
        in_way[v].val[c] = (Place){.kind = P_CONST, .held = e->val[c].held, .at = at(a->hw[c], 0), .k = v};
        in_way[v].bits[c] = (uint8_t)v;
        in_way[v].zeros[c] = ~(uint64_t)v;
    }
    if (in_flags && cp.region && cp.bfact != BF_NONE) {
        const unsigned vm = cp.on_true ? 1 : 0;
        if (cp.bfact == BF_ZERO_BITS) in_way[vm].zeros[cp.region] |= cp.k;
        else if (cp.bfact == BF_EQ_CONST && in_way[vm].val[cp.region].kind != P_CONST) {
            in_way[vm].bits[cp.region] = bitlen(cp.k);
            in_way[vm].zeros[cp.region] = ~cp.k;
            /* a register read by nobody may hold anything in its machine register */
            if ((e->out & bit(cp.region)) && in_way[vm].val[cp.region].held)
                in_way[vm].val[cp.region] = (Place){.kind = P_CONST, .held = true, .at = at(a->hw[cp.region], 0), .k = cp.k};
            else
                in_way[vm].val[cp.region] = constant_place(cp.k);
        }
    }
    if (e->reg[c].kind == F_FITS) reaches(&in_way[1], (uint8_t)e->reg[c].before, e->reg[c].region, (uint32_t)e->reg[c].room, false);
    if (!meet) {                                          /* one branch is a way out */
        const unsigned v = !l.then_ends;
        size_t dl = 0;
        const bool has_dl = way[v] && dispatch_label(a->funded, inside[v], &dl);
        const bool leaves = !has_dl && way[v]->kind == TISA_CTRL_LEAVE && settled(&in_way[v], a->funded->out, a->funded->still);
        const size_t label = leaves ? a->funded->end : has_dl ? dl : new_label(a);
        jcc(a, v ? cc : cc ^ 1, label);
        span(a, from, "IF-EXIT", s, n);
        if (!leaves) later(a, way[v], inside[v], label, &in_way[v]);
        else { settle(a, &in_way[v], a->funded->out, a->funded->still); join(a, &a->funded->behind, &in_way[v]); }
        *e = in_way[!v];
        if (way[!v] && dispatch_label(a->funded, inside[!v], &dl)) place(a, dl);
        block(a, e, way[!v], inside[!v]);
        return;
    }
    const unsigned v = way[1] != NULL;                    /* the branch that stands first */
    size_t other = new_label(a), end = new_label(a), dl = 0;
    jcc(a, v ? cc ^ 1 : cc, other);
    span(a, from, "IF", s, n);
    if (way[v] && dispatch_label(a->funded, inside[v], &dl)) place(a, dl);
    block(a, &in_way[v], way[v], inside[v]);
    if (way[!v] && !in_way[v].dead && a->ends_body) next_turn(a, &in_way[v], s, n);
    from = mark(a);
    if (!in_way[v].dead) {
        settle(a, &in_way[v], l.out, same);
        if (way[!v]) jmp(a, end);
    }
    span(a, from, "IF-END", s, n);
    place(a, other);
    if (way[!v]) {
        if (dispatch_label(a->funded, inside[!v], &dl)) place(a, dl);
        block(a, &in_way[!v], way[!v], inside[!v]);
    }
    from = mark(a);
    if (!in_way[!v].dead) settle(a, &in_way[!v], l.out, same);
    span(a, from, "IF-END", s, n);
    place(a, end);
    *e = in_way[1];
    join(a, e, &in_way[0]);
}

static size_t loop_record(Asm *a, const TcIsaStmt *s) {
    a->loops = grow(a->loops, &a->loop_cap, a->nloops + 1, sizeof *a->loops, &a->failed);
    if (a->failed) return 0;
    a->loops[a->nloops] = (TcIsaX86Loop){.loop = s};
    return a->nloops++;
}

/* A loop: n > cap is UNSUPPORTED; entered when 0 < n (and k). With checks
 * decided at entry, the entry test chooses the unchecked copy or the checked
 * one; each runs the body and tests at the bottom: (k and) x + 1 < n runs it
 * again. */
static void loop(Asm *a, Env *e, const TcIsaStmt *s, uint32_t which) {
    const bool early = s->kind == TISA_CTRL_EARLY_EXIT_LOOP;
    const uint8_t xv = early ? s->u.early_exit_loop.idx_reg : s->u.count_loop.idx_reg;
    const uint8_t nv = early ? s->u.early_exit_loop.bound_reg : s->u.count_loop.bound_reg;
    const uint8_t kv = early ? s->u.early_exit_loop.cont_reg : nv;
    const uint8_t x = a->hw[xv], n = a->hw[nv], k = a->hw[kv];
    const uint32_t cap = early ? s->u.early_exit_loop.max_iters : s->u.count_loop.max_iters;
    const TcIsaStmt *body = early ? s->u.early_exit_loop.body : s->u.count_loop.body;
    a->ends_body = false;
    Funded *around = a->funded;
    a->funded = NULL;
    size_t rec = loop_record(a, s);
    const Live l = *live_slot(&a->live, s);
    Hoist h = {.x = xv, .written = l.body_writes};
    Affine env[TISA_NUM_VREGS];
    memset(env, 0, sizeof env);
    hoist_walk(&h, body, env);
    free(h.kept_at);
    /* A copy doubles the body's code: it is made when it removes checks that
       depend on x, which the facts cannot decide, or the FUND checks of a
       small body. */
    if (!h.reason && !h.nhoisted && !fund_hoisted(&h)) h.reason = "no affine region access or FUND";
    else if (!h.reason && !h.indexed && (!fund_hoisted(&h) || statements(body) > 32))
        h.reason = "no index-dependent check, and no FUND in a small body";
    if (!a->failed) {
        TcIsaX86Loop *o = &a->loops[rec];
        *o = (TcIsaX86Loop){.loop = s, .occurrence = which, .hoisted = !h.reason, .reason = h.reason,
                            .hoisted_checks = h.reason ? 0 : h.nhoisted, .kept_checks = (uint32_t)h.kept,
                            .fund_units = !h.reason && fund_hoisted(&h) ? h.fund : 0};
        if (!h.reason) {
            o->nranges = h.nranges;
            for (unsigned q = 0; q < h.nranges; ++q) {
                o->ranges[q].region = h.ranges[q].region; o->ranges[q].base = h.ranges[q].base;
                o->ranges[q].k = h.ranges[q].k; o->ranges[q].lo = h.ranges[q].lo; o->ranges[q].hi = h.ranges[q].hi;
            }
        }
    }
    Mark from = mark(a);
    const size_t top = new_label(a), end = new_label(a);
    const uint16_t head = l.then_in;
    e->out = head & (uint16_t)~bit(xv); e->uses = 0;     /* x's present value is not read */
    hold(a, e, nv); hold(a, e, kv);
    e->val[xv] = here(a, xv);
    const uint16_t same = every_entry(a, e, head & (uint16_t)~bit(xv), l.writes);
    op_word(a, CMP, n, cap);
    jcc(a, CC_A, L_UNSUPPORTED);
    op(a, false, XOR, x, in(x));                          /* x := 0 */
    test(a, true, n, n);
    jcc(a, CC_E, end);
    if (early) { test(a, false, k, k); jcc(a, CC_E, end); }
    span(a, from, early ? "EARLY-LOOP-ENTRY" : "LOOP-ENTRY", s, which);
    for (unsigned fast = h.reason ? 0 : 1;; fast = 0) {
        const size_t again = fast ? new_label(a) : top, bottom = new_label(a);
        from = mark(a);
        if (fast) hoist_test(a, &h, n, top);
        if (fast || h.reason) jcc(a, LINE, bottom);
        span(a, from, fast ? "HOIST-TEST" : "LOOP-LINE", s, which);
        a->hoist = fast ? &h : NULL;
        a->fast = fast;
        place(a, again);
        Env in_body = *e;
        block(a, &in_body, body, which + 1);
        from = mark(a);
        settle(a, &in_body, head, same);
        if (early) { test(a, false, k, k); jcc(a, CC_E, end); }
        op_const(a, true, ADD, in(x), 1);
        op(a, true, CMP, x, in(n));
        jcc(a, CC_B, again);
        place(a, bottom);
        if (fast) jmp(a, end);
        span(a, from, fast ? (early ? "EARLY-FAST-LATCH" : "FAST-LATCH") : early ? "EARLY-LOOP-LATCH" : "LOOP-LATCH", s, which);
        if (!fast) break;
    }
    place(a, end);
    a->funded = around;
}

/* A funded loop, where `left` is the register of the allowance:
 *             sub units, left ; jae top         the first entry
 *     unpaid: add units, left ; the pause ; jmp end
 *     top:    the body
 *             sub units, left ; jae top         every other entry; in each branch
 *             jmp unpaid                        of an IF that ends the body
 *             the branches that end in LEAVE or RETURN
 *     end:                                      where LEAVE goes
 * The filler in front of the top is never run. */
static void funded_loop(Asm *a, Env *e, const TcIsaStmt *s, uint32_t n) {
    const size_t rec = loop_record(a, s);
    if (!a->failed)
        a->loops[rec] = (TcIsaX86Loop){.loop = s, .occurrence = n, .reason = "each entry tests the remaining allowance",
                                       .fund_units = s->u.funded_loop.units};
    Mark from = mark(a);
    const Live l = *live_slot(&a->live, s);
    Funded f = {.top = new_label(a), .unpaid = new_label(a), .end = new_label(a), .units = s->u.funded_loop.units,
                .head = l.then_in, .out = l.out, .behind = {.dead = true}}, *outer = a->funded;
    Place entry_val[TISA_NUM_VREGS];
    memcpy(entry_val, e->val, sizeof entry_val);
    f.same = every_entry(a, e, l.then_in, l.body_writes);
    f.still = constants(e, l.writes);
    scan_dispatch(a, &f, e, s->u.funded_loop.body, n + 1, 0, true);
    const bool entry_known = f.disp_reg && entry_val[f.disp_reg].kind == P_CONST;
    const uint64_t entry_k = f.disp_reg ? entry_val[f.disp_reg].k : 0;
    Env in_body = *e;
    a->ends_body = false;
    a->funded = &f;
    enter_to(a, dispatch_dest(&f, entry_known, entry_k));
    place(a, f.unpaid);
    op_word(a, ADD, a->left, f.units);
    span(a, from, "FUNDED-LOOP-ENTRY", s, n);
    a->funded = outer;
    block(a, e, s->u.funded_loop.pause, n + 1 + size_of(&a->live, s->u.funded_loop.body));
    from = mark(a);
    if (!e->dead) { settle(a, e, f.out, f.still); jmp(a, f.end); }
    const size_t bottom = new_label(a);
    jcc(a, LINE, bottom);
    span(a, from, "FUNDED-LOOP-TOP", s, n);
    place(a, f.top);
    Exits exits = {0}, *around = a->exits;
    a->funded = &f;
    a->exits = &exits;
    a->ends_body = true;
    block(a, &in_body, s->u.funded_loop.body, n + 1);
    if (!in_body.dead) next_turn(a, &in_body, s, n);
    a->ends_body = false;
    place(a, bottom);
    emit_exits(a);
    a->funded = outer;
    a->exits = around;
    place(a, f.end);
    join(a, e, &f.behind);
}

/* Where a FUND of u units goes that the allowance does not cover. */
static size_t unpaid(Asm *a, uint32_t u) {
    for (size_t k = 0; k < a->nunpaid; ++k) if (a->unpaid[k].units == u) return a->unpaid[k].label;
    a->unpaid = grow(a->unpaid, &a->unpaid_cap, a->nunpaid + 1, sizeof *a->unpaid, &a->failed);
    if (a->failed) return 0;
    a->unpaid[a->nunpaid].units = u;
    return a->unpaid[a->nunpaid++].label = new_label(a);
}

static void statement(Asm *a, Env *e, const Items *it, size_t k) {
    const TcIsaStmt *s = it->at[k].s;
    const uint32_t where = it->at[k].n;
    const Mark from = mark(a);
    switch (s->kind) {
    case TISA_CTRL_INSTR: { const char *name = instruction(a, e, it, k); span(a, from, name, s, where); return; }
    case TISA_CTRL_SEQ: block(a, e, s, where); return;
    case TISA_CTRL_IF: conditional(a, e, s, where); return;
    case TISA_CTRL_COUNT_LOOP:
    case TISA_CTRL_EARLY_EXIT_LOOP: loop(a, e, s, where); return;
    case TISA_CTRL_FUNDED_LOOP: funded_loop(a, e, s, where); return;
    case TISA_CTRL_LEAVE:
        settle(a, e, a->funded->out, a->funded->still);
        jmp(a, a->funded->end);
        span(a, from, "LEAVE", s, where);
        join(a, &a->funded->behind, e);
        e->dead = true;
        return;
    case TISA_CTRL_RETURN:
        if (pending(e, s->u.ret.ret_reg, P_SREM2)) hold(a, e, s->u.ret.ret_reg);
        into(a, e, RAX, s->u.ret.ret_reg);
        store_const(a, 8, at(RDI, AT_STATUS), (uint32_t)s->u.ret.outcome);
        store(a, 8, RAX, at(RDI, AT_RET_VAL));
        jmp(a, L_EPILOGUE);
        span(a, from, "RETURN", s, where);
        e->dead = true;
        return;
    case TISA_CTRL_FUND: {
        const uint32_t u = s->u.fund.units;
        const bool tested = a->hoist && fund_hoisted(a->hoist);      /* the allowance, at loop entry */
        e->out = live_slot(&a->live, s)->out; e->uses = 0;
        flags_change(a, e);
        op_word(a, SUB, a->left, u);
        if (!tested) jcc(a, CC_B, unpaid(a, u));
        span(a, from, tested ? "FUND-H" : "FUND", s, where);
        return;
    }
    }
    a->failed = true;
}

/* What stands behind a RETURN or LEAVE is reached by no run and has no bytes. */
static void block(Asm *a, Env *e, const TcIsaStmt *s, uint32_t n) {
    Items it = {0};
    const bool ends_body = a->ends_body;
    (void)flatten(a, &it, s, n);
    for (size_t i = 0; i < it.n && !a->failed && !e->dead; ++i) {
        a->ends_body = ends_body && i + 1 == it.n;
        statement(a, e, &it, i);
    }
    a->ends_body = ends_body;
    free(it.at);
}

/* ---- The program ------------------------------------------------------------- */

/* The machine registers of a program. The frame and what is set on entry are
 * where the call puts them. The other registers that the program uses, the
 * allowance and the two scratch registers take those that a call may change, and
 * only then those that the image has to save. A division needs rax and rdx:
 * these are the last ones then, and never the scratch registers. What is left then takes
 * the bases of the regions that loops read or write most often; a base that has to be
 * saved costs two instructions for a run, and saves one for each access. */
static void count_accesses(const TcIsaStmt *s, bool looped, uint32_t *n) {
    if (!s) return;
    switch (s->kind) {
    case TISA_CTRL_INSTR:
        if (looped && s->u.instr.op == TISA_OP_LOAD && s->u.instr.region_id == TISA_REGION_FRAME && s->u.instr.ty == TISA_TYPE_PTR &&
            s->u.instr.disp32 >= 0 && s->u.instr.disp32 % 16 == 0 && s->u.instr.disp32 / 16 < (int32_t)TISA_MAX_REGIONS)
            n[s->u.instr.disp32 / 16] += n[s->u.instr.disp32 / 16] < UINT32_MAX;
        return;
    case TISA_CTRL_SEQ: count_accesses(s->u.seq.first, looped, n); count_accesses(s->u.seq.second, looped, n); return;
    case TISA_CTRL_IF: count_accesses(s->u.if_cond.then_branch, looped, n); count_accesses(s->u.if_cond.else_branch, looped, n); return;
    case TISA_CTRL_COUNT_LOOP: count_accesses(s->u.count_loop.body, true, n); return;
    case TISA_CTRL_EARLY_EXIT_LOOP: count_accesses(s->u.early_exit_loop.body, true, n); return;
    case TISA_CTRL_FUNDED_LOOP: count_accesses(s->u.funded_loop.body, true, n); return;
    default: return;
    }
}
static void assign(Asm *a) {
    static const uint8_t argument[] = {RDI, RSI, RDX, RCX, R8, R9};
    static const uint8_t order[2][14] = {{RCX, RSI, R8, R9, R10, R11, RAX, RDX, RBX, RBP, R12, R13, R14, R15},
                                         {RCX, RSI, R8, R9, R10, R11, RBX, RBP, R12, R13, R14, R15, RDX, RAX}};
    uint16_t used = 0;
    bool divides = false, pays = false;
    for (size_t k = 0; k < a->live.cap; ++k) {
        const TcIsaStmt *s = a->live.t[k].s;
        if (s) switch (s->kind) {
        case TISA_CTRL_INSTR: {
            const TcIsaInstr *i = &s->u.instr;
            const uint64_t m = (int64_t)i->imm64 < 0 ? 0 - i->imm64 : i->imm64;
            used |= uses(i) | defs(i);
            if (i->op == TISA_OP_BIN && (i->subop == TISA_BIN_SDIV || i->subop == TISA_BIN_SREM) && !(i->bit_width && !(m & (m - 1)))) divides = true;
            if (i->op == TISA_OP_LOAD && i->region_id == TISA_REGION_FRAME && i->disp32 == AT_USED) pays = true;
            break;
        }
        case TISA_CTRL_IF: used |= bit(s->u.if_cond.cond_reg); break;
        case TISA_CTRL_COUNT_LOOP: used |= bit(s->u.count_loop.idx_reg) | bit(s->u.count_loop.bound_reg); break;
        case TISA_CTRL_EARLY_EXIT_LOOP:
            used |= bit(s->u.early_exit_loop.idx_reg) | bit(s->u.early_exit_loop.bound_reg) | bit(s->u.early_exit_loop.cont_reg);
            break;
        case TISA_CTRL_RETURN: used |= bit(s->u.ret.ret_reg); break;
        case TISA_CTRL_FUND: case TISA_CTRL_FUNDED_LOOP: pays = true; break;
        default: break;
        }
    }
    uint32_t taken = one(RDI);
    memset(a->hw, NONE, sizeof a->hw);
    a->hw[TISA_V0] = RDI;
    a->left = NONE;
    uint8_t *takers[TISA_NUM_VREGS + 3];
    size_t n = 0;
    for (unsigned scratch = 0; scratch < 2; ++scratch) {
        if (scratch != divides) {
            if (pays) takers[n++] = &a->left;
            takers[n++] = &a->s0; takers[n++] = &a->s1;
        } else for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) {
            if (!(used & bit(r))) continue;
            if (a->prog->init_reg_mask & bit(r)) taken |= one(a->hw[r] = argument[r]); else takers[n++] = &a->hw[r];
        }
    }
    for (size_t k = 0, next = 0; k < n; ++next) {
        const uint8_t hw = order[divides][next];
        if (taken & one(hw)) continue;
        if (hw == RAX && takers[k] == &a->left) { takers[k] = takers[k + 1]; takers[k + 1] = &a->left; }   /* rax is for the value returned */
        *takers[k++] = hw;
        taken |= one(hw);
    }
    uint32_t often[TISA_MAX_REGIONS] = {0};
    count_accesses(a->prog->root, false, often);
    memset(a->base_in, NONE, sizeof a->base_in);
    for (size_t next = 0; next < 14; ++next) {
        const uint8_t hw = order[divides][next];
        if ((taken & one(hw)) || hw == RAX || hw == RDX) continue;
        unsigned most = 0;
        for (unsigned q = 1; q < TISA_MAX_REGIONS; ++q) if (often[q] > often[most]) most = q;
        if (often[most] < 2) break;
        a->base_in[most] = hw;
        often[most] = 0;
    }
}

bool tisa_x86_emit_fast(const TcIsaProgram *prog, TcIsaX86 *out, char *err, size_t cap) {
    memset(out, 0, sizeof *out);
    if (!tisa_admit(prog, NULL, err, cap)) return false;
    Exits exits = {0};
    Asm a = {.prog = prog, .exits = &exits};
    const size_t places = statements(prog->root);
    size_t size = 16;
    while (size < 2 * places + 2) size *= 2;
    a.live = (LiveMap){.t = calloc(size, sizeof(Live)), .cap = size};
    if (!a.live.t) { if (err && cap) snprintf(err, cap, "out of memory"); return false; }
    (void)live_in(&a.live, prog->root, 0);
    (void)ends(&a.live, prog->root, &(uint16_t){0});
    measure(&a.live, prog->root);
    assign(&a);
    for (unsigned l = 0; l < L_FIRST_FREE; ++l) new_label(&a);
    span(&a, mark(&a), "PROLOGUE", NULL, 0);             /* made last, when it is known what to save */
    Env e = {0};
    for (uint8_t r = 0; r < TISA_NUM_VREGS; ++r) {
        e.val[r] = here(&a, r);
        e.bits[r] = prog->init_reg_mask & bit(r) ? typed_bits(prog->init_reg_types[r], 64) : 64;
        e.zeros[r] = e.bits[r] == 0 ? ~UINT64_C(0) : e.bits[r] < 64 ? (~UINT64_C(0) << e.bits[r]) : 0;
    }
    for (unsigned r = 0; r < prog->nregions && r < TISA_MAX_REGIONS; ++r)
        e.len[r] = prog->regions[r].mode == TISA_CAP_NONE ? 0 : prog->regions[r].min_byte_len;
    block(&a, &e, prog->root, 0);
    emit_exits(&a);
    Mark from = mark(&a);
    for (size_t k = 0; k < a.nunpaid; ++k) {             /* a FUND that is not covered pays nothing */
        place(&a, a.unpaid[k].label);
        op_word(&a, ADD, a.left, a.unpaid[k].units);
        jmp(&a, L_EXHAUSTED);
    }
    /* Failure handlers: the code in eax becomes status and ret_val. */
    static const struct { unsigned label; uint32_t code; } handlers[] = {
        {L_EXHAUSTED, TISA_OUTCOME_EXHAUSTED}, {L_UNSUPPORTED, TISA_OUTCOME_UNSUPPORTED},
        {L_INVALID, TISA_OUTCOME_INVALID_INPUT}, {L_OVERFLOW, TISA_OUTCOME_OVERFLOW}};
    for (unsigned h = 0; h < 4; ++h) {
        place(&a, handlers[h].label);
        mov_imm(&a, RAX, handlers[h].code);
        jmp(&a, L_FAIL);
    }
    place(&a, L_FAIL);
    store(&a, 8, RAX, at(RDI, AT_STATUS));
    store(&a, 8, RAX, at(RDI, AT_RET_VAL));
    span(&a, from, "FAILURE", NULL, 0);
    from = mark(&a);
    place(&a, L_EPILOGUE);
    const bool pays = a.touched & one(a.left);
    if (pays) {                                          /* fuel_used = allowance - what is left */
        op_one(&a, 3, a.left);
        op(&a, true, ADD, a.left, at(RDI, AT_BUDGET));
        store(&a, 8, a.left, at(RDI, AT_USED));
    }
    for (uint8_t r = 0; r < TISA_MAX_REGIONS; ++r) if (a.based & bit(r)) a.touched |= one(a.base_in[r]);
    const uint32_t saved = a.touched & SAVED_BY_THE_IMAGE;
    for (uint8_t r = 16; r-- > 0;) if (saved & one(r)) pop(&a, r);
    put(&a, 0xC3);
    span(&a, from, "EPILOGUE", NULL, 0);
    const Mark code = mark(&a);
    for (uint8_t r = 0; r < 16; ++r) if (saved & one(r)) push(&a, r);
    for (uint8_t r = 0; r < TISA_MAX_REGIONS; ++r) if (a.based & bit(r)) load(&a, 8, a.base_in[r], at(RDI, AT_BASE(r)));
    for (uint8_t r = 0; r < TISA_MAX_REGIONS; ++r) if (a.counted & bit(r)) {
        load(&a, 8, RAX, at(RDI, AT_LEN(r)));
        shift(&a, 5, true, RAX, 3);
        store(&a, 8, RAX, WORDS(r));
    }
    if (pays) {
        load(&a, 8, a.left, at(RDI, AT_BUDGET));
        op(&a, true, SUB, a.left, at(RDI, AT_USED));
    }
    if (!a.failed && !layout(&a, code, out)) a.failed = true;
    free(a.b); free(a.pieces); free(a.labels); free(a.jumps); free(a.unpaid); free(a.live.t);
    if (a.failed) {
        free(out->bytes); free(out->spans); free(a.loops);
        memset(out, 0, sizeof *out);
        if (err && cap) snprintf(err, cap, "emission failed (out of memory, or more than 2^31 bytes)");
        return false;
    }
    out->loops = a.loops; out->nloops = a.nloops;
    return true;
}

/* The spans and loop records name statements, which may be gone when the code
 * runs: only the code remains. */
bool tisa_x86_compile(const TcIsaProgram *prog, TcIsaX86 *out, char *err, size_t cap) {
    TcIsaX86 x;
    const bool ok = tisa_x86_emit_fast(prog, &x, err, cap) && tisa_x86_load(&x, err, cap);
    free(x.bytes); free(x.spans); free(x.loops);
    *out = ok ? (TcIsaX86){.len = x.len, .code = x.code, .mapped = x.mapped} : (TcIsaX86){0};
    return ok;
}
