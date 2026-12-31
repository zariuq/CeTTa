/* t-ISA: a constant as the second operand of arithmetic and as what is stored,
 * checked products, quotients and remainders, tests of bits, and loops that only
 * the allowance bounds. Each program runs in the reference evaluator and as a
 * native image, in the same memory from the same contents; outcome, status,
 * ret_val, fuel_used and every byte of every region must agree. Where the
 * answer can be computed here, both are held against it.
 *
 * test_tisa_funded_loop                all tests
 * test_tisa_funded_loop text           two programs as written with the library in
 *                                      MeTTa, from the standard input
 * test_tisa_funded_loop random SEED N  N random programs from another seed
 * test_tisa_funded_loop count N SLICE  the loop of count alone, to measure it:
 *                                      N steps, paused after every SLICE entries */
#define _POSIX_C_SOURCE 200809L
#include "tisa.h"
#include "tisa_load.h"
#include "tisa_shapes.h"
#include "tisa_print.h"
#include "tisa_ref.h"
#include "tisa_x86.h"

#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__extension__ typedef __int128 wide;

#define CHECK(cond, ...) do { if (!(cond)) { \
    fprintf(stderr, "FAIL (line %d): ", __LINE__); fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); exit(1); } } while (0)

/* ---- Programs ------------------------------------------------------------------ */

#define U64  TISA_TYPE_U64
#define U32Z TISA_TYPE_U32Z
#define I32S TISA_TYPE_I32S
#define BOOL TISA_TYPE_BOOL
#define PTR  TISA_TYPE_PTR
#define NO_REG 0xFFu

typedef const TcIsaStmt *Stmt;
static TcIsaStmt nodes[16384];
static size_t nodes_used;      /* a new program starts at 0 */

static TcIsaStmt *node(TcIsaCtrlKind kind) {
    CHECK(nodes_used < sizeof nodes / sizeof nodes[0], "the program is too large for the test");
    TcIsaStmt *s = &nodes[nodes_used++];
    memset(s, 0, sizeof *s);
    s->kind = kind;
    return s;
}
static Stmt ins(TcIsaInstr i) { TcIsaStmt *s = node(TISA_CTRL_INSTR); s->u.instr = i; return s; }
static Stmt seq(Stmt x, Stmt y) { TcIsaStmt *s = node(TISA_CTRL_SEQ); s->u.seq.first = x; s->u.seq.second = y; return s; }
static Stmt list(const Stmt *s, size_t n) {
    Stmt r = s[n - 1];
    while (--n) r = seq(s[n - 1], r);
    return r;
}
#define ALL(...) list((const Stmt[]){__VA_ARGS__}, sizeof((const Stmt[]){__VA_ARGS__}) / sizeof(Stmt))
static Stmt when(uint8_t c, Stmt yes, Stmt no) {
    TcIsaStmt *s = node(TISA_CTRL_IF);
    s->u.if_cond.cond_reg = c; s->u.if_cond.then_branch = yes; s->u.if_cond.else_branch = no;
    return s;
}
static Stmt funded(uint32_t units, Stmt body, Stmt pause) {
    TcIsaStmt *s = node(TISA_CTRL_FUNDED_LOOP);
    s->u.funded_loop.units = units; s->u.funded_loop.body = body; s->u.funded_loop.pause = pause;
    return s;
}
static Stmt leave(void) { return node(TISA_CTRL_LEAVE); }
static Stmt fund(uint32_t units) { TcIsaStmt *s = node(TISA_CTRL_FUND); s->u.fund.units = units; return s; }
static Stmt ret(TcIsaOutcome o, uint8_t r) {
    TcIsaStmt *s = node(TISA_CTRL_RETURN);
    s->u.ret.outcome = o; s->u.ret.ret_reg = r;
    return s;
}
static Stmt counted(uint8_t x, uint8_t n, uint32_t cap, Stmt body) {
    TcIsaStmt *s = node(TISA_CTRL_COUNT_LOOP);
    s->u.count_loop.idx_reg = x; s->u.count_loop.bound_reg = n;
    s->u.count_loop.max_iters = cap; s->u.count_loop.body = body;
    return s;
}
static Stmt early(uint8_t x, uint8_t n, uint8_t k, uint32_t cap, Stmt body) {
    TcIsaStmt *s = node(TISA_CTRL_EARLY_EXIT_LOOP);
    s->u.early_exit_loop.idx_reg = x; s->u.early_exit_loop.bound_reg = n; s->u.early_exit_loop.cont_reg = k;
    s->u.early_exit_loop.max_iters = cap; s->u.early_exit_loop.body = body;
    return s;
}
static Stmt imm(TcIsaValType t, uint8_t d, uint64_t k) { return ins((TcIsaInstr){.op = TISA_OP_IMM, .ty = t, .dst = d, .imm64 = k}); }
static Stmt mov(TcIsaValType t, uint8_t d, uint8_t x) { return ins((TcIsaInstr){.op = TISA_OP_MOV, .ty = t, .dst = d, .src1 = x}); }
static Stmt bin(TcIsaBinOp op, TcIsaValType t, uint8_t d, uint8_t x, uint8_t y) {
    return ins((TcIsaInstr){.op = TISA_OP_BIN, .subop = (uint8_t)op, .ty = t, .dst = d, .src1 = x, .src2 = y});
}
/* d := x op k; src2 is not read, so it may name no register */
static Stmt bink(TcIsaBinOp op, TcIsaValType t, uint8_t d, uint8_t x, uint64_t k) {
    return ins((TcIsaInstr){.op = TISA_OP_BIN, .subop = (uint8_t)op, .ty = t, .dst = d, .src1 = x, .src2 = NO_REG,
                            .bit_width = 1, .imm64 = k});
}
static Stmt plus(uint8_t d, uint8_t x, uint64_t k) { return bink(TISA_BIN_ADD, U64, d, x, k); }
static Stmt minus(uint8_t d, uint8_t x, uint64_t k) { return bink(TISA_BIN_SUB, U64, d, x, k); }
static Stmt cmpk(TcIsaCmpCond c, uint8_t d, uint8_t x, uint64_t k) {
    return ins((TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)c, .ty = U64, .dst = d, .src1 = x,
                            .bit_width = 1, .imm64 = k});
}
static Stmt is(uint8_t d, uint8_t x, uint64_t k) { return cmpk(TISA_CMP_EQ, d, x, k); }
static Stmt pick(TcIsaValType t, uint8_t d, uint8_t c, uint8_t x, uint8_t y) {
    return ins((TcIsaInstr){.op = TISA_OP_SELECT, .ty = t, .dst = d, .src3 = c, .src1 = x, .src2 = y});
}
static Stmt frame_word(TcIsaValType t, uint8_t d, int32_t at) {
    return ins((TcIsaInstr){.op = TISA_OP_LOAD, .ty = t, .subop = TISA_MEM_U64, .region_id = TISA_REGION_FRAME,
                            .dst = d, .disp32 = at});
}
static Stmt base(uint8_t d, uint8_t region) { return frame_word(PTR, d, 16 * region); }
static Stmt load(uint8_t region, uint8_t d, uint8_t p, int32_t at) {
    return ins((TcIsaInstr){.op = TISA_OP_LOAD, .ty = U64, .subop = TISA_MEM_U64, .region_id = region,
                            .dst = d, .src1 = p, .disp32 = at});
}
static Stmt load8(uint8_t region, uint8_t d, uint8_t p, int32_t at) {
    return ins((TcIsaInstr){.op = TISA_OP_LOAD, .ty = U64, .subop = TISA_MEM_U8, .region_id = region,
                            .dst = d, .src1 = p, .disp32 = at});
}
static Stmt store(uint8_t region, uint8_t p, int32_t at, uint8_t v) {
    return ins((TcIsaInstr){.op = TISA_OP_STORE, .ty = U64, .subop = TISA_MEM_U64, .region_id = region,
                            .src1 = p, .src2 = v, .disp32 = at});
}
static Stmt storek(TcIsaMemWidth width, uint8_t region, uint8_t p, int32_t at, uint64_t k) {
    return ins((TcIsaInstr){.op = TISA_OP_STORE, .ty = U64, .subop = (uint8_t)width, .region_id = region,
                            .src1 = p, .src2 = NO_REG, .disp32 = at, .bit_width = 1, .imm64 = k});
}
static Stmt addr(uint8_t region, uint8_t d, uint8_t p, uint8_t index, uint8_t scale, int32_t at) {
    return ins((TcIsaInstr){.op = TISA_OP_ADDR, .ty = PTR, .region_id = region, .dst = d, .src1 = p,
                            .src2 = index, .scale_lg2 = scale, .disp32 = at});
}
static Stmt fired(uint8_t r) { return ret(TISA_OUTCOME_FIRED, r); }
static Stmt shl(uint8_t d, uint8_t x, uint8_t n) {
    return ins((TcIsaInstr){.op = TISA_OP_SHIFT, .subop = TISA_SHIFT_SHL, .ty = U64, .dst = d, .src1 = x, .bit_width = n});
}

/* ---- Runs ---------------------------------------------------------------------- */

/* Three regions between guard bytes, and the frame. Region 0 is writable,
 * region 1 read-only, region 2 writable with a length that a run chooses. */
enum { REGIONS = 3, SPAN = 64, GUARD = 64 };
typedef struct {
    _Alignas(64) unsigned char bytes[REGIONS][GUARD + SPAN + GUARD];
    _Alignas(64) TcIsaRuntimeFrame frame;
} Memory;
static Memory mem;

static unsigned char *region(unsigned r) { return mem.bytes[r] + GUARD; }
static uint64_t word_at(unsigned r, unsigned at) { uint64_t w; memcpy(&w, region(r) + at, 8); return w; }
static void set_word(unsigned r, unsigned at, uint64_t w) { memcpy(region(r) + at, &w, 8); }
static void set_length(unsigned r, uint64_t len) { memcpy((unsigned char *)&mem.frame + 16 * r + 8, &len, 8); }

static void clear_memory(uint64_t budget) {
    memset(&mem, 0, sizeof mem);
    for (unsigned r = 0; r < REGIONS; ++r) {
        uint64_t at = (uint64_t)(uintptr_t)region(r);
        memcpy((unsigned char *)&mem.frame + 16 * r, &at, 8);
        set_length(r, SPAN);
        memset(mem.bytes[r], 0xA5, GUARD);
        memset(mem.bytes[r] + GUARD + SPAN, 0xA5, GUARD);
    }
    mem.frame.fuel_budget = budget;
}

typedef struct { TcIsaProgram prog; TcIsaX86 code; } Program;

static void show(const TcIsaProgram *p) {
    if (!tisa_print_program(stderr, TISA_TEXT_SEXPR, p)) fprintf(stderr, "<no text>");
    fputc('\n', stderr);
}

/* The registers of `entry` are set on entry, U64 unless types says otherwise. */
static TcIsaProgram declare(Stmt root, uint16_t entry, const TcIsaValType *types, const uint8_t *regions) {
    TcIsaProgram p = {.name = "test", .nregions = REGIONS, .init_reg_mask = entry, .root = root};
    for (uint8_t r = 0; r < REGIONS; ++r)
        p.regions[r] = (TcIsaRegionDecl){.region_id = r, .mode = r == 1 ? TISA_CAP_RO : TISA_CAP_RW,
                                         .min_byte_len = r == 2 ? 0 : 16, .align_bytes = 8};
    for (uint8_t r = 1; r <= 5; ++r)
        if (entry & (1u << r)) {
            p.init_reg_types[r] = types ? types[r] : U64;
            p.init_reg_region[r] = types && types[r] == PTR ? regions[r] : 0;
        }
    return p;
}

/* The writer under test: that of code to run, or that of images to record. */
static bool (*writer)(const TcIsaProgram *, TcIsaX86 *, char *, size_t) = tisa_x86_emit_fast;
static void emit(Program *g) {
    char err[256] = "";
    bool ok = writer(&g->prog, &g->code, err, sizeof err) && tisa_x86_load(&g->code, err, sizeof err);
    if (!ok) show(&g->prog);
    CHECK(ok, "%s", err);
    size_t at = 0;                 /* the spans cover the image, each byte once */
    for (size_t k = 0; k < g->code.nspans; ++k) {
        CHECK(g->code.spans[k].offset == at, "a gap before span %zu (%s)", k, g->code.spans[k].template_name);
        at += g->code.spans[k].length;
    }
    CHECK(at == g->code.len, "bytes behind the last span");
}
static Program program(Stmt root, uint16_t entry) {
    Program g = {.prog = declare(root, entry, NULL, NULL)};
    emit(&g);
    return g;
}
static void done(Program *g) { tisa_x86_free(&g->code); nodes_used = 0; }

/* Calls the image with known words in the registers that belong to its caller;
 * 0 when they are the same afterwards. */
__attribute__((naked, noinline)) static uint64_t
call_image(TcIsaNativeFn image __attribute__((unused)), const uint64_t regs[6] __attribute__((unused))) {
    __asm__("push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n sub $8, %rsp\n"
            "mov %rdi, %rax\n mov %rsi, %r10\n"
            "mov (%r10), %rdi\n mov 8(%r10), %rsi\n mov 16(%r10), %rdx\n mov 24(%r10), %rcx\n mov 32(%r10), %r8\n mov 40(%r10), %r9\n"
            "mov $17, %ebx\n mov $34, %ebp\n mov $51, %r12d\n mov $68, %r13d\n mov $85, %r14d\n mov $102, %r15d\n"
            "call *%rax\n"
            "xor $17, %rbx\n xor $34, %rbp\n xor $51, %r12\n xor $68, %r13\n xor $85, %r14\n xor $102, %r15\n"
            "mov %rbx, %rax\n or %rbp, %rax\n or %r12, %rax\n or %r13, %rax\n or %r14, %rax\n or %r15, %rax\n"
            "add $8, %rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n ret");
}
/* What tisa_x86_run does, with that check. */
static TcIsaOutcome run_image(const Program *g, uint64_t regs[TISA_NUM_VREGS]) {
    static unsigned turn;
    TcIsaLayout known = {0};
    if (++turn % 4 == 0) return tisa_x86_run(&g->prog, &g->code, &mem.frame, regs);
    if (!tisa_entry_valid(&g->prog, &mem.frame, regs)) return tisa_x86_run_again(&g->prog, &g->code, &mem.frame, regs, &known);
    union { void *code; TcIsaNativeFn fn; } entry = {.code = g->code.code};
    CHECK(!call_image(entry.fn, regs), "the image changes a register of its caller");
    return (TcIsaOutcome)mem.frame.status;
}

/* Runs g in the evaluator and natively, each from the present memory, which
 * then is what both have left. */
static TcIsaOutcome run(const Program *g, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5) {
    static Memory before, after;
    const uint64_t in[TISA_NUM_VREGS] = {(uint64_t)(uintptr_t)&mem.frame, a1, a2, a3, a4, a5};
    uint64_t regs[TISA_NUM_VREGS];
    before = mem;
    memcpy(regs, in, sizeof regs);
    TcIsaOutcome expected = tisa_run(&g->prog, &mem.frame, regs);
    after = mem;
    mem = before;
    memcpy(regs, in, sizeof regs);
    TcIsaOutcome got = run_image(g, regs);
    if (got != expected || memcmp(&mem, &after, sizeof mem)) {
        fprintf(stderr, "native against evaluator: outcome %d %d, ret_val %" PRIx64 " %" PRIx64 ", used %" PRIu64 " %" PRIu64 "\n",
                got, expected, mem.frame.ret_val, after.frame.ret_val, mem.frame.fuel_used, after.frame.fuel_used);
        for (unsigned r = 0; r < REGIONS; ++r)
            for (unsigned b = 0; b < sizeof mem.bytes[r]; ++b)
                if (mem.bytes[r][b] != after.bytes[r][b])
                    fprintf(stderr, "region %u byte %d: %02x %02x\n", r, (int)b - GUARD, mem.bytes[r][b], after.bytes[r][b]);
        fprintf(stderr, "registers %" PRIx64 " %" PRIx64 " %" PRIx64 " %" PRIx64 " %" PRIx64 ", budget %" PRIu64 ", used %" PRIu64 "\n",
                a1, a2, a3, a4, a5, before.frame.fuel_budget, before.frame.fuel_used);
        show(&g->prog);
        CHECK(false, "the native image differs from the evaluator");
    }
    return got;
}

/* ---- 1. Constants ---------------------------------------------------------------- */

static const uint64_t EDGES[] = {
    0, 1, 2, 5, 127, 128, 129, 255, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF, UINT64_C(0x100000000),
    UINT64_C(0x123456789ABCDEF0), INT64_MAX, (uint64_t)INT64_MAX - 1,
    (uint64_t)INT64_MIN, (uint64_t)INT64_MIN + 1, (uint64_t)INT64_C(-0x80000001), (uint64_t)INT64_C(-0x80000000),
    (uint64_t)INT64_C(-0x7FFFFFFF), (uint64_t)-129, (uint64_t)-128, (uint64_t)-127, (uint64_t)-2, (uint64_t)-1,
};
enum { NEDGES = sizeof EDGES / sizeof EDGES[0] };

static uint64_t canonical(TcIsaValType t, uint64_t w) {
    return t == U32Z ? (uint32_t)w : t == I32S ? (uint64_t)(int64_t)(int32_t)(uint32_t)w : t == BOOL ? w & 1 : w;
}

/* x op k in exact integers, division as tisa.h defines it; false when a checked
 * result is not a signed word. */
static bool exact(TcIsaBinOp op, TcIsaValType t, uint64_t x, uint64_t k, uint64_t *out) {
    wide r = 0;
    switch (op) {
    case TISA_BIN_ADD: r = (wide)x + k; break;
    case TISA_BIN_SUB: r = (wide)x - k; break;
    case TISA_BIN_AND: for (unsigned b = 0; b < 64; ++b) r += (wide)((x >> b & 1) * (k >> b & 1)) << b; break;
    case TISA_BIN_OR:  for (unsigned b = 0; b < 64; ++b) r += (wide)((x >> b & 1) + (k >> b & 1) > 0) << b; break;
    case TISA_BIN_XOR: for (unsigned b = 0; b < 64; ++b) r += (wide)((x >> b & 1) != (k >> b & 1)) << b; break;
    case TISA_BIN_MULLO:
        for (unsigned b = 0; b < 64; ++b) if (k >> b & 1) r = (uint64_t)r + (wide)(x << b);
        break;
    case TISA_BIN_SADD_CHK: r = (wide)(int64_t)x + (int64_t)k; break;
    case TISA_BIN_SSUB_CHK: r = (wide)(int64_t)x - (int64_t)k; break;
    case TISA_BIN_SMUL_CHK: r = (wide)(int64_t)x * (int64_t)k; break;
    case TISA_BIN_SDIV: r = k ? (wide)(int64_t)x / (int64_t)k : -1; break;
    case TISA_BIN_SREM: r = k ? (wide)(int64_t)x % (int64_t)k : (int64_t)x; break;
    }
    if (tisa_bin_checked((uint8_t)op) && (r < INT64_MIN || r > INT64_MAX)) return false;
    *out = canonical(t, (uint64_t)r);
    return true;
}

/* Every operation, type and constant, from every register into every other and
 * into itself: d := s op k, and s is as before unless it is d. */
static void test_constants(void) {
    static const TcIsaValType types[] = {U64, U32Z, I32S, BOOL};
    size_t programs = 0, runs = 0;
    for (unsigned op = TISA_BIN_ADD; op <= TISA_BIN_SREM; ++op)
        for (unsigned ty = 0; ty < 4; ++ty)
            for (unsigned c = 0; c < NEDGES; ++c)
                for (uint8_t d = 1; d < TISA_NUM_VREGS; ++d)
                    for (uint8_t s = 1; s < TISA_NUM_VREGS; ++s) {
                        TcIsaValType t = types[ty];
                        uint64_t k = EDGES[c];
                        bool logic = op == TISA_BIN_AND || op == TISA_BIN_OR || op == TISA_BIN_XOR;
                        if (tisa_bin_checked((uint8_t)op) && t != U64) continue;
                        if (t == BOOL && (!logic || k > 1)) continue;
                        uint8_t p = 1;
                        while (p == d || p == s) ++p;
                        Program g = program(ALL(t == BOOL ? cmpk(TISA_CMP_NE, s, 1, 0) : mov(U64, s, 1),
                                                bink((TcIsaBinOp)op, t, d, s, k), base(p, 0),
                                                store(0, p, 0, d), store(0, p, 8, s), fired(d)), 1u << 1);
                        /* two values for every pair of registers; all of them when d is s, and for every eighth pair */
                        for (unsigned v = 0; v < NEDGES; v += d == s || (d * 11u + s + c) % 8 == 0 ? 1 : NEDGES / 2) {
                            uint64_t x = t == BOOL ? EDGES[v] != 0 : EDGES[v], want = 0;
                            bool fits = exact((TcIsaBinOp)op, t, x, k, &want);
                            clear_memory(0);
                            TcIsaOutcome o = run(&g, EDGES[v], 0, 0, 0, 0);
                            CHECK(o == (fits ? TISA_OUTCOME_FIRED : TISA_OUTCOME_OVERFLOW) &&
                                  mem.frame.ret_val == (fits ? want : TISA_OUTCOME_OVERFLOW),
                                  "operation %u: outcome %d, %" PRIx64 " for %" PRIx64 " and %" PRIx64, op, o,
                                  mem.frame.ret_val, x, k);
                            CHECK(!fits || (word_at(0, 0) == want && word_at(0, 8) == (d == s ? want : x)),
                                  "operation %u changes its operand", op);
                            ++runs;
                        }
                        done(&g);
                        ++programs;
                    }
    printf("PASS: constants as operands (%zu programs, %zu runs)\n", programs, runs);
}

/* Sums of sums: x + j + k, x + y + j + k and x - j + 8y + k, for every two
 * constants, each written only at the end. */
static void test_sums(void) {
    size_t runs = 0;
    for (unsigned j = 0; j < NEDGES; ++j)
        for (unsigned k = 0; k < NEDGES; ++k) {
            Program g = program(ALL(plus(3, 1, EDGES[j]), plus(3, 3, EDGES[k]),
                                    bin(TISA_BIN_ADD, U64, 4, 1, 2), plus(4, 4, EDGES[j]), plus(4, 4, EDGES[k]),
                                    shl(6, 2, 3), minus(5, 1, EDGES[j]), bin(TISA_BIN_ADD, U64, 5, 5, 6), plus(5, 5, EDGES[k]),
                                    base(7, 0), store(0, 7, 0, 3), store(0, 7, 8, 4), fired(5)), 1u << 1 | 1u << 2);
            for (unsigned v = 0; v < 4; ++v) {
                const uint64_t x = EDGES[(j + 7 * v) % NEDGES], y = EDGES[(k + 5 * v) % NEDGES];
                clear_memory(0);
                CHECK(run(&g, x, y, 0, 0, 0) == TISA_OUTCOME_FIRED && word_at(0, 0) == x + EDGES[j] + EDGES[k] &&
                      word_at(0, 8) == x + y + EDGES[j] + EDGES[k] && mem.frame.ret_val == x - EDGES[j] + 8 * y + EDGES[k], "a sum of sums");
                ++runs;
            }
            done(&g);
        }
    printf("PASS: sums of sums (%zu runs)\n", runs);
}

/* d := x op y for the operations whose native form has registers of its own,
 * from and into every register of a selection, with v2 and v8 (rdx and rax) read
 * behind it or not. */
static void test_operands(void) {
    static const uint8_t regs[] = {1, 2, 5, 8, 9, 10, 11};
    static const TcIsaBinOp ops[] = {TISA_BIN_SMUL_CHK, TISA_BIN_SDIV, TISA_BIN_SREM, TISA_BIN_MULLO};
    static const uint64_t corners[] = {0, 1, UINT64_MAX, (uint64_t)INT64_MIN, INT64_MAX, UINT64_C(1) << 31, UINT64_C(1) << 32,
                                       10, (uint64_t)-10, UINT64_C(0x123456789ABCDEF0), 3037000499};
    enum { N = sizeof regs, C = sizeof corners / sizeof corners[0] };
    size_t programs = 0, runs = 0;
    for (unsigned op = 0; op < 4; ++op)
        for (unsigned triple = 0; triple < N * N * N; ++triple)
            for (unsigned read = 0; read < 4; ++read) {
                uint8_t d = regs[triple % N], x = regs[triple / N % N], y = regs[triple / N / N];
                Stmt set2 = x == 2 || y == 2 ? NULL : imm(U64, 2, 222), set8 = x == 8 || y == 8 ? NULL : imm(U64, 8, 888);
                Program g = program(ALL(base(3, 0), load(0, x, 3, 0), load(0, y, 3, 8), set2, set8, bin(ops[op], U64, d, x, y),
                                        store(0, 3, 16, d), read & 1 ? store(0, 3, 24, 2) : NULL, read & 2 ? store(0, 3, 32, 8) : NULL,
                                        store(0, 3, 40, x), store(0, 3, 48, y), fired(d)), 0);
                for (unsigned v = 0; v < C * C; ++v) {
                    uint64_t a = x == y ? corners[v / C] : corners[v % C], b = corners[v / C], want = 0;
                    clear_memory(0);
                    set_word(0, 0, a);
                    set_word(0, 8, b);
                    bool fits = exact(ops[op], U64, a, b, &want);
                    TcIsaOutcome o = run(&g, 0, 0, 0, 0, 0);
                    CHECK(fits ? o == TISA_OUTCOME_FIRED && word_at(0, 16) == want && mem.frame.ret_val == want : o == TISA_OUTCOME_OVERFLOW,
                          "operation %d of %" PRIx64 " and %" PRIx64 ": %" PRIx64, ops[op], a, b, mem.frame.ret_val);
                    CHECK(!fits || ((d == 2 || !(read & 1) || word_at(0, 24) == (x == 2 ? a : y == 2 ? b : 222)) &&
                                    (d == 8 || !(read & 2) || word_at(0, 32) == (x == 8 ? a : y == 8 ? b : 888))),
                          "operation %d changes v2 or v8", ops[op]);
                    ++runs;
                }
                done(&g);
                ++programs;
            }
    printf("PASS: products, quotients and remainders in every register (%zu programs, %zu runs)\n", programs, runs);
}

static uint64_t state;
static uint64_t rnd(void) {
    uint64_t z = state += UINT64_C(0x9E3779B97F4A7C15);
    z = (z ^ z >> 30) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ z >> 27) * UINT64_C(0x94D049BB133111EB);
    return z ^ z >> 31;
}

/* Quotient and remainder by a constant: small ones, those beside the powers of
 * two, and others of every length, for words around their multiples. */
/* The same with every number of registers in use, each with a value of its own
 * that is read at the end, with and without an allowance. */
static void test_registers(void) {
    static const TcIsaBinOp ops[] = {TISA_BIN_SDIV, TISA_BIN_SREM, TISA_BIN_SMUL_CHK};
    size_t programs = 0;
    for (uint8_t n = 2; n < TISA_NUM_VREGS; ++n)
        for (unsigned way = 0; way < 12 * (unsigned)(n - 1) * (n - 1); ++way) {
            const TcIsaBinOp o = ops[way % 3];
            const bool pays = way / 3 % 2, fixed = way / 6 % 2;
            const uint8_t p = n, x = 1 + (uint8_t)(way / 12 % (n - 1u)), y = 1 + (uint8_t)(way / 12 / (n - 1u)), d = 1 + (uint8_t)((x + y + way) % (n - 1u));
            Stmt s = base(p, 1);
            for (uint8_t r = 1; r < n && r <= 8; ++r) s = seq(s, load(1, r, p, 8 * (r - 1)));
            for (uint8_t r = 9; r < n; ++r) s = seq(s, imm(U64, r, 1000 + r));
            if (pays) s = seq(s, fund(3));
            s = seq(s, fixed ? bink(o, U64, d, x, 1000003) : bin(o, U64, d, x, y));
            s = seq(s, base(p, 0));
            for (uint8_t r = 1; r < n && r <= 8; ++r) s = seq(s, store(0, p, 8 * (r - 1), r));
            for (uint8_t r = 9; r < n; ++r) s = seq(s, bin(TISA_BIN_ADD, U64, 1, 1, r));
            Program g = program(seq(s, fired(1)), 0);
            for (unsigned trial = 0; trial < 2; ++trial) {
                clear_memory(5);
                for (unsigned at = 0; at < SPAN; at += 8) set_word(1, at, trial ? 1000 * at + 7 : 0 - (uint64_t)(3 * at + 1));
                CHECK(run(&g, 0, 0, 0, 0, 0) == TISA_OUTCOME_FIRED, "%u registers", n);
            }
            done(&g);
            ++programs;
        }
    printf("PASS: division with every number of registers in use (%zu programs)\n", programs);
}

static void test_divisors(void) {
    size_t divisors = 0, runs = 0;
    state = 11;
    for (unsigned n = 0; n < 3000; ++n) {
        uint64_t k = n < 300 ? n : n < 300 + 3 * 64 ? (UINT64_C(1) << (n - 300) / 3) + (n - 300) % 3 - 1 : rnd() >> n % 64;
        if (n >= 1000 && n % 2) k = 0 - k;
        /* with the dividend as it is, and as a number that cannot be negative */
        Program g = program(ALL(bink(TISA_BIN_SDIV, U64, 3, 1, k), bink(TISA_BIN_SREM, U64, 4, 1, k),
                                ins((TcIsaInstr){.op = TISA_OP_SHIFT, .subop = TISA_SHIFT_SHRU, .ty = U64, .dst = 6, .src1 = 1, .bit_width = 1}),
                                bink(TISA_BIN_SDIV, U64, 7, 6, k), bink(TISA_BIN_SREM, U64, 9, 6, k), base(10, 0),
                                store(0, 10, 0, 3), store(0, 10, 8, 4), store(0, 10, 16, 7), store(0, 10, 24, 9), fired(1)), 1u << 1);
        for (unsigned v = 0; v < NEDGES + 40; ++v) {
            uint64_t x = v < NEDGES ? EDGES[v] : v < NEDGES + 30 ? (rnd() >> rnd() % 64) * k + v % 3 - 1 : rnd(), half = x >> 1, want[4];
            exact(TISA_BIN_SDIV, U64, x, k, &want[0]);
            exact(TISA_BIN_SREM, U64, x, k, &want[1]);
            exact(TISA_BIN_SDIV, U64, half, k, &want[2]);
            exact(TISA_BIN_SREM, U64, half, k, &want[3]);
            clear_memory(0);
            run(&g, x, 0, 0, 0, 0);
            for (unsigned w = 0; w < 4; ++w)
                CHECK(word_at(0, 8 * w) == want[w], "%" PRId64 " by %" PRId64 " (%u): %" PRId64, (int64_t)x, (int64_t)k, w, (int64_t)word_at(0, 8 * w));
            ++runs;
        }
        done(&g);
        ++divisors;
    }
    printf("PASS: quotients and remainders by constants (%zu divisors, %zu runs)\n", divisors, runs);
}

/* Constants stored in every width, through every pointer register: at a place
 * that is known to lie in the region, at one that a test of the length decides,
 * and through a pointer of which nothing is known. */
static void test_stored(void) {
    static const TcIsaMemWidth widths[] = {TISA_MEM_U8, TISA_MEM_U32, TISA_MEM_U64};
    size_t programs = 0, runs = 0;
    for (unsigned w = 0; w < 3; ++w)
        for (unsigned c = 0; c < NEDGES; ++c)
            for (uint8_t p = 1; p < TISA_NUM_VREGS; ++p)
                for (int kind = 0; kind < 3; ++kind) {
                    if (kind == 2 && p > 5) continue;
                    unsigned width = widths[w], at = kind == 0 ? 3 : 29;
                    TcIsaValType types[6] = {0};
                    uint8_t regions[6] = {0}, r = kind == 0 ? 0 : 2;
                    if (kind == 2) { types[p] = PTR; regions[p] = 2; }
                    Program g = {.prog = declare(ALL(kind == 2 ? NULL : base(p, r), storek(widths[w], r, p, (int32_t)at, EDGES[c]),
                                                     imm(U64, p == 6 ? 7 : 6, 1), fired(p == 6 ? 7 : 6)),
                                                 kind == 2 ? (uint16_t)(1u << p) : 0, types, regions)};
                    emit(&g);
                    for (uint64_t length = kind ? at : SPAN; length <= at + 8 || length == SPAN; ++length) {
                        uint64_t in[6] = {0};
                        unsigned char want[SPAN];
                        clear_memory(0);
                        set_length(r, length);
                        if (kind == 2) in[p] = (uint64_t)(uintptr_t)region(2);
                        memcpy(want, region(r), SPAN);
                        for (unsigned b = 0; b < width; ++b) want[at + b] = (unsigned char)(EDGES[c] >> 8 * b);
                        TcIsaOutcome o = run(&g, in[1], in[2], in[3], in[4], in[5]);
                        CHECK(length < at + width ? o == TISA_OUTCOME_INVALID_INPUT : o == TISA_OUTCOME_FIRED && !memcmp(region(r), want, SPAN),
                              "%" PRIx64 " stored in %u bytes", EDGES[c], width);
                        ++runs;
                    }
                    done(&g);
                    ++programs;
                }
    printf("PASS: constants stored (%zu programs, %zu runs)\n", programs, runs);
}

/* d := x & k, c := d = 0 or d <> 0, IF c: in every combination of types, of
 * registers that coincide, and of what is read behind the IF. */
static void test_bits(void) {
    static const uint64_t masks[] = {0, 1, 2, 7, 0x80, 0xFF, 0x100, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, UINT64_C(1) << 32, UINT64_C(1) << 63,
                                     UINT64_C(7) << 61, (uint64_t)-8, (uint64_t)INT64_C(-0x80000000), UINT64_C(0x8000000100000000)};
    static const TcIsaValType types[] = {U64, U32Z, I32S, BOOL};
    size_t programs = 0, runs = 0;
    for (unsigned m = 0; m < sizeof masks / sizeof masks[0]; ++m)
        for (unsigned form = 0; form < 4 * 3 * 2 * 2 * 2 * 4; ++form) {
            TcIsaValType t = types[form % 4], u = types[form / 4 % 3];
            bool differs = form / 12 % 2;
            uint8_t x = form % 5 ? 1 : 10, d = form / 24 % 2 ? x : 6, c = form / 48 % 2 ? d : 7;
            unsigned read = form / 96;
            if (t == BOOL && masks[m] > 1) continue;
            Stmt set = t == BOOL ? cmpk(TISA_CMP_NE, x, 1, 0) : mov(U64, x, 1);
            Program g = program(ALL(set, bink(TISA_BIN_AND, t, d, x, masks[m]),
                                    ins((TcIsaInstr){.op = TISA_OP_CMP, .subop = differs ? TISA_CMP_NE : TISA_CMP_EQ, .ty = u, .dst = c, .src1 = d, .bit_width = 1}),
                                    when(c, imm(U64, 5, 100), seq(imm(U64, 5, 200), read & 1 ? mov(U64, 8, d) : NULL)),
                                    base(9, 0), store(0, 9, 0, 5), read & 1 ? store(0, 9, 8, d) : NULL, read & 2 ? store(0, 9, 16, c) : NULL,
                                    store(0, 9, 24, x), fired(5)), 1u << 1);
            for (unsigned v = 0; v < 12; ++v) {
                uint64_t k = masks[m], w = v == 0 ? 0 : v == 1 ? k : v == 2 ? ~k : v == 3 ? k & (0 - k) : v == 4 ? k & ~(k & (0 - k)) : v < 8 ? EDGES[v * 3] : rnd();
                uint64_t from = t == BOOL ? w != 0 : w, got = canonical(t, from & k);
                bool zero = u == U64 ? got == 0 : (uint32_t)got == 0;
                clear_memory(0);
                CHECK(run(&g, w, 0, 0, 0, 0) == TISA_OUTCOME_FIRED && mem.frame.ret_val == (zero != differs ? 100 : 200),
                      "the bits %" PRIx64 " of %" PRIx64, k, from);
                ++runs;
            }
            done(&g);
            ++programs;
        }
    printf("PASS: tests of bits (%zu programs, %zu runs)\n", programs, runs);
}

/* ---- 2. The funded loop ------------------------------------------------------------- */

/* count: n and s come from region 0 and stay in v1 and v2. A pause writes them
 * back and returns REFUSED; the end returns s. */
static Stmt count_program(uint32_t units) {
    return ALL(base(3, 0), load(0, 1, 3, 0), load(0, 2, 3, 8),
               funded(units,
                      seq(is(4, 1, 0),
                          when(4, leave(), seq(bin(TISA_BIN_SADD_CHK, U64, 2, 2, 1), bink(TISA_BIN_SSUB_CHK, U64, 1, 1, 1)))),
                      ALL(store(0, 3, 0, 1), store(0, 3, 8, 2), ret(TISA_OUTCOME_REFUSED, 1))),
               fired(2));
}

/* n + (n - 1) + ... , k numbers */
static uint64_t sum_of(uint64_t n, uint64_t k) { return k ? k * n - k * (k - 1) / 2 : 0; }

static void test_count(void) {
    static const uint32_t prices[] = {1, 2, 127, 128, INT32_MAX, UINT32_C(1) << 31, UINT32_MAX};
    size_t runs = 0;
    for (unsigned q = 0; q < sizeof prices / sizeof prices[0]; ++q) {
        uint64_t u = prices[q];
        Program g = program(count_program(prices[q]), 0);
        /* Every number of steps with every allowance: nothing, one unit short of
           an entry, exactly an entry more; and with what was spent before. */
        for (uint64_t n = 0; n <= 12; ++n)
            for (uint64_t entries = 0; entries <= n + 2; ++entries)
                for (unsigned way = 0; way < 6; ++way) {
                    uint64_t left = entries * u + (way & 1 ? u - 1 : 0);
                    uint64_t used = way < 2 ? 0 : way < 4 ? 77 : UINT64_MAX - left;
                    clear_memory(used + left);
                    mem.frame.fuel_used = used;
                    set_word(0, 0, n);
                    TcIsaOutcome o = run(&g, 0, 0, 0, 0, 0);
                    uint64_t paid = left / u < n + 1 ? left / u : n + 1;
                    CHECK(mem.frame.fuel_used == used + paid * u, "count %" PRIu64 " has paid %" PRIu64, n, mem.frame.fuel_used - used);
                    if (left / u >= n + 1) CHECK(o == TISA_OUTCOME_FIRED && mem.frame.ret_val == sum_of(n, n), "count %" PRIu64, n);
                    else CHECK(o == TISA_OUTCOME_REFUSED && word_at(0, 0) == n - paid && word_at(0, 8) == sum_of(n, paid),
                               "count %" PRIu64 " paused after %" PRIu64, n, paid);
                    ++runs;
                }
        clear_memory(UINT64_MAX);                                  /* the largest allowance */
        set_word(0, 0, 9);
        CHECK(run(&g, 0, 0, 0, 0, 0) == TISA_OUTCOME_FIRED && mem.frame.ret_val == 45 && mem.frame.fuel_used == 10 * u, "count 9");
        done(&g);
    }

    /* Paused after `first` entries and then after every `later` more, resumed
       until the end: the same answer for the same number of entries. */
    Program g = program(count_program(1), 0);
    for (uint64_t n = 0; n <= 12; ++n)
        for (uint64_t first = 1; first <= n + 1; ++first)
            for (uint64_t later = 1; later <= n + 1; ++later) {
                uint64_t entries = 0;
                clear_memory(first);
                set_word(0, 0, n);
                for (;;) {
                    TcIsaOutcome o = run(&g, 0, 0, 0, 0, 0);
                    entries += mem.frame.fuel_used;
                    ++runs;
                    if (o == TISA_OUTCOME_FIRED) break;
                    CHECK(o == TISA_OUTCOME_REFUSED && mem.frame.fuel_used == mem.frame.fuel_budget, "a pause before its time");
                    mem.frame.fuel_budget = later;
                    mem.frame.fuel_used = 0;
                }
                CHECK(entries == n + 1 && mem.frame.ret_val == sum_of(n, n), "count %" PRIu64 " in pieces", n);
            }
    /* An overflow inside a turn ends the run; what the turn has paid stays paid. */
    clear_memory(100);
    set_word(0, 0, 3);
    set_word(0, 8, INT64_MAX - 4);
    CHECK(run(&g, 0, 0, 0, 0, 0) == TISA_OUTCOME_OVERFLOW && mem.frame.fuel_used == 2, "overflow in the second turn");
    done(&g);
    printf("PASS: count, paused and resumed at every entry (%zu runs)\n", runs);
}

/* The ways out of a loop: after v1 turns LEAVE (v2 = 0), RETURN (1) or none,
 * and three pauses: the empty one, FUND of an entry's price, and one that
 * comes to its end. v5 counts what has run. */
static void test_ways_out(void) {
    size_t runs = 0;
    for (int kind = 0; kind < 3; ++kind) {
        Stmt body = seq(is(4, 1, 0),
                        when(4, seq(is(4, 2, 0),
                                    when(4, seq(plus(5, 5, 100), leave()),
                                         seq(is(4, 2, 1), when(4, ret(TISA_OUTCOME_UNSUPPORTED, 5), plus(5, 5, 10))))),
                             seq(minus(1, 1, 1), plus(5, 5, 1))));
        Program g = program(ALL(imm(U64, 5, 0), funded(3, body, kind == 0 ? NULL : kind == 1 ? fund(3) : plus(5, 5, 1000)),
                                plus(5, 5, 10000), fired(5)), 1u << 1 | 1u << 2);
        for (uint64_t turns = 0; turns < 5; ++turns)
            for (uint64_t way = 0; way < 3; ++way)
                for (uint64_t left = 0; left < 24; ++left) {
                    uint64_t entries = left / 3;
                    bool out = way < 2 && entries > turns;         /* paid for the turn that ends the loop */
                    clear_memory(1000 + left);
                    mem.frame.fuel_used = 1000;
                    TcIsaOutcome o = run(&g, turns, way, 0, 0, 0);
                    uint64_t v = out ? turns : entries <= turns ? entries : turns + 10 * (entries - turns);
                    TcIsaOutcome want = TISA_OUTCOME_FIRED;
                    if (out && way == 1) want = TISA_OUTCOME_UNSUPPORTED;
                    else if (out) v += 10100;
                    else if (kind == 1) { want = TISA_OUTCOME_EXHAUSTED; v = TISA_OUTCOME_EXHAUSTED; }
                    else v += kind == 0 ? 10000 : 11000;
                    CHECK(o == want && mem.frame.ret_val == v && mem.frame.fuel_used == 1000 + 3 * (out ? turns + 1 : entries),
                          "pause %d, way %" PRIu64 " after %" PRIu64 " turns, %" PRIu64 " units: outcome %d, %" PRIu64,
                          kind, way, turns, left, o, mem.frame.ret_val);
                    ++runs;
                }
        done(&g);
    }
    printf("PASS: LEAVE, RETURN and three kinds of pause (%zu runs)\n", runs);
}

/* Ways out that do something first, in every kind of branch, and more ways out
 * in them; a counted loop in the body with a way out of the run. v1 counts down
 * from n and v2 up from 0; v6 starts at 100 for an odd n and at 0 for an even
 * one; v3 tells which way was taken. */
static void test_branches(void) {
    size_t runs = 0, taken[6] = {0};
    Stmt inner = seq(is(4, 2, 7), when(4, seq(imm(U64, 3, 30), when(5, leave(), seq(plus(3, 3, 1), leave()))),
                                       seq(cmpk(TISA_CMP_NE, 4, 1, 300), when(4, NULL, seq(imm(U64, 3, 40), fired(3))))));
    Stmt body = ALL(minus(1, 1, 1), plus(2, 2, 1), is(4, 1, 100),
                    when(4, seq(imm(U64, 3, 10), ret(TISA_OUTCOME_UNSUPPORTED, 3)), NULL),
                    cmpk(TISA_CMP_NE, 4, 1, 200), when(4, plus(6, 6, 2), seq(imm(U64, 3, 20), fired(3))),
                    counted(7, 8, 4, seq(is(4, 6, 12), when(4, ret(TISA_OUTCOME_REFUSED, 6), NULL))), inner);
    Program g = program(ALL(cmpk(TISA_CMP_ULT, 5, 1, 1000), imm(U64, 2, 0), bink(TISA_BIN_AND, U64, 6, 1, 1),
                            bink(TISA_BIN_MULLO, U64, 6, 6, 100), imm(U64, 8, 2), imm(U64, 3, 1),
                            funded(1, body, seq(imm(U64, 3, 50), fired(3))), bin(TISA_BIN_ADD, U64, 3, 3, 2), fired(3)), 1u << 1);
    for (uint64_t n = 0; n < 1300; ++n)
        for (uint64_t budget = 0; budget < 12; ++budget) {
            uint64_t left = budget, v1 = n, v2 = 0, v6 = n % 2 * 100, want = 0;
            TcIsaOutcome o = TISA_OUTCOME_FIRED;
            for (;;) {
                if (!left) { want = 50; ++taken[0]; break; }
                --left; --v1; ++v2;
                if (v1 == 100) { want = 10; o = TISA_OUTCOME_UNSUPPORTED; ++taken[1]; break; }
                if (v1 == 200) { want = 20; ++taken[2]; break; }
                v6 += 2;
                if (v6 == 12) { want = 12; o = TISA_OUTCOME_REFUSED; ++taken[3]; break; }
                if (v2 == 7) { want = (n < 1000 ? 30 : 31) + v2; ++taken[4]; break; }
                if (v1 == 300) { want = 40; ++taken[5]; break; }
            }
            clear_memory(budget);
            CHECK(run(&g, n, 0, 0, 0, 0) == o && mem.frame.ret_val == want && mem.frame.fuel_used == budget - left,
                  "from %" PRIu64 " with %" PRIu64 " units: %" PRIu64 " for %" PRIu64, n, budget, mem.frame.ret_val, want);
            ++runs;
        }
    done(&g);
    for (unsigned k = 0; k < 6; ++k) CHECK(taken[k], "way %u was never taken", k);
    printf("PASS: ways out in every kind of branch (%zu runs)\n", runs);
}

/* Loops in loops, held against the same loops in C. */
static void test_nested(void) {
    size_t runs = 0;
    /* A funded loop in a funded one: v5 counts n * m. The inner pause goes on
       behind the inner loop, where the outer one pays again. */
    Program g = program(ALL(imm(U64, 5, 0),
        funded(2, seq(is(4, 1, 0),
                      when(4, leave(), ALL(mov(U64, 3, 2),
                                           funded(1, seq(is(4, 3, 0), when(4, leave(), seq(plus(5, 5, 1), minus(3, 3, 1)))),
                                                  plus(5, 5, 1000)),
                                           minus(1, 1, 1)))),
               plus(5, 5, 1000000)), fired(5)), 1u << 1 | 1u << 2);
    for (uint64_t n = 0; n < 5; ++n)
        for (uint64_t m = 0; m < 5; ++m)
            for (uint64_t budget = 0; budget < 40; ++budget) {
                uint64_t left = budget, i = n, count = 0;
                for (;;) {
                    if (left < 2) { count += 1000000; break; }
                    left -= 2;
                    if (i == 0) break;
                    for (uint64_t j = m;; --j) {
                        if (left < 1) { count += 1000; break; }
                        left -= 1;
                        if (j == 0) break;
                        ++count;
                    }
                    --i;
                }
                clear_memory(budget);
                CHECK(run(&g, n, m, 0, 0, 0) == TISA_OUTCOME_FIRED && mem.frame.ret_val == count && mem.frame.fuel_used == budget - left,
                      "%" PRIu64 " times %" PRIu64 " with %" PRIu64 " units", n, m, budget);
                ++runs;
            }
    done(&g);

    /* A counted loop in a funded one, which itself pays; a funded loop in a
       counted one, which leaves it in some turns and pauses in others. */
    g = program(ALL(imm(U64, 5, 0),
        funded(1, seq(is(4, 1, 0),
                      when(4, leave(), seq(counted(3, 2, 8, seq(fund(2), bin(TISA_BIN_ADD, U64, 5, 5, 3))), minus(1, 1, 1)))),
               plus(5, 5, 1000)), fired(5)), 1u << 1 | 1u << 2);
    for (uint64_t n = 0; n < 4; ++n)
        for (uint64_t m = 0; m < 6; ++m)
            for (uint64_t budget = 0; budget < 40; ++budget) {
                uint64_t left = budget, count = 0;
                bool exhausted = false;
                for (uint64_t i = n;; --i) {
                    if (left < 1) { count += 1000; break; }
                    left -= 1;
                    if (i == 0) break;
                    for (uint64_t j = 0; j < m && !exhausted; ++j) {
                        if (left < 2) exhausted = true;
                        else { left -= 2; count += j; }
                    }
                    if (exhausted) break;
                }
                clear_memory(budget);
                TcIsaOutcome o = run(&g, n, m, 0, 0, 0);
                CHECK(o == (exhausted ? TISA_OUTCOME_EXHAUSTED : TISA_OUTCOME_FIRED) && mem.frame.fuel_used == budget - left &&
                      mem.frame.ret_val == (exhausted ? TISA_OUTCOME_EXHAUSTED : count),
                      "%" PRIu64 " turns of %" PRIu64 " with %" PRIu64 " units", n, m, budget);
                ++runs;
            }
    done(&g);

    g = program(ALL(imm(U64, 5, 0),
        counted(3, 2, 8, seq(mov(U64, 6, 3),
                             funded(3, seq(is(4, 6, 0), when(4, leave(), seq(plus(5, 5, 1), minus(6, 6, 1)))), plus(5, 5, 100)))),
        fired(5)), 1u << 2);
    for (uint64_t m = 0; m < 10; ++m)
        for (uint64_t budget = 0; budget < 60; ++budget) {
            uint64_t left = budget, count = 0;
            for (uint64_t i = 0; i < m; ++i)
                for (uint64_t j = i;; --j) {
                    if (left < 3) { count += 100; break; }
                    left -= 3;
                    if (j == 0) break;
                    ++count;
                }
            clear_memory(budget);
            TcIsaOutcome o = run(&g, 0, m, 0, 0, 0);
            CHECK(m > 8 ? o == TISA_OUTCOME_UNSUPPORTED && mem.frame.fuel_used == 0
                        : o == TISA_OUTCOME_FIRED && mem.frame.ret_val == count && mem.frame.fuel_used == budget - left,
                  "%" PRIu64 " turns with %" PRIu64 " units", m, budget);
            ++runs;
        }
    done(&g);
    printf("PASS: loops in loops, bodies that pay (%zu runs)\n", runs);
}

/* What the emitter knows about registers in front of a loop does not hold in
 * it when the body writes them, nor behind it on every way. */
static void test_facts(void) {
    /* A pointer that walks: turn i reads the word at 8i. */
    Program g = program(ALL(base(3, 2), imm(U64, 5, 0),
                            funded(1, ALL(load(2, 4, 3, 0), bin(TISA_BIN_ADD, U64, 5, 5, 4), addr(2, 3, 3, NO_REG, 0, 8)), NULL),
                            fired(5)), 0);
    for (uint64_t length = 0; length <= SPAN; length += 8)
        for (uint64_t turns = 0; turns <= 10; ++turns) {
            clear_memory(turns);
            for (unsigned at = 0; at < SPAN; at += 8) set_word(2, at, at + 1);
            set_length(2, length);
            TcIsaOutcome o = run(&g, 0, 0, 0, 0, 0);
            uint64_t sum = 0;
            for (uint64_t i = 0; i < turns; ++i) sum += 8 * i + 1;
            CHECK(turns <= length / 8 ? o == TISA_OUTCOME_FIRED && mem.frame.ret_val == sum : o == TISA_OUTCOME_INVALID_INPUT,
                  "%" PRIu64 " words of %" PRIu64 " bytes", turns, length);
        }
    done(&g);

    /* An index of one byte that becomes 2^61 in the body: times 8 it is 0 again
       modulo 2^64, and outside of the region as a number. */
    g = program(ALL(base(3, 1), load8(1, 1, 3, 0),
                    funded(1, ALL(addr(1, 4, 3, 1, 3, 0), load(1, 5, 4, 0), plus(1, 1, UINT64_C(1) << 61)), NULL),
                    addr(1, 4, 3, 1, 3, 0), fired(1)), 0);
    for (uint64_t turns = 0; turns < 3; ++turns) {
        clear_memory(turns);
        region(1)[0] = 2;
        CHECK(run(&g, 0, 0, 0, 0, 0) == (turns ? TISA_OUTCOME_INVALID_INPUT : TISA_OUTCOME_FIRED), "a wide index, %" PRIu64 " turns", turns);
    }
    done(&g);

    /* An index of one byte and a constant: 2 becomes 2^61 + 2 or 2^61. */
    static const struct { TcIsaBinOp op; uint64_t k; } widening[] = {
        {TISA_BIN_ADD, UINT64_C(1) << 61}, {TISA_BIN_SUB, UINT64_C(7) << 61}, {TISA_BIN_OR, UINT64_C(1) << 61},
        {TISA_BIN_XOR, UINT64_C(1) << 61}, {TISA_BIN_MULLO, UINT64_C(1) << 60}, {TISA_BIN_SADD_CHK, UINT64_C(1) << 61},
        {TISA_BIN_SSUB_CHK, UINT64_C(7) << 61}, {TISA_BIN_AND, 1},
    };
    for (unsigned k = 0; k < 8; ++k) {
        g = program(ALL(base(3, 1), load8(1, 1, 3, 0), bink(widening[k].op, U64, 1, 1, widening[k].k),
                        addr(1, 4, 3, 1, 3, 0), load(1, 5, 4, 0), fired(5)), 0);
        clear_memory(0);
        region(1)[0] = 2;
        CHECK(run(&g, 0, 0, 0, 0, 0) == (widening[k].op == TISA_BIN_AND ? TISA_OUTCOME_FIRED : TISA_OUTCOME_INVALID_INPUT),
              "a wide index by operation %d", widening[k].op);
        done(&g);
    }

    /* What a loop in the body writes, or its pause, the loop around has written:
       turn i reads the word at 8i. */
    for (int by_pause = 0; by_pause < 2; ++by_pause)
        for (int outer = 0; outer < 2; ++outer) {
            Stmt move = addr(2, 3, 3, NO_REG, 0, 8);
            Stmt turn = ALL(load(2, 4, 3, 0), bin(TISA_BIN_ADD, U64, 5, 5, 4),
                            by_pause ? funded(UINT32_MAX, NULL, move) : funded(1, seq(move, leave()), NULL));
            g = program(ALL(base(3, 2), imm(U64, 5, 0), outer ? counted(6, 1, 16, turn) : funded(1, turn, NULL), fired(5)), 1u << 1);
            for (uint64_t length = 0; length <= SPAN; length += 8)
                for (uint64_t turns = 0; turns <= 10; ++turns) {
                    clear_memory(turns * (!outer + !by_pause));
                    for (unsigned at = 0; at < SPAN; at += 8) set_word(2, at, at + 1);
                    set_length(2, length);
                    TcIsaOutcome o = run(&g, turns, 0, 0, 0, 0);
                    uint64_t sum = 0;
                    for (uint64_t i = 0; i < turns; ++i) sum += 8 * i + 1;
                    CHECK(turns <= length / 8 ? o == TISA_OUTCOME_FIRED && mem.frame.ret_val == sum : o == TISA_OUTCOME_INVALID_INPUT,
                          "%" PRIu64 " words of %" PRIu64 " bytes, moved in a loop's %s", turns, length, by_pause ? "pause" : "body");
                }
            done(&g);
        }

    /* The same where two ways leave the loop: the index is narrow on one. */
    g = program(ALL(base(3, 1), load8(1, 1, 3, 0),
                    funded(1, seq(is(4, 2, 0), when(4, leave(), seq(imm(U64, 1, UINT64_C(1) << 61), leave()))), ret(TISA_OUTCOME_REFUSED, 1)),
                    addr(1, 5, 3, 1, 3, 0), load(1, 5, 5, 0), fired(5)), 1u << 2);
    for (uint64_t way = 0; way < 2; ++way) {
        clear_memory(1);
        region(1)[0] = 1;
        set_word(1, 8, 42);
        TcIsaOutcome o = run(&g, 0, way, 0, 0, 0);
        CHECK(way ? o == TISA_OUTCOME_INVALID_INPUT : o == TISA_OUTCOME_FIRED && mem.frame.ret_val == 42, "a wide index on way %" PRIu64, way);
    }
    done(&g);

    /* The body has found the region long enough; the loop that did not run has not. */
    g = program(ALL(base(3, 2), funded(1, load(2, 4, 3, 8), NULL), load(2, 5, 3, 8), fired(5)), 0);
    for (uint64_t turns = 0; turns < 3; ++turns)
        for (uint64_t length = 0; length <= 24; length += 8) {
            clear_memory(turns);
            set_length(2, length);
            CHECK(run(&g, 0, 0, 0, 0, 0) == (length >= 16 ? TISA_OUTCOME_FIRED : TISA_OUTCOME_INVALID_INPUT), "%" PRIu64 " bytes", length);
        }
    done(&g);

    /* Nor has a way out what the pause would have found. */
    g = program(ALL(base(3, 2), funded(1, seq(is(4, 1, 0), when(4, seq(load(2, 5, 3, 8), leave()), minus(1, 1, 1))), load(2, 5, 3, 8)),
                    fired(5)), 1u << 1);
    for (uint64_t entries = 0; entries < 5; ++entries)
        for (uint64_t length = 0; length <= 24; length += 8) {
            clear_memory(entries);
            set_length(2, length);
            CHECK(run(&g, 2, 0, 0, 0, 0) == (length >= 16 ? TISA_OUTCOME_FIRED : TISA_OUTCOME_INVALID_INPUT), "%" PRIu64 " bytes", length);
        }
    done(&g);

    /* Behind the loop the pointer is where one of two ways has left it, and the
       pause sees it where the last turn has. */
    g = program(ALL(base(3, 2), base(6, 2),
                    funded(1, seq(is(4, 1, 0),
                                  when(4, seq(is(4, 2, 0), when(4, leave(), seq(addr(2, 3, 6, NO_REG, 0, 48), leave()))),
                                       seq(minus(1, 1, 1), addr(2, 3, 3, NO_REG, 0, 16)))),
                           seq(load(2, 5, 3, 32), ret(TISA_OUTCOME_REFUSED, 5))),
                    load(2, 5, 3, 16), fired(5)), 1u << 1 | 1u << 2);
    for (uint64_t turns = 0; turns < 5; ++turns)
        for (uint64_t way = 0; way < 2; ++way)
            for (uint64_t entries = 0; entries < 6; ++entries) {
                clear_memory(entries);
                for (unsigned at = 0; at < SPAN; at += 8) set_word(2, at, at + 1);
                TcIsaOutcome o = run(&g, turns, way, 0, 0, 0);
                bool out = entries > turns;
                uint64_t at = out ? (way ? 48 : 16 * turns) + 16 : 16 * entries + 32;
                CHECK(at + 8 > SPAN ? o == TISA_OUTCOME_INVALID_INPUT
                                    : o == (out ? TISA_OUTCOME_FIRED : TISA_OUTCOME_REFUSED) && mem.frame.ret_val == at + 1,
                      "the word at %" PRIu64, at);
            }
    done(&g);

    /* Two pointers into one region change places, one word further each time;
       after the first and the third time both are written. */
    Stmt swap = ALL(mov(PTR, 5, 3), addr(2, 3, 4, NO_REG, 0, 8), addr(2, 4, 5, NO_REG, 0, 8)), both = seq(store(0, 6, 0, 3), store(0, 6, 8, 4));
    g = program(ALL(base(3, 2), addr(2, 4, 3, NO_REG, 0, 24), base(6, 0), both, swap, both, swap, swap, both,
                    load(2, 1, 3, 0), load(2, 2, 4, 0), store(0, 6, 8, 2), fired(1)), 0);
    clear_memory(0);
    for (unsigned at = 0; at < SPAN; at += 8) set_word(2, at, at);
    CHECK(run(&g, 0, 0, 0, 0, 0) == TISA_OUTCOME_FIRED && mem.frame.ret_val == 48 && word_at(0, 8) == 24, "two pointers that change places");
    done(&g);

    /* The Bool of a compare that the next IF tests is written for whoever reads
       it later: behind the loop, in the next turn, in the pause. */
    g = program(ALL(imm(BOOL, 4, 0), funded(1, seq(is(4, 1, 0), when(4, leave(), minus(1, 1, 1))), ret(TISA_OUTCOME_REFUSED, 4)),
                    fired(4)), 1u << 1);
    for (uint64_t entries = 0; entries < 5; ++entries) {
        clear_memory(entries);
        TcIsaOutcome o = run(&g, 3, 0, 0, 0, 0);
        CHECK(entries > 3 ? o == TISA_OUTCOME_FIRED && mem.frame.ret_val == 1 : o == TISA_OUTCOME_REFUSED && mem.frame.ret_val == 0,
              "the Bool behind the loop, %" PRIu64 " entries", entries);
    }
    done(&g);
    g = program(ALL(imm(BOOL, 4, 1), imm(U64, 2, 1), imm(U64, 3, 100), imm(U64, 5, 0),
                    funded(1, ALL(pick(U64, 6, 4, 2, 3), bin(TISA_BIN_ADD, U64, 5, 5, 6), is(4, 1, 0),
                                  when(4, NULL, minus(1, 1, 1))), NULL),
                    fired(5)), 1u << 1);
    for (uint64_t turns = 0; turns < 8; ++turns) {
        clear_memory(turns);                     /* turn 1 sees 1; turns 2 to 4 see 0; the later ones 1 */
        CHECK(run(&g, 3, 0, 0, 0, 0) == TISA_OUTCOME_FIRED &&
              mem.frame.ret_val == (turns == 0 ? 0 : turns <= 4 ? 1 + 100 * (turns - 1) : 301 + (turns - 4)),
              "the Bool in the next turn: %" PRIu64 " after %" PRIu64, mem.frame.ret_val, turns);
    }
    done(&g);
    g = program(ALL(imm(BOOL, 4, 1), funded(1, seq(cmpk(TISA_CMP_ULT, 4, 1, 2), when(4, NULL, minus(1, 1, 1))), ret(TISA_OUTCOME_REFUSED, 4))), 1u << 1);
    for (uint64_t turns = 0; turns < 6; ++turns) {
        clear_memory(turns);
        CHECK(run(&g, 4, 0, 0, 0, 0) == TISA_OUTCOME_REFUSED && mem.frame.ret_val == (turns == 0 || turns > 3), "the Bool in the pause");
    }
    done(&g);
    printf("PASS: what is known in front of a loop, in it and behind it\n");
}

/* An address by an index in every form: small and wide indexes, every scale,
 * offsets on both sides, a pointer that is the region's base or has been moved,
 * and every length around what it needs. */
static void test_indexes(void) {
    static const uint64_t far[] = {UINT64_C(1) << 60, UINT64_C(1) << 61, UINT64_C(1) << 63, UINT64_MAX, UINT64_MAX - 7, UINT64_MAX / 8, UINT64_MAX / 8 + 1};
    size_t programs = 0, runs = 0;
    for (unsigned way = 0; way < 3 * 4 * 5 * 3 * 2; ++way) {
        const uint8_t from = (uint8_t)(way % 3), s = (uint8_t)(way / 3 % 4);
        const int32_t disp = 8 * ((int32_t)(way / 12 % 5) - 2), at = 8 * (int32_t)(way / 60 % 3);
        const bool twice = way / 180;                /* the same index again, a little further */
        Program g = program(ALL(base(3, 2), from == 1 ? addr(2, 3, 3, NO_REG, 0, 8) : NULL,
                                from == 2 ? addr(2, 3, 3, 2, 0, 0) : NULL,
                                addr(2, 4, 3, 1, s, disp), load(2, 6, 4, at), store(2, 4, at, 1),
                                twice ? seq(addr(2, 4, 3, 1, s, disp + 8), load(2, 7, 4, 0)) : imm(U64, 7, 0), bin(TISA_BIN_ADD, U64, 6, 6, 7), fired(6)),
                            1u << 1 | 1u << 2);
        for (uint64_t length = 0; length <= SPAN; length += 8)
            for (unsigned k = 0; k < 20 + sizeof far / sizeof far[0]; ++k) {
                clear_memory(0);
                for (unsigned b = 0; b < SPAN; b += 8) set_word(2, b, b + 1);
                set_length(2, length);
                (void)run(&g, k < 20 ? k : far[k - 20], from == 2 ? 8 * (k % 3) : 0, 0, 0, 0);
                ++runs;
            }
        done(&g);
        ++programs;
    }
    /* What is known of an index in one region says nothing about another. */
    for (unsigned first = 0; first < 2; ++first) {
        Stmt here = seq(addr(0, 4, 3, 1, 0, 16), addr(0, 4, 4, NO_REG, 0, -16)), there = seq(addr(2, 6, 5, 1, 0, 8), addr(2, 6, 6, NO_REG, 0, -8));
        Program g = program(ALL(base(3, 0), base(5, 2), first ? seq(here, there) : seq(there, here), load(0, 7, 4, 8), load(2, 8, 6, 0), bin(TISA_BIN_ADD, U64, 8, 8, 7), fired(8)), 1u << 1);
        for (uint64_t length = 0; length <= SPAN; length += 8)
            for (uint64_t shorter = 16; shorter <= SPAN; shorter += 8)
                for (uint64_t x = 0; x <= SPAN; x += 8) {
                    clear_memory(0);
                    set_length(2, length); set_length(0, shorter);
                    (void)run(&g, x, 0, 0, 0, 0);
                    ++runs;
                }
        done(&g);
        ++programs;
    }
    printf("PASS: addresses by an index (%zu programs, %zu runs)\n", programs, runs);
}

/* Random programs about the words of regions: indexes that are moved, summed, loaded and
 * overwritten, compared with the size of a region in every way, before accesses at a place
 * behind them, in branches and in loops. The indexes stand at the end of a region, at the
 * end of what bytes can be counted, and at the end of what a word can say. */
enum { FIRST_INDEX = 1, INDEXES = 4, WORD_TEMP = 5, WORD_SIZE = 6, WORD_AT = 7, WORD_VALUE = 8, WORD_COND = 9, WORD_ALL = 10 };
static Stmt word_steps(unsigned n);
static Stmt word_index(uint8_t d) {
    const uint8_t x = (uint8_t)(FIRST_INDEX + rnd() % INDEXES);
    switch (rnd() % 6) {
    case 0: return mov(U64, d, x);
    case 1: return ins((TcIsaInstr){.op = TISA_OP_SHIFT, .ty = U64, .dst = d, .src1 = x, .subop = TISA_SHIFT_SHRU, .bit_width = 3});
    case 2: return imm(U64, d, rnd() % 10);
    case 3: return bink(TISA_BIN_AND, U64, d, x, rnd() % 2 ? 7 : UINT64_MAX >> 3);
    default: return plus(d, x, rnd() % 5 ? rnd() % 6 : EDGES[rnd() % NEDGES]);
    }
}
/* What was compared last. What follows is mostly about this. */
static struct { uint8_t x, region; unsigned steps; } focus;
static Stmt word_access(void) {
    const bool near = rnd() % 8;
    const uint8_t r = near ? focus.region : (uint8_t)(rnd() % REGIONS), x = near ? focus.x : (uint8_t)(FIRST_INDEX + rnd() % INDEXES);
    /* up to the last word that was asked for, and sometimes one or two behind it */
    const unsigned steps = near ? (unsigned)(rnd() % (focus.steps + (rnd() % 8 ? 1 : 3))) : (unsigned)(rnd() % 3);
    const uint8_t y = steps || rnd() % 2 ? WORD_TEMP : x;
    const unsigned more = y == x ? 0 : (unsigned)(rnd() % (steps + 1)), rest = steps - (y == x ? 0 : more), split = (unsigned)(rnd() % (rest + 1));
    Stmt index = y == x ? NULL : plus(y, x, more);
    /* the index is overwritten when only the sum is read any more */
    if (index && rnd() % 5 == 0) index = seq(index, word_index(x));
    Stmt at = seq(base(WORD_AT, r), addr(r, WORD_AT, WORD_AT, y, 3, 8 * (int32_t)split));
    const int32_t disp = 8 * (int32_t)(rest - split);
    Stmt does = r == 1 || rnd() % 2 ? seq(load(r, WORD_VALUE, WORD_AT, disp), bin(TISA_BIN_XOR, U64, WORD_ALL, WORD_ALL, WORD_VALUE)) : store(r, WORD_AT, disp, rnd() % 2 ? x : WORD_ALL);
    Stmt all = seq(at, does);
    return index ? seq(index, all) : all;
}
static Stmt word_test(unsigned n) {
    static const TcIsaCmpCond how[] = {TISA_CMP_ULT, TISA_CMP_ULT, TISA_CMP_ULT, TISA_CMP_ULE, TISA_CMP_ULE, TISA_CMP_SLT, TISA_CMP_SLE, TISA_CMP_EQ, TISA_CMP_NE};
    const uint8_t r = (uint8_t)(rnd() % REGIONS), x = (uint8_t)(FIRST_INDEX + rnd() % INDEXES), y = rnd() % 4 ? WORD_TEMP : x;
    const unsigned steps = y == x ? 0 : (unsigned)(rnd() % 6);
    const bool around = rnd() % 10 == 0;          /* the size on the left */
    Stmt size = seq(frame_word(U64, WORD_SIZE, 16 * r + 8), ins((TcIsaInstr){.op = TISA_OP_SHIFT, .ty = U64, .dst = WORD_SIZE, .src1 = WORD_SIZE,
                                                                       .subop = TISA_SHIFT_SHRU, .bit_width = rnd() % 10 ? 3 : 2}));
    Stmt test = ins((TcIsaInstr){.op = TISA_OP_CMP, .ty = U64, .dst = WORD_COND, .src1 = around ? WORD_SIZE : y, .src2 = around ? y : WORD_SIZE,
                                 .subop = how[rnd() % (sizeof how / sizeof how[0])]});
    Stmt sum = y == x ? NULL : plus(y, x, steps), before = sum ? rnd() % 2 ? seq(sum, size) : seq(size, sum) : size;
    /* sometimes an index is another one when the branch begins */
    Stmt between = rnd() % 4 ? NULL : word_index(rnd() % 2 ? x : (uint8_t)(FIRST_INDEX + rnd() % INDEXES));
    focus.x = x; focus.region = r; focus.steps = steps;
    Stmt yes = word_steps(2 + n / 2), no = rnd() % 3 ? NULL : word_steps(0);
    Stmt branch = when(WORD_COND, yes, no);
    return seq(seq(before, test), between ? seq(between, branch) : branch);
}
static Stmt word_steps(unsigned n) {
    Stmt all = word_access();
    while (n--) {
        const unsigned k = (unsigned)(rnd() % 10);
        all = seq(all, k < 6 ? word_access() : k < 8 ? word_test(n) : word_index((uint8_t)(FIRST_INDEX + rnd() % INDEXES)));
    }
    return all;
}
static void test_words(void) {
    static const uint64_t far[] = {UINT64_C(1) << 60, (UINT64_C(1) << 61) - 1, UINT64_C(1) << 61, UINT64_C(1) << 63, UINT64_MAX, UINT64_MAX - 1, UINT64_MAX - 3, UINT64_MAX / 8 + 1};
    size_t runs = 0, fired_runs = 0;
    for (unsigned k = 0; k < 30000; ++k) {
        const bool looped = k % 2;
        Stmt end = fired(WORD_ALL), steps = seq(word_test(2), word_test(2 + (unsigned)(rnd() % 3)));
        Program g = program(ALL(imm(U64, WORD_TEMP, 0), imm(U64, WORD_SIZE, 0), imm(U64, WORD_VALUE, 0), imm(U64, WORD_ALL, 0), imm(TISA_TYPE_BOOL, WORD_COND, 0), base(WORD_AT, 0),
                                looped ? funded(1, seq(steps, base(WORD_AT, 0)), imm(U64, WORD_TEMP, 1)) : steps, end), 0x1E);
        for (unsigned n = 0; n < 12; ++n) {
            uint64_t in[4];
            clear_memory(looped ? rnd() % 4 : 0);
            for (unsigned r = 0; r < REGIONS; ++r) for (unsigned b = 0; b < SPAN; b += 8) set_word(r, b, rnd() % 3 ? rnd() % 9 : far[rnd() % 8]);
            set_length(2, 8 * (rnd() % 9) + (rnd() % 4 ? 0 : rnd() % 8) * (rnd() % 9 < 8));
            if (mem.frame.s2_len > SPAN) set_length(2, SPAN);
            set_length(0, 16 + 8 * (rnd() % 7));
            for (unsigned i = 0; i < 4; ++i) in[i] = rnd() % 4 ? rnd() % 9 : far[rnd() % 8];
            fired_runs += run(&g, in[0], in[1], in[2], in[3], 0) == TISA_OUTCOME_FIRED;
            ++runs;
        }
        done(&g);
    }
    CHECK(fired_runs > runs / 20, "only %zu of %zu runs came to their end", fired_runs, runs);
    printf("PASS: words of regions (30000 programs, %zu runs, %zu to the end)\n", runs, fired_runs);
}

static char (*paths_of(const TcIsaProgram *p, const TcIsaX86 *code))[256];

/* One statement in several places means in each what it says. */
static void test_shared(void) {
    /* The Bool of a compare is overwritten behind the first place and returned
       behind the second. */
    Stmt test = seq(is(4, 1, 0), when(4, imm(U64, 2, 5), NULL));
    Program g = program(ALL(test, imm(BOOL, 4, 0), test, fired(4)), 1u << 1 | 1u << 2);
    for (uint64_t x = 0; x < 2; ++x) {
        clear_memory(0);
        CHECK(run(&g, x, 7, 0, 0, 0) == TISA_OUTCOME_FIRED && mem.frame.ret_val == !x, "the Bool of a compare that stands twice");
    }
    done(&g);
    /* An IF behind which the Bool of another compare is read in its second place only. */
    Stmt choice = when(5, plus(1, 1, 1), plus(1, 1, 2));
    static const TcIsaValType types[6] = {[1] = U64, [2] = U64, [3] = U64, [5] = BOOL};
    static const uint8_t regions[6] = {0};
    g = (Program){.prog = declare(ALL(choice, cmpk(TISA_CMP_ULT, 4, 2, 7), choice, base(6, 0), store(0, 6, 0, 1), fired(4)), 0x2E, types, regions)};
    emit(&g);
    for (uint64_t x = 5; x < 9; ++x)
        for (uint64_t c = 0; c < 2; ++c) {
            clear_memory(0);
            CHECK(run(&g, 100, x, 0, 0, c) == TISA_OUTCOME_FIRED && mem.frame.ret_val == (x < 7) && word_at(0, 0) == (c ? 102 : 104), "an IF that stands twice");
        }
    done(&g);
    /* A load reads through the loop's index in one place, which the loop's entry
       can decide, and through a pointer that walks in the other. */
    for (int first = 0; first < 2; ++first) {
        Stmt read = load(2, 6, 7, 0), sum = bin(TISA_BIN_ADD, U64, 5, 5, 6);
        Stmt by_index = ALL(addr(2, 7, 3, 8, 3, 0), read, sum);
        Stmt by_walk = ALL(addr(2, 9, 9, NO_REG, 0, 8), mov(PTR, 7, 9), read, sum);
        g = program(ALL(base(3, 2), mov(PTR, 9, 3), imm(U64, 5, 0),
                        counted(8, 1, 100, first ? seq(by_index, by_walk) : seq(by_walk, by_index)), fired(5)), 1u << 1);
        for (uint64_t words = 0; words <= 8; ++words)
            for (uint64_t turns = 0; turns <= 9; ++turns) {
                clear_memory(0);
                for (unsigned at = 0; at < SPAN; at += 8) set_word(2, at, at + 1);
                set_length(2, 8 * words);
                uint64_t want = 0;
                for (uint64_t k = 0; k < turns; ++k) want += 8 * k + 1 + 8 * (k + 1) + 1;
                TcIsaOutcome o = run(&g, turns, 0, 0, 0, 0);
                CHECK(turns && turns >= words ? o == TISA_OUTCOME_INVALID_INPUT : o == TISA_OUTCOME_FIRED && mem.frame.ret_val == want,
                      "%" PRIu64 " turns over %" PRIu64 " words", turns, words);
            }
        done(&g);
    }

    /* Every span names the place that it realizes: in a sequence, in a branch
       that is laid behind the loop, in both copies of a counted loop. (An
       exclusive or is an instruction of its own wherever it stands; a sum can
       be part of another one.) */
    Stmt flip = bink(TISA_BIN_XOR, U64, 1, 1, 7), out = seq(flip, seq(flip, leave()));
    Stmt turn = ALL(addr(0, 7, 3, 8, 3, 0), load(0, 6, 7, 0), flip, flip);
    g = program(ALL(base(3, 0), is(4, 1, 3), imm(U64, 2, 2),
                    funded(1, seq(flip, seq(is(4, 1, 24), when(4, out, seq(flip, counted(8, 2, 4, turn))))), seq(flip, fired(1))),
                    flip, fired(1)), 1u << 1);
    clear_memory(9);
    CHECK(run(&g, 3, 0, 0, 0, 0) == TISA_OUTCOME_FIRED, "the shared exclusive or");
    char (*paths)[256] = paths_of(&g.prog, &g.code);
    static const char *const wanted[] = {"1.1.1.0.1.0", "1.1.1.0.0.0", "1.1.1.0.0.1.1.2.0", "F1.1.1.0.0.1.1.2.1.0.1.1.0", "F1.1.1.0.0.1.1.2.1.0.1.1.1",
                                         "1.1.1.0.0.1.1.2.1.0.1.1.0", "1.1.1.0.0.1.1.2.1.0.1.1.1", "1.1.1.0.0.1.1.1.0", "1.1.1.0.0.1.1.1.1.0", "1.1.1.1.0"};
    unsigned seen = 0;                               /* in the order in which the code to run has them */
    for (size_t k = 0; k < g.code.nspans && writer == tisa_x86_emit_fast; ++k)
        if (g.code.spans[k].stmt == flip) {
            CHECK(seen < 10 && g.code.spans[k].fast == (wanted[seen][0] == 'F') && !strcmp(paths[k], wanted[seen] + g.code.spans[k].fast),
                  "place %u is %s%s", seen, g.code.spans[k].fast ? "F" : "", paths[k]);
            ++seen;
        }
    CHECK(seen == (writer == tisa_x86_emit_fast ? 10 : 0), "%u places of the exclusive or", seen);
    free(paths);
    done(&g);
    printf("PASS: one statement in several places\n");
}

/* A later entry is refused exactly when a first one with the same frame, words
 * and arguments is. */
static void test_entries(void) {
    static const TcIsaValType types[6] = {[1] = U64, [2] = BOOL, [3] = PTR, [4] = U32Z, [5] = I32S};
    static const uint8_t regions[6] = {[3] = 2};
    const TcIsaProgram p = declare(fired(1), 0x3E, types, regions);
    TcIsaLayout known = {0};
    uint64_t regs[TISA_NUM_VREGS] = {0};
    size_t valid = 0, runs = 400000;
    state = 99;
    for (size_t k = 0; k < runs; ++k) {
        if (k % 16 == 0) {                          /* a valid entry, from which each following one differs a little more */
            clear_memory(rnd() % 100);
            regs[0] = (uint64_t)(uintptr_t)&mem.frame;
            regs[1] = rnd(); regs[2] = rnd() % 2; regs[3] = (uint64_t)(uintptr_t)region(2) + rnd() % (SPAN + 1);
            regs[4] = rnd() >> 32; regs[5] = (uint64_t)(int64_t)(int32_t)rnd();
        } else if (rnd() % 3 == 0) {
            const uint64_t at = (uint64_t)(uintptr_t)region((unsigned)(rnd() % 3)), frame = (uint64_t)(uintptr_t)&mem.frame;
            const uint64_t words[] = {0, 1, 8, 16, SPAN, SPAN + 8, UINT64_MAX, INT64_MAX, at, at + 8, at - 8, at + 1, frame, frame - 8, frame + 144, frame + 200};
            const uint64_t w = words[rnd() % (sizeof words / sizeof words[0])];
            const unsigned what = (unsigned)(rnd() % 14);
            if (what < 6) memcpy((unsigned char *)&mem.frame + 8 * what, &w, 8);
            else if (what < 12) regs[what - 6] = w;
            else if (what == 12) mem.frame.fuel_used = w; else mem.frame.fuel_budget = w;
        }
        const bool first = tisa_entry_valid(&p, &mem.frame, regs);
        CHECK(tisa_entry_valid_again(&p, &mem.frame, regs, &known) == first, "entry %zu: %d at first", k, first);
        valid += first;
    }
    nodes_used = 0;
    printf("PASS: a later entry is checked as the first (%zu entries, %zu valid)\n", runs, valid);
}

/* ---- 3. Admission ----------------------------------------------------------------------- */

static void refused(Stmt root, const char *label) {
    TcIsaProgram p = declare(root, 1u << 1 | 1u << 2, NULL, NULL);
    TcIsaX86 code;
    char err[256] = "";
    CHECK(!tisa_admit(&p, NULL, err, sizeof err) && err[0], "admitted: %s", label);
    CHECK(!writer(&p, &code, err, sizeof err), "emitted: %s", label);
    nodes_used = 0;
}
static TcIsaAdmission admitted(Stmt root, const char *label) {
    TcIsaProgram p = declare(root, 1u << 1 | 1u << 2, NULL, NULL);
    TcIsaAdmission out;
    char err[256] = "";
    CHECK(tisa_admit(&p, &out, err, sizeof err), "refused: %s: %s", label, err);
    nodes_used = 0;
    return out;
}

static void test_admission(void) {
    /* Where LEAVE may stand. */
    refused(seq(leave(), fired(1)), "LEAVE outside of a loop");
    refused(seq(funded(1, seq(leave(), plus(1, 1, 1)), NULL), fired(1)), "LEAVE before the end of the body");
    refused(seq(funded(1, seq(seq(is(3, 1, 0), when(3, leave(), NULL)), plus(1, 1, 1)), NULL), fired(1)), "LEAVE in an IF before the end");
    refused(seq(funded(1, counted(3, 2, 4, leave()), NULL), fired(1)), "LEAVE in a counted loop's body");
    refused(ALL(imm(BOOL, 4, 1), funded(1, early(3, 2, 4, 4, leave()), NULL), fired(1)), "LEAVE in an early loop's body");
    refused(seq(funded(1, NULL, leave()), fired(1)), "LEAVE in the pause");
    refused(seq(funded(1, funded(1, NULL, leave()), NULL), fired(1)), "LEAVE in the pause of a loop at the end of a loop");
    refused(seq(counted(3, 2, 4, leave()), fired(1)), "LEAVE of a counted loop alone");
    admitted(seq(funded(1, leave(), NULL), fired(1)), "a body that is LEAVE");
    admitted(seq(funded(1, ALL(plus(1, 1, 1), is(3, 1, 0), when(3, seq(plus(2, 2, 1), leave()), when(3, NULL, leave()))), NULL), fired(1)),
             "LEAVE at the end of branches");
    admitted(seq(counted(3, 2, 4, funded(1, leave(), NULL)), fired(1)), "LEAVE of a loop in a counted loop's body");
    admitted(seq(funded(1, NULL, funded(2, leave(), NULL)), fired(1)), "LEAVE of a loop in the pause");

    /* Units, and what is locked by a loop around. */
    refused(seq(funded(0, leave(), NULL), fired(1)), "entries of zero units");
    admitted(seq(funded(UINT32_MAX, leave(), NULL), fired(1)), "the largest price");
    refused(seq(counted(3, 2, 4, funded(1, seq(plus(3, 3, 1), leave()), NULL)), fired(1)), "a body that writes the index around it");
    refused(seq(counted(3, 2, 4, funded(1, leave(), imm(U64, 2, 0))), fired(1)), "a pause that writes the bound around it");

    /* Every path ends in RETURN: behind the loop there is one when LEAVE or the pause goes there. */
    admitted(funded(1, plus(1, 1, 1), fired(1)), "no way behind the loop");
    refused(funded(1, plus(1, 1, 1), NULL), "the empty pause goes on behind the loop");
    refused(funded(1, leave(), fired(1)), "LEAVE goes on behind the loop");

    /* Types: every entry has those in front of the loop that the body keeps. */
    refused(seq(funded(1, imm(U64, 3, 0), plus(1, 3, 1)), fired(1)), "a pause that reads what only the body writes");
    refused(ALL(funded(1, seq(imm(U64, 3, 0), leave()), NULL), fired(3)), "behind the loop, what the pause has not written");
    admitted(ALL(funded(1, seq(imm(U64, 3, 0), leave()), fired(1)), fired(3)), "behind the loop, when the pause does not go there");
    admitted(ALL(funded(1, seq(imm(U64, 3, 0), leave()), imm(U64, 3, 1)), fired(3)), "behind the loop, when both ways have written it");
    refused(ALL(imm(BOOL, 3, 0), funded(1, seq(plus(2, 2, 1), when(3, leave(), imm(U64, 3, 7))), NULL), fired(1)),
            "an IF on what a turn makes a number");
    refused(ALL(funded(1, seq(is(3, 1, 0), when(3, leave(), seq(imm(U64, 3, 7), leave()))), fired(1)), when(3, fired(1), fired(2))),
            "an IF behind the loop on what one way leaves as a number");
    admitted(ALL(funded(1, seq(is(3, 1, 0), when(3, leave(), seq(imm(BOOL, 3, 1), leave()))), fired(1)), when(3, fired(1), fired(2))),
             "an IF behind the loop on a Bool of both ways");
    refused(ALL(base(3, 0), funded(1, seq(load(0, 4, 3, 0), mov(U64, 3, 4)), NULL), fired(1)), "a pointer that a turn makes a number");
    refused(ALL(base(3, 0), funded(1, seq(load(0, 4, 3, 0), base(3, 1)), NULL), fired(1)), "a pointer that changes its region");

    /* The bound on what a run pays, and the points where it does. */
    TcIsaAdmission a = admitted(ALL(fund(3), imm(BOOL, 4, 0), counted(3, 2, 4, seq(fund(5), imm(U32Z, 4, 2))), fired(1)), "FUND in a counted loop");
    CHECK(a.max_receipt_fits && a.max_receipt == 23 && a.fund_points == 2, "bound %" PRIu64 ", %u points", a.max_receipt, a.fund_points);
    a = admitted(ALL(imm(BOOL, 4, 0), funded(1, seq(fund(5), imm(U32Z, 4, 2)), NULL), fired(1)), "a funded loop");
    CHECK(!a.max_receipt_fits && a.max_receipt == UINT64_MAX && a.fund_points == 2, "bound %" PRIu64 ", %u points", a.max_receipt, a.fund_points);
    a = admitted(seq(counted(3, 2, 4, funded(1, leave(), NULL)), fired(1)), "a funded loop in a counted one");
    CHECK(!a.max_receipt_fits, "a bound for a funded loop in a counted one");

    /* Constants. */
    refused(seq(bink(TISA_BIN_AND, BOOL, 3, 1, 1), fired(1)), "a Bool of a number and a constant");
    refused(ALL(is(3, 1, 0), bink(TISA_BIN_XOR, BOOL, 3, 3, 2), fired(1)), "a Bool constant above 1");
    refused(ALL(is(3, 1, 0), bink(TISA_BIN_ADD, BOOL, 3, 3, 1), fired(1)), "a sum as a Bool");
    refused(seq(bink(TISA_BIN_ADD, U64, 3, 4, 1), fired(1)), "a constant beside an unset register");
    refused(seq(bink(TISA_BIN_ADD, PTR, 3, 1, 1), fired(1)), "a pointer from a constant");
    refused(seq(bink(TISA_BIN_SADD_CHK, U32Z, 3, 1, 1), fired(1)), "a checked sum of 32 bits");
    refused(seq(bin(TISA_BIN_SMUL_CHK, I32S, 3, 1, 2), fired(1)), "a checked product of 32 bits");
    refused(ALL(is(3, 1, 0), bin(TISA_BIN_SREM, BOOL, 3, 3, 3), fired(1)), "a remainder as a Bool");
    refused(seq(bin((TcIsaBinOp)(TISA_BIN_SREM + 1), U64, 3, 1, 2), fired(1)), "an operation that there is not");
    admitted(seq(bin(TISA_BIN_SREM, U32Z, 3, 1, 2), fired(3)), "a remainder of 32 bits");
    refused(seq(bink(TISA_BIN_SADD_CHK, U64, 0, 1, 1), fired(1)), "a sum into v0");
    admitted(ALL(is(3, 1, 0), bink(TISA_BIN_XOR, BOOL, 3, 3, 1), when(3, fired(1), fired(2))), "not of a Bool");
    printf("PASS: admission\n");
}

/* ---- 4. Text -------------------------------------------------------------------------------- */

static char *text_of(const TcIsaProgram *p, TcIsaTextStyle style, size_t *len) {
    char *text = NULL;
    FILE *f = open_memstream(&text, len);
    CHECK(f && tisa_print_program(f, style, p), "no text");
    fclose(f);
    return text;
}

static bool same_instr(const TcIsaInstr *x, const TcIsaInstr *y) {
    if (x->op != y->op) return false;
    switch (x->op) {
    case TISA_OP_IMM: return x->ty == y->ty && x->dst == y->dst && x->imm64 == y->imm64;
    case TISA_OP_MOV: return x->ty == y->ty && x->dst == y->dst && x->src1 == y->src1;
    case TISA_OP_BIN: case TISA_OP_CMP:
        return x->ty == y->ty && x->subop == y->subop && x->dst == y->dst && x->src1 == y->src1 &&
               !x->bit_width == !y->bit_width && (x->bit_width ? x->imm64 == y->imm64 : x->src2 == y->src2);
    case TISA_OP_SHIFT: return x->ty == y->ty && x->subop == y->subop && x->dst == y->dst && x->src1 == y->src1 && x->bit_width == y->bit_width;
    case TISA_OP_EXTRACT: return x->ty == y->ty && x->dst == y->dst && x->src1 == y->src1 && x->scale_lg2 == y->scale_lg2 && x->bit_width == y->bit_width;
    case TISA_OP_SELECT: return x->ty == y->ty && x->dst == y->dst && x->src1 == y->src1 && x->src2 == y->src2 && x->src3 == y->src3;
    case TISA_OP_ADDR: return x->region_id == y->region_id && x->dst == y->dst && x->src1 == y->src1 && x->src2 == y->src2 &&
                              x->scale_lg2 == y->scale_lg2 && x->disp32 == y->disp32;
    case TISA_OP_LOAD: return x->ty == y->ty && x->subop == y->subop && x->region_id == y->region_id && x->dst == y->dst &&
                              (x->region_id == TISA_REGION_FRAME || x->src1 == y->src1) && x->disp32 == y->disp32;
    case TISA_OP_STORE: return x->subop == y->subop && x->region_id == y->region_id && x->src1 == y->src1 && x->disp32 == y->disp32 &&
                               !x->bit_width == !y->bit_width && (x->bit_width ? x->imm64 == y->imm64 : x->src2 == y->src2);
    }
    return false;
}
static bool same_stmt(Stmt x, Stmt y) {
    if (!x || !y) return x == y;
    if (x->kind != y->kind) return false;
    switch (x->kind) {
    case TISA_CTRL_INSTR: return same_instr(&x->u.instr, &y->u.instr);
    case TISA_CTRL_SEQ: return same_stmt(x->u.seq.first, y->u.seq.first) && same_stmt(x->u.seq.second, y->u.seq.second);
    case TISA_CTRL_IF: return x->u.if_cond.cond_reg == y->u.if_cond.cond_reg && same_stmt(x->u.if_cond.then_branch, y->u.if_cond.then_branch) &&
                              same_stmt(x->u.if_cond.else_branch, y->u.if_cond.else_branch);
    case TISA_CTRL_COUNT_LOOP: return x->u.count_loop.idx_reg == y->u.count_loop.idx_reg && x->u.count_loop.bound_reg == y->u.count_loop.bound_reg &&
                                      x->u.count_loop.max_iters == y->u.count_loop.max_iters && same_stmt(x->u.count_loop.body, y->u.count_loop.body);
    case TISA_CTRL_EARLY_EXIT_LOOP:
        return x->u.early_exit_loop.idx_reg == y->u.early_exit_loop.idx_reg && x->u.early_exit_loop.bound_reg == y->u.early_exit_loop.bound_reg &&
               x->u.early_exit_loop.cont_reg == y->u.early_exit_loop.cont_reg && x->u.early_exit_loop.max_iters == y->u.early_exit_loop.max_iters &&
               same_stmt(x->u.early_exit_loop.body, y->u.early_exit_loop.body);
    case TISA_CTRL_RETURN: return x->u.ret.outcome == y->u.ret.outcome && x->u.ret.ret_reg == y->u.ret.ret_reg;
    case TISA_CTRL_FUND: return x->u.fund.units == y->u.fund.units;
    case TISA_CTRL_FUNDED_LOOP: return x->u.funded_loop.units == y->u.funded_loop.units && same_stmt(x->u.funded_loop.body, y->u.funded_loop.body) &&
                                       same_stmt(x->u.funded_loop.pause, y->u.funded_loop.pause);
    case TISA_CTRL_LEAVE: return true;
    }
    return false;
}

static int by_text(const void *x, const void *y) { return strcmp(*(char *const *)x, *(char *const *)y); }

/* The path of every span, which leads to its statement; no instruction's place
 * is named twice, in the checked copy or in the unchecked one ("F"). */
static char (*paths_of(const TcIsaProgram *p, const TcIsaX86 *code))[256] {
    static char *named[2][4096];
    char (*paths)[256] = calloc(code->nspans, 256);
    CHECK(paths && tisa_span_paths(p, code, paths) == code->nspans, "the path of a span does not lead to its statement");
    for (int fast = 0; fast < 2; ++fast) {
        size_t n = 0;
        for (size_t k = 0; k < code->nspans; ++k)
            if (code->spans[k].stmt && code->spans[k].stmt->kind == TISA_CTRL_INSTR && code->spans[k].fast == fast && n < 4096)
                named[fast][n++] = paths[k];
        qsort(named[fast], n, sizeof named[fast][0], by_text);
        for (size_t k = 1; k < n; ++k) CHECK(strcmp(named[fast][k - 1], named[fast][k]), "the place %s is named twice", named[fast][k]);
    }
    return paths;
}

/* The program printed and loaded in both styles is the same program, with the
 * same text and, unless a statement stands in several places of it (which it
 * does not after loading), the same image with the same paths. */
static bool shares;
static void check_text(const Program *g) {
    for (int style = TISA_TEXT_HOL; style <= TISA_TEXT_SEXPR; ++style) {
        size_t len, again;
        char *text = text_of(&g->prog, (TcIsaTextStyle)style, &len);
        TisaProgram loaded;
        TisaTextError why;
        TcIsaX86 code;
        char err[256];
        if (!tisa_parse(text, len, (TcIsaTextStyle)style, &loaded, &why)) {
            tisa_print_text_error(stderr, text, &why);
            CHECK(false, "the loader refuses what the printer writes");
        }
        char *back = text_of(&loaded.prog, (TcIsaTextStyle)style, &again);
        CHECK(len == again && !memcmp(text, back, len), "another text: %s\n%s", text, back);
        CHECK(same_stmt(g->prog.root, loaded.prog.root), "another program: %s", text);
        CHECK(writer(&loaded.prog, &code, err, sizeof err), "%s: %s", err, text);
        CHECK(shares || (code.len == g->code.len && !memcmp(code.bytes, g->code.bytes, code.len)), "another image: %s", text);
        char (*mine)[256] = paths_of(&g->prog, &g->code), (*theirs)[256] = paths_of(&loaded.prog, &code);
        CHECK(shares || (code.nspans == g->code.nspans && !memcmp(mine, theirs, 256 * code.nspans)), "other paths: %s", text);
        free(mine); free(theirs);
        tisa_x86_free(&code);
        tisa_program_free(&loaded);
        free(text); free(back);
    }
}

static void test_text(void) {
    Program g = program(seq(funded(4294967295u, seq(is(3, 1, 0), when(3, leave(), bink(TISA_BIN_SSUB_CHK, U64, 1, 1, UINT64_MAX))),
                                   funded(1, leave(), fund(7))), fired(1)), 1u << 1);
    size_t len;
    char *text = text_of(&g.prog, TISA_TEXT_HOL, &len);
    CHECK(!strcmp(text, "(TProg [(2,16,8); (1,16,8); (2,0,8)] [(1,TyU64,0)] (TSeq (TFundedLoop 4294967295 (TSeq (TInstr (TCmp CondEq TyU64 3 1 "
                        "(OpImm (word 0)))) (TIf 3 TLeave (TInstr (TBinImm BinSSubChk TyU64 1 1 (word 18446744073709551615))))) "
                        "(TFundedLoop 1 TLeave (TFund 7))) (TReturn 1 1)))"), "%s", text);
    free(text);
    text = text_of(&g.prog, TISA_TEXT_SEXPR, &len);
    CHECK(!strcmp(text, "(TProg ((2 16 8) (1 16 8) (2 0 8)) ((1 TyU64 0)) (TSeq (TFundedLoop 4294967295 (TSeq (TInstr (TCmp CondEq TyU64 3 1 "
                        "(OpImm 0))) (TIf 3 TLeave (TInstr (TBinImm BinSSubChk TyU64 1 1 18446744073709551615)))) "
                        "(TFundedLoop 1 TLeave (TFund 7))) (TReturn 1 1)))"), "%s", text);
    free(text);
    check_text(&g);
    char (*paths)[256] = paths_of(&g.prog, &g.code);
    bool body = false, pause = false;           /* the body is child 0 of the loop, the pause child 1 */
    for (size_t k = 0; k < g.code.nspans; ++k) { body |= !strcmp(paths[k], "0.0.1"); pause |= !strcmp(paths[k], "0.1.1"); }
    CHECK(body && pause, "the paths of a loop's body and pause");
    free(paths);
    done(&g);

    static const char *const wrong[] = {
        "(TProg () ((1 TyU64 0)) (TSeq (TInstr (TBinImm BinSAddChk TyU32Z 1 1 1)) (TReturn 1 1)))",
        "(TProg () ((1 TyU64 0)) (TSeq (TInstr (TBinImm BinAdd TyU64 1 1 18446744073709551616)) (TReturn 1 1)))",
        "(TProg () ((1 TyU64 0)) (TSeq (TInstr (TBinImm BinAdd TyU64 1 1 (OpImm 3))) (TReturn 1 1)))",
        "(TProg () ((1 TyU64 0)) (TSeq (TInstr (TBinImm BinAdd TyU64 1 1)) (TReturn 1 1)))",
        "(TProg () ((1 TyU64 0)) (TSeq (TInstr (TStoreImm 8 0 1 0 -1)) (TReturn 1 1)))",
        "(TProg () ((1 TyU64 0)) (TSeq (TFundedLoop 4294967296 TSkip TSkip) (TReturn 1 1)))",
        "(TProg () ((1 TyU64 0)) (TSeq (TFundedLoop 1 TSkip) (TReturn 1 1)))",
        "(TProg () ((1 TyU64 0)) (TSeq (TFundedLoop 1 (TLeave) TSkip) (TReturn 1 1)))",
        "(TProg () ((1 TyU64 0)) (TSeq (TFundedLoop 1 TLeaves TSkip) (TReturn 1 1)))",
    };
    for (unsigned k = 0; k < sizeof wrong / sizeof wrong[0]; ++k) {
        TisaProgram loaded;
        TisaTextError why;
        CHECK(!tisa_parse(wrong[k], strlen(wrong[k]), TISA_TEXT_SEXPR, &loaded, &why), "loaded: %s", wrong[k]);
    }
    printf("PASS: printed and loaded in both styles\n");
}

/* Every operation with a constant, the checked products, and division. */
static Stmt operations_program(void) {
    return ALL(base(3, 0), load(0, 1, 3, 0), load(0, 2, 3, 8), bin(TISA_BIN_SMUL_CHK, U64, 4, 1, 2), bink(TISA_BIN_SMUL_CHK, U64, 4, 4, 3),
               bink(TISA_BIN_SADD_CHK, U64, 4, 4, 1), bink(TISA_BIN_SSUB_CHK, U64, 4, 4, UINT64_MAX), bin(TISA_BIN_SDIV, U64, 5, 1, 2),
               bink(TISA_BIN_SDIV, U64, 5, 5, 7), bin(TISA_BIN_SREM, U64, 6, 1, 2), bink(TISA_BIN_SREM, U64, 6, 6, 10), plus(7, 1, 5),
               minus(7, 7, 6), bink(TISA_BIN_AND, U64, 7, 7, 255), bink(TISA_BIN_OR, U64, 7, 7, 1), bink(TISA_BIN_XOR, U64, 7, 7, 4),
               bink(TISA_BIN_MULLO, U64, 7, 7, 9), bink(TISA_BIN_SREM, U32Z, 8, 7, 1000), storek(TISA_MEM_U64, 0, 3, 0, UINT64_MAX),
               storek(TISA_MEM_U32, 0, 3, 8, 5), fired(8));
}

/* The standard input has the texts of count and of the program above in quotes,
 * one on a line, as the library in MeTTa makes them: in both styles they are
 * those of the programs built here. */
static void test_input(void) {
    const TcIsaProgram programs[] = {declare(count_program(1), 0, NULL, NULL), declare(operations_program(), 0, NULL, NULL)};
    char line[8192];
    unsigned read = 0;
    while (fgets(line, sizeof line, stdin)) {
        char *end = strrchr(line, '"');
        TcIsaTextStyle style;
        if (line[0] != '"' || end == line) continue;
        size_t n = (size_t)(end - line - 1), len;
        CHECK(read < 4 && tisa_detect_style(line + 1, n, &style) && style == (read % 2 ? TISA_TEXT_SEXPR : TISA_TEXT_HOL), "not expected: %s", line);
        char *text = text_of(&programs[read / 2], style, &len);
        CHECK(n == len && !memcmp(line + 1, text, n), "the library writes\n%.*s\nand the printer\n%s", (int)n, line + 1, text);
        free(text);
        ++read;
    }
    CHECK(read == 4, "%u texts of 4", read);
    printf("PASS: programs written in MeTTa have the same text in both styles\n");
}

/* ---- 5. Random programs ------------------------------------------------------------------------ */

static unsigned below(unsigned n) { return (unsigned)(rnd() % n); }
static bool chance(unsigned percent) { return below(100) < percent; }
static uint64_t some_word(void) {
    unsigned k = below(16);
    return k < 7 ? below(9) : k < 8 ? below(100) : k < 14 ? EDGES[below(NEDGES)] : rnd();
}

/* What the generator knows where the next statement goes. Admission decides in
 * the end; this keeps most of what is generated admissible. */
typedef struct { TcIsaValType type[TISA_NUM_VREGS]; uint8_t region[TISA_NUM_VREGS]; } Types;
typedef struct {
    Types    now;
    Types    kept;          /* the types that the loop around needs again at its next entry */
    Types   *behind;        /* where LEAVE goes, or NULL where it cannot stand */
    bool    *left;          /* a LEAVE has gone there */
    uint16_t locked;        /* registers that may not be written */
    uint8_t  index;         /* of the counted loop around, or 0 */
    bool     dead;          /* nothing comes here */
    bool     resumable;     /* only what a pause can save, and nothing that depends on the allowance */
    bool     dear;          /* prices near 2^32 */
} Gen;

static Types met(const Types *x, const Types *y) {
    Types m = *x;
    for (unsigned r = 0; r < TISA_NUM_VREGS; ++r) {
        TcIsaValType a = x->type[r], b = y->type[r];
        if (a == b && (a != PTR || x->region[r] == y->region[r])) continue;
        m.type[r] = !a || !b ? TISA_TYPE_UNINIT : a == BOOL && b != U64 && b != PTR ? b : b == BOOL && a != U64 && a != PTR ? a : U64;
    }
    return m;
}

/* A register that may become a value of type t, or NO_REG. */
static uint8_t target(const Gen *g, TcIsaValType t, uint8_t in) {
    uint8_t found[TISA_NUM_VREGS], n = 0;
    bool any = !g->resumable && chance(3);
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r)
        if (!(g->locked & (1u << r)) && (any || !g->kept.type[r] || (g->kept.type[r] == t && (t != PTR || g->kept.region[r] == in))))
            found[n++] = r;
    return n ? found[below(n)] : NO_REG;
}
/* A register that holds a value: of type t, or of any type for UNINIT. */
static uint8_t source(const Gen *g, TcIsaValType t) {
    uint8_t found[TISA_NUM_VREGS], n = 0;
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r)
        if (g->now.type[r] && (!t || g->now.type[r] == t)) found[n++] = r;
    return n ? found[below(n)] : NO_REG;
}
static Stmt gives(Gen *g, uint8_t d, TcIsaValType t, uint8_t in, Stmt s) {
    g->now.type[d] = t;
    g->now.region[d] = in;
    return s;
}

static Stmt random_instr(Gen *g) {
    static const TcIsaValType integers[] = {U64, U64, U64, U32Z, I32S};
    TcIsaValType t = integers[below(5)];
    uint8_t x = source(g, TISA_TYPE_UNINIT), y = source(g, TISA_TYPE_UNINIT), b = source(g, BOOL), p = source(g, PTR), d;
    switch (below(13)) {
    case 0: case 1: {
        if (chance(20)) t = BOOL;
        if ((d = target(g, t, 0)) == NO_REG) return NULL;
        return gives(g, d, t, 0, imm(t, d, t == BOOL ? below(2) : canonical(t, some_word())));
    }
    case 2:
        if (x == NO_REG) return NULL;
        t = chance(50) ? g->now.type[x] : t;
        if ((d = target(g, t, g->now.region[x])) == NO_REG) return NULL;
        return gives(g, d, t, g->now.region[x], mov(t, d, x));
    case 3: case 4: case 5: {                         /* arithmetic, mostly with a constant */
        unsigned op = below(11);
        if (tisa_bin_checked((uint8_t)op)) t = U64;
        if (b != NO_REG && chance(15)) {
            uint8_t c = source(g, BOOL);
            op = TISA_BIN_AND + below(3);
            if ((d = target(g, BOOL, 0)) == NO_REG) return NULL;
            return gives(g, d, BOOL, 0, chance(70) ? bink((TcIsaBinOp)op, BOOL, d, b, below(2)) : bin((TcIsaBinOp)op, BOOL, d, b, c));
        }
        if (x == NO_REG || (d = target(g, t, 0)) == NO_REG) return NULL;
        return gives(g, d, t, 0, chance(70) ? bink((TcIsaBinOp)op, t, d, x, some_word()) : bin((TcIsaBinOp)op, t, d, x, y));
    }
    case 6: {
        if (x == NO_REG || (d = target(g, t, 0)) == NO_REG) return NULL;
        TcIsaInstr i = {.op = TISA_OP_SHIFT, .subop = (uint8_t)below(3), .ty = t, .dst = d, .src1 = x, .bit_width = (uint8_t)below(t == U64 ? 64 : 32)};
        if (chance(40)) i = (TcIsaInstr){.op = TISA_OP_EXTRACT, .ty = t, .dst = d, .src1 = x, .scale_lg2 = (uint8_t)below(32), .bit_width = (uint8_t)(1 + below(32))};
        return gives(g, d, t, 0, ins(i));
    }
    case 7: {
        if (x == NO_REG || (d = target(g, BOOL, 0)) == NO_REG) return NULL;
        return gives(g, d, BOOL, 0, ins((TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)below(6), .ty = t, .dst = d, .src1 = x, .src2 = y,
                                                      .bit_width = chance(60), .imm64 = some_word()}));
    }
    case 8:
        if (b == NO_REG || (d = target(g, t, 0)) == NO_REG) return NULL;
        return gives(g, d, t, 0, pick(t, d, b, x, y));
    case 9: {                                         /* a pointer: a region's own, moved, or indexed */
        uint8_t q = (uint8_t)(g->resumable ? 1 + below(2) : below(REGIONS));
        if (p == NO_REG || chance(30)) return (d = target(g, PTR, q)) == NO_REG ? NULL : gives(g, d, PTR, q, base(d, q));
        q = g->now.region[p];
        if ((d = target(g, PTR, q)) == NO_REG) return NULL;
        if (g->index && d != p && chance(50))
            return gives(g, d, PTR, q, addr(q, d, p, g->index, (uint8_t)below(4), 8 * ((int)below(4) - 1)));
        if (chance(50)) return gives(g, d, PTR, q, addr(q, d, p, NO_REG, 0, 8 * ((int)below(5) - 1)));
        uint8_t i = target(g, U64, 0);
        if (i == NO_REG || i == p || x == NO_REG) return NULL;
        g->now.type[i] = U64;
        Stmt small = bink(TISA_BIN_AND, U64, i, x, chance(90) ? 3 : 15);
        return gives(g, d, PTR, q, seq(small, addr(q, d, p, i, (uint8_t)below(4), 8 * ((int)below(4) - 1))));
    }
    case 10: case 11: {
        static const uint8_t widths[] = {TISA_MEM_U64, TISA_MEM_U64, TISA_MEM_U32, TISA_MEM_U8};
        if (p == NO_REG) return NULL;
        uint8_t q = g->now.region[p], w = widths[below(4)];
        int32_t at = chance(80) ? 8 * (int)below(6) : (int)below(66) - 1;
        if (q != 1 && x != NO_REG && chance(40))
            return ins((TcIsaInstr){.op = TISA_OP_STORE, .ty = U64, .subop = w, .region_id = q, .src1 = p, .src2 = x, .disp32 = at,
                                    .bit_width = chance(40), .imm64 = some_word()});
        if (w == TISA_MEM_U8 && chance(30)) t = BOOL;
        if ((d = target(g, t, 0)) == NO_REG) return NULL;
        return gives(g, d, t, 0, ins((TcIsaInstr){.op = TISA_OP_LOAD, .ty = t, .subop = w, .region_id = q, .dst = d, .src1 = p, .disp32 = at}));
    }
    default:                                          /* a length, or what the allowance is and was */
        if ((d = target(g, U64, 0)) == NO_REG) return NULL;
        return gives(g, d, U64, 0, frame_word(U64, d, g->resumable || chance(50) ? 40 : chance(50) ? 160 : 168));
    }
}

static Stmt random_block(Gen *g, unsigned depth);
static Stmt seen[16];              /* statements of this program, to stand in a second place */
static unsigned nseen;
static bool may_share;

static uint32_t some_price(const Gen *g) {
    static const uint32_t cheap[] = {1, 1, 1, 2, 3, 10}, dear[] = {INT32_MAX, UINT32_C(1) << 31, UINT32_MAX};
    return g->dear ? dear[below(3)] : cheap[below(6)];
}

static Stmt random_leave(Gen *g) {
    if (!g->dead) { *g->behind = *g->left ? met(g->behind, &g->now) : g->now; *g->left = true; }
    g->dead = true;
    return leave();
}

/* g is a place at the end of its block exactly when g->behind is set. */
static Stmt new_stmt(Gen *g, unsigned depth) {
    unsigned k = below(100);
    if (depth && k < 22) {                            /* IF, mostly behind the compare that it tests */
        uint8_t c = source(g, BOOL), x = source(g, TISA_TYPE_UNINIT), d = target(g, BOOL, 0);
        Stmt test = NULL;
        if (x != NO_REG && d != NO_REG && (c == NO_REG || chance(75))) {
            uint8_t bits = target(g, U64, 0);
            bool some = bits != NO_REG && chance(30);        /* of its bits, else the whole register */
            if (some) test = gives(g, bits, U64, 0, bink(TISA_BIN_AND, U64, bits, x, chance(60) ? 1 + below(9) : some_word()));
            test = seq(test, gives(g, d, BOOL, 0, ins((TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)below(some ? 3 : 6), .ty = U64,
                                                                   .dst = d, .src1 = some ? bits : x, .bit_width = 1, .imm64 = some ? 0 : below(6)})));
            c = d;
        }
        if (c == NO_REG) return NULL;
        Gen yes = *g, no = *g;
        Stmt a = chance(15) ? NULL : g->behind && chance(30) ? random_leave(&yes) : random_block(&yes, depth - 1);
        Stmt b = chance(35) ? NULL : g->behind && chance(20) ? random_leave(&no) : random_block(&no, depth - 1);
        if (!yes.dead) g->now = no.dead ? yes.now : met(&yes.now, &no.now); else g->now = no.now;
        g->dead = yes.dead && no.dead;
        return seq(test, when(c, a, b));
    }
    if (depth && k < 36 && !g->resumable) {           /* a funded loop */
        uint32_t units = some_price(g);
        Types behind;
        bool left = false;
        Gen in = *g, out = *g;
        in.kept = g->now;
        in.behind = &behind; in.left = &left;
        Stmt body = chance(3) ? NULL : random_block(&in, depth - 1);
        out.behind = NULL;
        Stmt pause = chance(50) ? NULL : chance(15) ? fund(units) : random_block(&out, depth - 1);
        if (left) { g->now = out.dead ? behind : met(&behind, &out.now); g->dead |= false; }
        else { g->now = out.now; g->dead |= out.dead; }
        return funded(units, body, pause);
    }
    if (depth && k < 46) {                            /* a counted loop of a few turns, or an early one */
        bool stops = chance(40);
        uint8_t n = target(g, U64, 0), x = target(g, U64, 0), c = stops ? target(g, BOOL, 0) : NO_REG;
        if (n == NO_REG || x == NO_REG || n == x || (stops && c == NO_REG) || (stops && (c == n || c == x))) return NULL;
        g->now.type[n] = g->now.type[x] = U64;
        if (stops) g->now.type[c] = BOOL;
        Gen in = *g;
        in.kept = g->now;
        in.behind = NULL;
        in.locked |= (uint16_t)(1u << n | 1u << x);
        in.index = x;
        uint32_t cap = 2 + below(8);
        Stmt bound = imm(U64, n, below(5)), body = random_block(&in, depth - 1);
        return stops ? ALL(bound, imm(BOOL, c, 1), early(x, n, c, cap, body)) : seq(bound, counted(x, n, cap, body));
    }
    if (k < 48 && !g->resumable) return fund(some_price(g));
    if (k < 52) {
        uint8_t x = source(g, TISA_TYPE_UNINIT);
        if (x == NO_REG) return NULL;
        g->dead = true;
        return ret((TcIsaOutcome)below(3), x);
    }
    if (g->behind && k < 62) return random_leave(g);
    return random_instr(g);
}

static void retype(Gen *g, Stmt s) {
    if (s && s->kind == TISA_CTRL_SEQ) { retype(g, s->u.seq.first); retype(g, s->u.seq.second); }
    if (!s || s->kind != TISA_CTRL_INSTR || s->u.instr.op == TISA_OP_STORE) return;
    const TcIsaInstr *i = &s->u.instr;
    (void)gives(g, i->dst, i->op == TISA_OP_CMP ? BOOL : i->ty,
                i->region_id == TISA_REGION_FRAME ? (uint8_t)(i->disp32 / 16) : i->region_id, s);
}
static Stmt random_stmt(Gen *g, unsigned depth) {
    if (may_share && nseen && chance(4)) {
        Stmt s = seen[below(nseen < 16 ? nseen : 16)];
        shares = true;
        retype(g, s);
        return s;
    }
    Stmt s = new_stmt(g, depth);
    if (s && chance(50)) seen[nseen++ % 16] = s;
    return s;
}

static Stmt tree(const Stmt *s, unsigned n) {         /* any nesting of SEQs; the last statement stays last */
    if (n == 1) return s[0];
    unsigned cut = 1 + below(n - 1);
    return seq(tree(s, cut), tree(s + cut, n - cut));
}
static Stmt random_block(Gen *g, unsigned depth) {
    Stmt s[8];
    unsigned n = 1 + below(depth ? 7 : 4);
    Types *behind = g->behind;
    for (unsigned k = 0; k < n; ++k) {
        g->behind = k + 1 == n ? behind : NULL;
        s[k] = random_stmt(g, depth);
    }
    g->behind = behind;
    return tree(s, n);
}

/* The registers that are in use go to region 0, but for some, and one is returned. */
static Stmt random_end(const Gen *g) {
    uint8_t result = source(g, TISA_TYPE_UNINIT), p = 1 + (uint8_t)below(TISA_NUM_VREGS - 1);
    if (result == NO_REG) return seq(imm(U64, 6, 1), fired(6));
    if (p == result) p = p == 1 ? 2 : 1;
    Stmt s = base(p, 0);
    int32_t at = 0;
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r)
        if (g->now.type[r] && r != p && at < SPAN && chance(80)) { s = seq(s, store(0, p, at, r)); at += 8; }
    return seq(s, fired(result));
}

static void random_memory(void) {
    static const uint64_t lengths[] = {0, 8, 16, 24, 40, 64, 64, 64};
    for (unsigned r = 0; r < REGIONS; ++r)
        for (unsigned at = 0; at < SPAN; at += 8) set_word(r, at, some_word());
    set_length(2, lengths[below(8)]);
}

/* Programs with every form, each on a few entries. */
static void test_random(uint64_t seed, unsigned count) {
    size_t programs = 0, refusals = 0, runs = 0, loops = 0, copies = 0, shared = 0, outcomes[6] = {0};
    for (unsigned k = 0; k < count; ++k) {
        state = seed * UINT64_C(1000003) + k;
        static const TcIsaValType inputs[] = {U64, U64, U32Z, I32S, BOOL, PTR};
        TcIsaValType types[6] = {0};
        uint8_t regions[6] = {0};
        Gen g = {.dear = chance(10)};
        nseen = 0; shares = false; may_share = chance(40);
        for (unsigned r = 1; r <= 5; ++r) {
            types[r] = g.now.type[r] = inputs[below(6)];
            regions[r] = g.now.region[r] = types[r] == PTR ? (uint8_t)below(REGIONS) : 0;
        }
        Stmt first = random_block(&g, 3), second = random_block(&g, 2);
        Program p = {.prog = declare(ALL(first, second, random_end(&g)), 0x3E, types, regions)};
        if (!tisa_admit(&p.prog, NULL, NULL, 0)) { ++refusals; nodes_used = 0; continue; }
        emit(&p);
        check_text(&p);
        for (size_t s = 0; s < p.code.nspans; ++s) loops += !strcmp(p.code.spans[s].template_name, "FUNDED-LOOP-ENTRY");
        for (size_t l = 0; l < p.code.nloops; ++l) copies += p.code.loops[l].hoisted;
        shared += shares;
        for (unsigned trial = 0; trial < 8; ++trial) {
            static const uint64_t budgets[] = {0, 1, 2, 3, 7, 20, 60, 200};
            uint64_t in[6] = {0}, budget = budgets[trial];
            if (g.dear) budget = budget % 21 * UINT32_MAX - (trial > 1 ? below(3) : 0);
            clear_memory(0);
            random_memory();
            mem.frame.fuel_used = chance(50) ? 0 : chance(50) ? below(1000) : UINT64_MAX - budget;
            mem.frame.fuel_budget = mem.frame.fuel_used + budget;
            for (unsigned r = 1; r <= 5; ++r) {
                uint64_t length;
                memcpy(&length, (unsigned char *)&mem.frame + 16 * regions[r] + 8, 8);
                in[r] = types[r] == PTR ? (uint64_t)(uintptr_t)region(regions[r]) + 8 * below((unsigned)length / 8 + 1)
                      : types[r] == BOOL ? below(2) : canonical(types[r], some_word());
            }
            ++outcomes[run(&p, in[1], in[2], in[3], in[4], in[5])];
            ++runs;
        }
        done(&p);
        ++programs;
    }
    printf("PASS: random programs (%zu with %zu funded loops and %zu counted ones with checks at their entry, %zu of them with a statement in two places, "
           "%zu refused by admission; %zu runs: ", programs, loops, copies, shared, refusals, runs);
    printf("%zu fired, %zu refused, %zu unsupported, %zu invalid, %zu exhausted, %zu overflows)\n",
           outcomes[TISA_OUTCOME_FIRED], outcomes[TISA_OUTCOME_REFUSED], outcomes[TISA_OUTCOME_UNSUPPORTED],
           outcomes[TISA_OUTCOME_INVALID_INPUT], outcomes[TISA_OUTCOME_EXHAUSTED], outcomes[TISA_OUTCOME_OVERFLOW]);
}

/* ---- Values that are not written yet ---- */

/* v1 to v5 and v8 have words, v6 and v7 Bools, v9, v10 and v11 pointers into
 * regions 0, 2 and 1. The statements make values from each other, change what
 * they are made from (a register, the flags, a word in memory) and read them as
 * each operand, into the same registers and others. */
static uint8_t a_word(void) { static const uint8_t r[] = {1, 2, 3, 8, 1, 2, 3, 8, 4, 5}; return r[below(10)]; }
static bool one_bool;              /* v6 belongs to the test around the dense blocks */
static uint8_t a_bool(void) { return one_bool ? 7 : 6 + (uint8_t)below(2); }
static uint8_t an_operand(void) { return chance(12) ? a_bool() : a_word(); }
static Stmt dense_block(unsigned n, unsigned depth);
static Stmt dense_stmt(unsigned depth) {
    static const TcIsaValType integers[] = {U64, U64, U64, U64, U64, U32Z, I32S};
    static const uint64_t masks[] = {1, 7, 255, 0xFFFF, 0x80000000, UINT64_C(0x8000000000000000), UINT64_C(0xF0F0F0F0F0F0), UINT64_C(0xFFFFFFFFFFFFFF00)};
    const TcIsaValType t = integers[below(7)];
    const uint8_t d = a_word(), x = an_operand(), y = an_operand(), c = a_bool(), q = (uint8_t)below(3), p = q == 0 ? 9 : q == 1 ? 11 : 10;
    const int32_t at = 8 * (int32_t)below(4);
    switch (below(26)) {
    case 0: return imm(t, d, canonical(t, some_word()));
    case 1: case 2: return mov(t, d, x);
    case 3: case 4: return bink(chance(50) ? TISA_BIN_ADD : TISA_BIN_SUB, t, d, x, chance(80) ? below(200) : some_word());
    case 5: return bin(TISA_BIN_ADD, t, d, x, y);
    case 6: return bink(TISA_BIN_AND, t, d, x, masks[below(8)]);
    case 7: case 8: { unsigned o = below(9); if (o >= TISA_BIN_SADD_CHK) --o; return bin((TcIsaBinOp)(o > TISA_BIN_MULLO ? TISA_BIN_SDIV + below(2) : o), t, d, x, y); }
    case 9: return bink((TcIsaBinOp)below(TISA_BIN_MULLO + 1), t, d, x, some_word());
    case 10: return bin(chance(50) ? TISA_BIN_SADD_CHK : TISA_BIN_SSUB_CHK, U64, d, x, y);
    case 11: return ins((TcIsaInstr){.op = TISA_OP_SHIFT, .subop = (uint8_t)below(3), .ty = t, .dst = d, .src1 = x, .bit_width = (uint8_t)below(chance(60) ? 4 : 32)});
    case 12: { uint8_t low = chance(50) ? 0 : (uint8_t)below(33), w = (uint8_t)(1 + below(64 - low));
               return ins((TcIsaInstr){.op = TISA_OP_EXTRACT, .ty = t, .dst = d, .src1 = x, .scale_lg2 = low, .bit_width = w}); }
    case 13: case 14: return chance(60) ? ins((TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)below(6), .ty = t, .dst = c, .src1 = x, .bit_width = 1,
                                                           .imm64 = chance(50) ? 0 : some_word()})
                                        : ins((TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)below(6), .ty = t, .dst = c, .src1 = x, .src2 = y});
    case 15: return seq(bink(TISA_BIN_AND, U64, d, x, masks[below(8)]), ins((TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)below(2), .ty = t, .dst = c, .src1 = d, .bit_width = 1}));
    case 16: return chance(80) ? bink((TcIsaBinOp)(TISA_BIN_AND + below(3)), BOOL, c, a_bool(), below(2)) : bin((TcIsaBinOp)(TISA_BIN_AND + below(3)), BOOL, c, a_bool(), a_bool());
    case 17: case 18: return chance(85) ? pick(t, d, c, x, y) : pick(BOOL, c, a_bool(), a_bool(), a_bool());
    case 19: return ins((TcIsaInstr){.op = TISA_OP_LOAD, .ty = t, .subop = chance(80) ? TISA_MEM_U64 : chance(50) ? TISA_MEM_U32 : TISA_MEM_U8, .region_id = q, .dst = d, .src1 = p, .disp32 = at});
    case 20: return ins((TcIsaInstr){.op = TISA_OP_STORE, .ty = U64, .subop = chance(80) ? TISA_MEM_U64 : chance(50) ? TISA_MEM_U32 : TISA_MEM_U8, .region_id = q == 1 ? 0 : q,
                                     .src1 = q == 1 ? 9 : p, .src2 = x, .disp32 = at, .bit_width = chance(30), .imm64 = some_word()});
    case 21: if (chance(40)) return chance(50) ? base(p, q) : addr(q, p, p, NO_REG, 0, 8 * ((int)below(3) - 1));
             if (chance(20)) return addr(q, p, p, x, (uint8_t)below(4), 8 * ((int)below(3) - 1));
             return seq(bink(TISA_BIN_AND, U64, d, x, 3), addr(q, p, p, d, (uint8_t)below(4), 8 * ((int)below(3) - 1)));
    case 22: return chance(50) ? frame_word(U64, d, chance(50) ? 16 * (int32_t)q + 8 : 144 + 8 * (int32_t)below(6)) : imm(BOOL, c, below(2));
    case 23:                                          /* a Bool from memory; the frame's last word is 0 or 1 as a rule */
        return chance(30) ? frame_word(BOOL, c, 184)
             : seq(storek(TISA_MEM_U64, 0, 9, at, below(chance(90) ? 2 : 4)),
                   ins((TcIsaInstr){.op = TISA_OP_LOAD, .ty = BOOL, .subop = chance(50) ? TISA_MEM_U64 : chance(50) ? TISA_MEM_U32 : TISA_MEM_U8, .region_id = 0, .dst = c, .src1 = 9, .disp32 = at}));
    case 24: {                                        /* a word found by an index, and an operation into that index */
        const TcIsaBinOp o = (TcIsaBinOp)below(TISA_BIN_SMUL_CHK + 1);
        Stmt found = seq(bink(TISA_BIN_AND, U64, d, x, 3), chance(20) ? imm(U64, d, below(5)) : NULL);
        const uint8_t z = d == 1 ? 2 : 1;
        found = ALL(found, base(p, q), addr(q, p, p, d, (uint8_t)below(4), 0), load(q, z, p, at));
        return seq(found, chance(80) ? bin(o, tisa_bin_checked((uint8_t)o) ? U64 : t, d, z, d) : bin(o, tisa_bin_checked((uint8_t)o) ? U64 : t, d, d, z));
    }
    default:
        if (!depth) return NULL;
        return when(c, chance(25) ? NULL : dense_block(1 + below(4), depth - 1), chance(40) ? NULL : dense_block(1 + below(4), depth - 1));
    }
}
static Stmt dense_block(unsigned n, unsigned depth) {
    Stmt s = dense_stmt(depth);
    while (--n) { Stmt next = dense_stmt(depth); s = seq(s, next); }
    return s;
}
static void test_places(uint64_t seed, unsigned count) {
    size_t runs = 0, ended = 0;
    for (unsigned k = 0; k < count; ++k) {
        state = seed * UINT64_C(9000011) + k;
        Stmt in = ALL(base(9, 0), base(10, 2), base(11, 1), load(1, 8, 11, 0), cmpk(TISA_CMP_SLT, 6, 1, 3), cmpk(TISA_CMP_NE, 7, 2, 0));
        Stmt body = seq(chance(40) ? fund(1) : NULL, dense_block(3 + below(10), 2)), out = base(9, 0);
        static const uint8_t kept[] = {1, 2, 3, 4, 5, 6, 7, 8};
        for (unsigned r = 0; r < 8; ++r) if (chance(70)) out = seq(out, store(0, 9, 8 * (int32_t)r, kept[r]));
        Program p = program(ALL(in, body, out, fired(kept[below(8)])), 0x3E);
        for (unsigned trial = 0; trial < 4; ++trial) {
            clear_memory(trial);
            random_memory();
            if (trial) set_length(2, SPAN);
            mem.frame.status = rnd(); mem.frame.ret_val = rnd(); mem.frame.arg0 = rnd(); mem.frame.arg1 = below(8) ? below(2) : rnd();
            ended += run(&p, some_word(), some_word(), some_word(), some_word(), some_word()) == TISA_OUTCOME_FIRED;
            ++runs;
        }
        done(&p);
    }
    printf("PASS: values that are not written yet (%u programs, %zu runs, %zu to the end)\n", count, runs, ended);
}

/* ---- Every form of a value with every operation ---- */

/* A value can wait in several forms for the instruction that reads it: a
 * constant, a sum, a word in memory, masked bits, a condition of the flags.
 * v1 to v5 are set on entry, v11 is a Bool, v10 the base of region 1. */
enum { FORMS = 15, REMAINS = 7 };
static Stmt form(unsigned f, uint8_t r) {
    switch (f) {
    case 0: return bink(TISA_BIN_MULLO, U64, r, 1, 7);
    case 1: return imm(U64, r, 5);
    case 2: return imm(U64, r, UINT64_C(0x123456789ABCDEF));
    case 3: return plus(r, 1, 40);
    case 4: return bin(TISA_BIN_ADD, U64, r, 1, 2);
    case 5: return mov(U64, r, 2);
    case 6: return shl(r, 3, 2);
    case 7: return load(1, r, 10, 8);
    case 8: return bink(TISA_BIN_AND, U64, r, 2, 0xFF0);
    case 9: return bink(TISA_BIN_AND, U64, r, 4, UINT64_C(0xF0F0F0F0F0F0F0F));
    case 10: return bink(TISA_BIN_AND, U64, r, 5, 3);
    case 11: return cmpk(TISA_CMP_SLT, r, 1, 3);
    case 12: return ins((TcIsaInstr){.op = TISA_OP_CMP, .subop = TISA_CMP_ULT, .ty = U64, .dst = r, .src1 = 1, .src2 = 2});
    case 13: return imm(BOOL, r, 1);
    default: return mov(BOOL, r, 11);
    }
}
/* v7 := what needs the present value of r */
static Stmt remains(unsigned f, uint8_t r) {
    switch (f) {
    case 0: return NULL;
    case 1: return plus(7, r, 24);
    case 2: return mov(U64, 7, r);
    case 3: return shl(7, r, 3);
    case 4: return bink(TISA_BIN_AND, U64, 7, r, 0xFFE);
    case 5: return bink(TISA_BIN_AND, U64, 7, r, UINT64_C(0xFEDCBA9876543210));
    default: return cmpk(TISA_CMP_NE, 7, r, 5);
    }
}
/* d := operation n on x, y, or NULL behind the last one. A form is a Bool from 11 on. */
static Stmt operation(unsigned n, uint8_t d, uint8_t x, uint8_t y, bool xb, bool yb) {
    static const TcIsaValType types[] = {U64, U32Z, I32S};
    static const uint64_t ks[] = {0, 1, 5, 0xFF0, UINT64_MAX, UINT64_C(0x8000000000000000), UINT64_C(0x123456789ABCDEF)};
    static const uint8_t cuts[][2] = {{0, 1}, {0, 8}, {0, 12}, {0, 32}, {0, 40}, {4, 8}, {8, 32}, {8, 56}};
    static const uint8_t shifts[] = {0, 1, 3, 4, 31};
    enum { OPS = TISA_BIN_SREM + 1, KS = sizeof ks / sizeof ks[0], CUTS = sizeof cuts / sizeof cuts[0], SHIFTS = sizeof shifts };
    if (n < 3 * OPS * (KS + 1)) {
        const TcIsaBinOp o = (TcIsaBinOp)(n / 3 % OPS);
        const TcIsaValType t = tisa_bin_checked((uint8_t)o) ? U64 : types[n % 3];
        return n / (3 * OPS) == KS ? bin(o, t, d, x, y) : bink(o, t, d, x, ks[n / (3 * OPS)]);
    }
    n -= 3 * OPS * (KS + 1);
    if (n < 18 * (KS + 1)) {
        TcIsaInstr i = {.op = TISA_OP_CMP, .subop = (uint8_t)(n / 3 % 6), .ty = types[n % 3], .dst = d, .src1 = x, .src2 = y};
        if (n / 18 < KS) { i.bit_width = 1; i.imm64 = ks[n / 18]; }
        return ins(i);
    }
    n -= 18 * (KS + 1);
    if (n < 9 * SHIFTS) return ins((TcIsaInstr){.op = TISA_OP_SHIFT, .subop = (uint8_t)(n / 3 % 3), .ty = types[n % 3], .dst = d, .src1 = x, .bit_width = shifts[n / 9]});
    n -= 9 * SHIFTS;
    if (n < 3 * CUTS) return ins((TcIsaInstr){.op = TISA_OP_EXTRACT, .ty = types[n % 3], .dst = d, .src1 = x, .scale_lg2 = cuts[n / 3][0], .bit_width = cuts[n / 3][1]});
    n -= 3 * CUTS;
    const uint8_t c = xb ? x : 11;
    switch (n) {
    case 0: case 1: case 2: return mov(types[n], d, x);
    case 3: case 4: case 5: return pick(types[n - 3], d, c, x, y);
    case 6: return pick(U64, d, c, y, x);
    case 7: return pick(BOOL, d, c, yb ? y : 11, 11);
    case 8: case 9: return bink(TISA_BIN_XOR, BOOL, d, c, n == 9);
    case 10: return bin(TISA_BIN_XOR, BOOL, d, c, yb ? y : 11);
    case 11: return when(c, mov(U64, d, y), NULL);
    case 12: return when(c, NULL, mov(U64, d, x));
    case 13: return when(c, plus(d, x, 1), mov(U64, d, y));
    case 14: return seq(base(d, 0), addr(0, d, d, x, 0, 0));
    case 15: return ALL(base(d, 1), addr(1, d, d, y, 3, 0), load(1, d, d, 0));
    case 16: return ALL(base(d, 0), store(0, d, 48, x), mov(U64, d, y));
    case 17: return ALL(base(d, 0), store(0, d, 48, y), load(0, d, d, 48));
    default: return NULL;
    }
}
/* The operation writes d while v7 still needs what d holds: v7 is made in front of
 * the operands, or behind them. All registers of the entry are in use. */
static void test_forms(uint64_t seed, unsigned rounds) {
    size_t programs = 0, runs = 0, ended = 0;
    state = seed * UINT64_C(7000003);
    for (unsigned round = 0; round < rounds; ++round)
        for (unsigned n = 0; nodes_used = 0, operation(n, 6, 8, 9, true, true); ++n)
            for (unsigned f = 0; f < FORMS; ++f)
                for (unsigned q = 0; q < REMAINS; ++q) {
                    nodes_used = 0;
                    const unsigned g = below(FORMS), kind = below(4);
                    const uint8_t x = 8, y = chance(90) ? 9 : 8, d = kind < 2 ? 6 : kind < 3 ? x : y;
                    Stmt made = seq(form(f, x), y == x ? NULL : form(g, y)), others = remains(q, d);
                    Stmt in = ALL(chance(50) ? fund(1) : NULL, cmpk(TISA_CMP_SLT, 11, 3, 9), base(10, 1), bink(TISA_BIN_MULLO, U64, 6, 1, 3));
                    in = kind == 0 ? ALL(in, others, made) : ALL(in, made, others);
                    Stmt out = seq(operation(n, d, x, y, f >= 11, y == x ? f >= 11 : g >= 11), base(10, 0));
                    for (uint8_t r = 1; r <= 5; ++r) if (r < 3 ? chance(50) : true) out = seq(out, store(0, 10, 8 * (r - 1), r));
                    if (q && chance(80)) out = seq(out, store(0, 10, 40, 7));
                    if (chance(50)) out = seq(out, store(0, 10, 56, x));
                    const unsigned back = below(4);
                    Program p = {.prog = declare(seq(in, seq(out, fired(back == 0 && q ? 7 : back == 1 ? x : back == 2 ? y : d))), 0x3E, NULL, NULL)};
                    if (!tisa_admit(&p.prog, NULL, NULL, 0)) continue;
                    emit(&p);
                    ++programs;
                    for (unsigned trial = 0; trial < 3; ++trial, ++runs) {
                        clear_memory(1);
                        random_memory();
                        for (unsigned r = 0; r < REGIONS; ++r) if (trial < 2) set_length(r, SPAN);
                        ended += run(&p, trial ? some_word() : below(9), some_word(), trial ? some_word() : below(9), some_word(), some_word()) == TISA_OUTCOME_FIRED;
                    }
                    done(&p);
                }
    printf("PASS: every form of a value with every operation (%zu programs, %zu runs, %zu to the end)\n", programs, runs, ended);
}

/* Each form is returned: how many registers are in use, and whether the program
 * pays or divides, says which machine registers are left for the way to rax. */
static void test_returned(void) {
    size_t programs = 0;
    state = 77;
    for (unsigned more = 0; more <= 6; ++more)                /* v6 and on, beside those of the entry */
        for (unsigned kind = 0; kind < 4; ++kind)
            for (unsigned f = 0; f < FORMS; ++f) {
                Stmt s = kind & 1 ? fund(1) : NULL;
                for (uint8_t r = 6; r < 6 + more; ++r) s = ALL(s, bink(TISA_BIN_MULLO, U64, r, 1, r), bin(TISA_BIN_XOR, U64, 5, 5, r));
                for (uint8_t r = 2; r <= 5; ++r) s = seq(s, bin(TISA_BIN_XOR, U64, r, r, 1));
                if (kind & 2) s = seq(s, bin(TISA_BIN_SDIV, U64, 4, 4, 5));
                if (f == 7) s = seq(s, base(10, 1));
                if (f == 14) s = seq(s, cmpk(TISA_CMP_SLT, 11, 3, 9));
                Program p = program(ALL(s, form(f, 1), fired(1)), 0x3E);
                ++programs;
                for (unsigned trial = 0; trial < 4; ++trial) {
                    clear_memory(1);
                    random_memory();
                    set_length(1, SPAN);
                    CHECK(run(&p, some_word(), some_word(), some_word(), some_word(), some_word()) == TISA_OUTCOME_FIRED, "a value is not returned");
                }
                done(&p);
            }
    printf("PASS: every form returned (%zu programs)\n", programs);
}

/* ---- Loops that begin with decisions ---- */

/* fib with its calls in records of region 2: n or the first value, and where to
 * go on. v4 says which step comes next: a call, the two ways back, the end. */
static Stmt record(uint8_t d) { return seq(addr(2, d, 6, 2, 0, 16), addr(2, d, d, NO_REG, 0, -16)); }
static Stmt fib_program(void) {
    Stmt call = seq(cmpk(TISA_CMP_SLT, 8, 1, 2),
                    when(8, ALL(mov(U64, 3, 1), record(7), load(2, 4, 7, 8)),
                            ALL(plus(2, 2, 16), record(7), store(2, 7, 0, 1), storek(TISA_MEM_U64, 2, 7, 8, 1), bink(TISA_BIN_SSUB_CHK, U64, 1, 1, 1))));
    Stmt first = ALL(record(7), load(2, 5, 7, 0), store(2, 7, 0, 3), storek(TISA_MEM_U64, 2, 7, 8, 2), bink(TISA_BIN_SSUB_CHK, U64, 1, 5, 2), imm(U64, 4, 0));
    Stmt second = ALL(record(7), load(2, 5, 7, 0), bin(TISA_BIN_SADD_CHK, U64, 3, 3, 5), minus(2, 2, 16), record(7), load(2, 4, 7, 8));
    Stmt body = seq(is(8, 4, 0), when(8, call, seq(is(8, 4, 1), when(8, first, seq(is(8, 4, 2), when(8, second, leave()))))));
    return ALL(base(6, 2), imm(U64, 2, 0), imm(U64, 4, 0), record(7), storek(TISA_MEM_U64, 2, 7, 8, 3), imm(U64, 3, 0),
               funded(1, body, ret(TISA_OUTCOME_REFUSED, 1)), fired(3));
}

/* Cases that a turn's way to its branch has got wrong. */
static void test_known(void) {
    /* Where x is known to be 5, but nobody reads x before it is written, its
       machine register may hold anything (here the word was compared in memory):
       x := 5 has to write it. */
    Program g = program(ALL(base(3, 0), imm(U64, 1, 77), store(0, 3, 8, 1), load(0, 1, 3, 0), is(4, 1, 5),
                            when(4, seq(imm(U64, 1, 5), store(0, 3, 8, 1)), imm(U64, 1, 6)), fired(1)), 0);
    for (uint64_t x = 4; x < 7; ++x) {
        clear_memory(0);
        set_word(0, 0, x);
        CHECK(run(&g, 0, 0, 0, 0, 0) == TISA_OUTCOME_FIRED && mem.frame.ret_val == (x == 5 ? 5 : 6) && word_at(0, 8) == (x == 5 ? 5 : 77), "a known word is not written");
    }
    done(&g);
    /* x <> 5 with nothing to do where x is 5: that way has no place of its own to
       write the 5, and what is written where both ways meet is written on both. */
    g = program(ALL(funded(1, seq(cmpk(TISA_CMP_NE, 4, 1, 5), when(4, plus(2, 2, 1), NULL)), NULL), base(3, 0), store(0, 3, 0, 1), fired(2)), 1u << 1 | 1u << 2);
    for (uint64_t x = 4; x < 7; ++x)
        for (uint64_t turns = 0; turns < 4; ++turns) {
            clear_memory(turns);
            CHECK(run(&g, x, 100, 0, 0, 0) == TISA_OUTCOME_FIRED && word_at(0, 0) == x && mem.frame.ret_val == (x == 5 ? 100 : 100 + turns), "a known word on the other way");
        }
    done(&g);
    /* In the branch where a Bool is 2^32, which no run reaches, an IF on it. */
    static const TcIsaValType types[6] = {[1] = BOOL};
    static const uint8_t regions[6] = {0};
    g = (Program){.prog = declare(seq(is(2, 1, UINT64_C(1) << 32), when(2, when(1, fired(1), ret(TISA_OUTCOME_REFUSED, 1)), fired(1))), 1u << 1, types, regions)};
    emit(&g);
    for (uint64_t x = 0; x < 2; ++x) { clear_memory(0); CHECK(run(&g, x, 0, 0, 0, 0) == TISA_OUTCOME_FIRED && mem.frame.ret_val == x, "a Bool that is no Bool"); }
    done(&g);
    /* v6 := not v7, with v7 a condition of the flags, while v3 is masked bits of v6:
       these are written first, which ends the flags. */
    for (unsigned way = 0; way < 2; ++way) {
        g = program(ALL(bink(TISA_BIN_MULLO, U64, 6, 1, 7), cmpk(TISA_CMP_NE, 7, 2, 0), bink(TISA_BIN_AND, U64, 3, 6, 255),
                        way ? is(6, 7, 0) : bink(TISA_BIN_XOR, BOOL, 6, 7, 1), bin(TISA_BIN_ADD, U64, 3, 3, 6), fired(3)), 1u << 1 | 1u << 2);
        for (uint64_t y = 0; y < 2; ++y) {
            clear_memory(0);
            CHECK(run(&g, 100, y, 0, 0, 0) == TISA_OUTCOME_FIRED && mem.frame.ret_val == (700 & 255) + !y, "the opposite of a condition");
        }
        done(&g);
    }
    /* A masked value is returned while all registers of the entry and the allowance
       are in use: the second scratch register is then rax, where the value goes. */
    {
        const uint64_t k = UINT64_C(0x123456789ABCDEF);
        Stmt sum = NULL;
        for (uint8_t r = 2; r <= 5; ++r) sum = seq(sum, bin(TISA_BIN_XOR, U64, 1, 1, r));
        g = program(ALL(fund(1), sum, bink(TISA_BIN_AND, U64, 1, 1, k), fired(1)), 0x3E);
        clear_memory(1);
        CHECK(run(&g, 1, 2, 4, 8, UINT64_C(0xFFFF0000)) == TISA_OUTCOME_FIRED && mem.frame.ret_val == ((UINT64_C(0xFFFF0000) ^ 15) & k), "a masked value returned");
        done(&g);
    }

    /* fib, for every length of the region and every allowance */
    static const uint64_t fib[] = {0, 1, 1, 2, 3, 5, 8, 13}, steps[] = {2, 2, 6, 10, 18, 30, 50, 82};
    TcIsaProgram p = declare(fib_program(), 1u << 1, NULL, NULL);
    for (uint64_t least = 0; least <= 16; least += 16) {
        p.regions[2].min_byte_len = (uint32_t)least;
        g = (Program){.prog = p};
        emit(&g);
        for (uint64_t n = 0; n < 8; ++n)
            for (uint64_t length = least; length <= SPAN; length += 8)
                for (uint64_t entries = 0; entries <= steps[n] + 1; ++entries) {
                    clear_memory(entries);
                    set_length(2, length);
                    const TcIsaOutcome o = run(&g, n, 0, 0, 0, 0);
                    CHECK(length < 16 ? o == TISA_OUTCOME_INVALID_INPUT : length < 16 * (n < 2 ? 1 : n) || entries < steps[n] ? o != TISA_OUTCOME_FIRED
                                      : o == TISA_OUTCOME_FIRED && mem.frame.ret_val == fib[n], "fib %" PRIu64 " in %" PRIu64 " bytes", n, length);
                }
        tisa_x86_free(&g.code);
    }
    nodes_used = 0;
    printf("PASS: what a compare tells, and fib with its records\n");
}

/* v4 says what comes next. A step does something, uses the record that v5 stands
 * at or moves v5, and says what comes next: a constant, a word, or nothing new. */
static Stmt a_step(unsigned kinds) {
    Stmt s = dense_block(1 + below(3), chance(30));
    if (chance(60)) {
        const int32_t n = 8 * (1 + (int32_t)below(3));
        const uint8_t q = chance(70) ? 2 : 0, p = q ? 10 : 9;
        Stmt at = seq(base(p, q), chance(80) ? seq(addr(q, p, p, 5, 0, n), addr(q, p, p, NO_REG, 0, -n)) : addr(q, p, p, 5, 0, 0));
        Stmt use = chance(50) ? load(q, a_word(), p, 8 * (int32_t)below((unsigned)n / 8)) : store(q, p, 8 * (int32_t)below((unsigned)n / 8), a_word());
        Stmt moved = chance(50) ? NULL : chance(50) ? plus(5, 5, 8 * (1 + below(2))) : chance(60) ? minus(5, 5, 8) : seq(bink(TISA_BIN_AND, U64, 5, 1, 3), shl(5, 5, 3));
        s = chance(50) ? ALL(s, moved, at, use) : ALL(s, at, use, moved);
    }
    if (chance(15)) s = seq(s, fund(1 + below(2)));
    const unsigned k = below(100);
    Stmt next = k < 50 ? imm(U64, 4, below(kinds)) : k < 60 ? bink(TISA_BIN_AND, U64, 4, a_word(), 3) : k < 70 ? plus(4, 4, 1) : k < 76 ? leave() : k < 79 ? fired(a_word()) : NULL;
    return next ? seq(s, next) : s;
}
static Stmt decided(unsigned from, unsigned to) {
    static const TcIsaValType types[] = {U64, U64, U64, U32Z, I32S};
    if (from + 1 >= to) return chance(90) ? a_step(to + 1) : NULL;
    const unsigned k = below(5), at = k < 4 ? from : from + 1 + below(to - from - 1);
    TcIsaInstr i = {.op = TISA_OP_CMP, .subop = (uint8_t)(k < 3 ? TISA_CMP_EQ : k < 4 ? TISA_CMP_NE : TISA_CMP_ULT), .ty = types[below(5)], .dst = 6, .src1 = 4, .bit_width = 1, .imm64 = at};
    Stmt this = chance(8) ? NULL : a_step(to + 1);
    if (k < 4) { Stmt rest = decided(from + 1, to); return seq(ins(i), k < 3 ? when(6, this, rest) : when(6, rest, this)); }
    Stmt low = decided(from, at), high = decided(at, to);
    return seq(ins(i), when(6, low, high));
}
static void test_decisions(uint64_t seed, unsigned count) {
    size_t programs = 0, runs = 0, fired_runs = 0;
    for (unsigned k = 0; k < count; ++k) {
        state = seed * UINT64_C(5000011) + k;
        one_bool = !chance(25);
        Stmt in = ALL(base(9, 0), base(10, 2), base(11, 1), load(1, 8, 11, 0), imm(BOOL, 7, 1), chance(70) ? imm(U64, 5, 8 * below(3)) : NULL,
                      chance(50) ? seq(base(10, 2), seq(addr(2, 10, 10, 5, 0, 16), addr(2, 10, 10, NO_REG, 0, -16))) : NULL,
                      chance(70) ? imm(U64, 4, below(4)) : bink(TISA_BIN_AND, U64, 4, 4, 3));
        Stmt body = decided(0, 2 + below(4)), pause = chance(50) ? NULL : dense_block(2, 0), out = base(9, 0);
        if (chance(40)) pause = ALL(pause, is(7, 4, below(3)), when(7, seq(bink(TISA_BIN_XOR, U64, 1, 2, 5), ret(TISA_OUTCOME_REFUSED, 1)), plus(1, 1, 1)));
        static const uint8_t kept[] = {1, 2, 3, 4, 5, 7, 8, 6};
        for (unsigned r = 0; r < (one_bool ? 7u : 8u); ++r) if (chance(70)) out = seq(out, store(0, 9, 8 * (int32_t)r, kept[r]));
        if (!one_bool) in = seq(in, imm(BOOL, 6, 0));
        Program p = {.prog = declare(ALL(in, funded(1 + below(2), body, pause), out, fired(kept[below(7)])), 0x3E, NULL, NULL)};
        if (!tisa_admit(&p.prog, NULL, NULL, 0)) { nodes_used = 0; continue; }
        emit(&p);
        free(paths_of(&p.prog, &p.code));            /* no place twice */
        for (unsigned trial = 0; trial < 6; ++trial) {
            clear_memory(trial < 3 ? 2 * trial : 20 * trial);
            random_memory();
            if (trial % 2) set_length(2, SPAN);
            fired_runs += run(&p, some_word(), some_word(), some_word(), some_word(), some_word()) == TISA_OUTCOME_FIRED;
            ++runs;
        }
        done(&p);
        ++programs;
    }
    one_bool = false;
    printf("PASS: loops that begin with decisions (%zu programs, %zu runs, %zu fired)\n", programs, runs, fired_runs);
}

/* A loop with a random body that keeps its state in v1 to v8. v1 counts the
 * turns down to 0; the pause writes the eight registers to region 0 and returns
 * REFUSED. Nothing in the body depends on what is left of the allowance, so the
 * loop run in pieces ends as the loop run at once, for the same price. */
static void test_resumed(uint64_t seed, unsigned count) {
    size_t programs = 0, refusals = 0, pauses = 0;
    for (unsigned k = 0; k < count; ++k) {
        state = seed * UINT64_C(7000003) + k;
        Stmt in[10], out[10], again[10];
        in[0] = base(11, 0); out[0] = base(11, 0); again[0] = base(11, 0);
        for (uint8_t r = 1; r <= 8; ++r) {
            in[r] = load(0, r, 11, 8 * (r - 1));
            out[r] = store(0, 11, 8 * (r - 1), r);
            again[r] = store(0, 11, 8 * (r - 1), r);
        }
        in[9] = base(9, 2); out[9] = ret(TISA_OUTCOME_REFUSED, 1); again[9] = fired(2);
        Gen g = {.resumable = true, .locked = 1u << 1 | 1u << 9};
        nseen = 0; shares = false; may_share = chance(40);
        for (unsigned r = 1; r <= 8; ++r) g.now.type[r] = U64;
        g.now.type[9] = PTR; g.now.region[9] = 2;
        g.kept = g.now;
        g.now.type[11] = BOOL;
        Types behind;
        bool left = false;
        g.behind = &behind; g.left = &left;
        uint32_t units = some_price(&g);
        Stmt body = seq(is(11, 1, 0), when(11, leave(), seq(minus(1, 1, 1), random_block(&g, 2))));
        Program p = {.prog = declare(ALL(list(in, 10), funded(units, body, list(out, 10)), list(again, 10)), 0, NULL, NULL)};
        if (!tisa_admit(&p.prog, NULL, NULL, 0)) { ++refusals; nodes_used = 0; continue; }
        emit(&p);
        for (unsigned trial = 0; trial < 4; ++trial) {
            static Memory first, whole;
            uint64_t turns = below(9), used = 0;
            clear_memory((turns + 1) * units);
            random_memory();
            set_word(0, 0, turns);
            first = mem;
            TcIsaOutcome o = run(&p, 0, 0, 0, 0, 0);
            CHECK(o != TISA_OUTCOME_REFUSED || mem.frame.fuel_used < mem.frame.fuel_budget || mem.frame.ret_val != 0,
                  "paused with enough for every turn");
            whole = mem;
            mem = first;
            for (;;) {
                mem.frame.fuel_used = 0;
                mem.frame.fuel_budget = units + (trial ? below(3 * units) : 0);
                uint64_t saved = word_at(0, 0);
                TcIsaOutcome piece = run(&p, 0, 0, 0, 0, 0);
                used += mem.frame.fuel_used;
                /* a pause has paid all that its allowance covers and saved what is left to do */
                bool paused = piece == TISA_OUTCOME_REFUSED && mem.frame.fuel_budget - mem.frame.fuel_used < units &&
                              used < whole.frame.fuel_used && word_at(0, 0) == saved - mem.frame.fuel_used / units;
                if (paused) { ++pauses; continue; }
                CHECK(piece == o && mem.frame.ret_val == whole.frame.ret_val && used == whole.frame.fuel_used &&
                      !memcmp(mem.bytes[2], whole.bytes[2], sizeof mem.bytes[2]) &&
                      (o != TISA_OUTCOME_FIRED || !memcmp(mem.bytes[0], whole.bytes[0], sizeof mem.bytes[0]) || used < (turns + 1) * units),
                      "in pieces: outcome %d for %d, %" PRIu64 " units for %" PRIu64, piece, o, used, whole.frame.fuel_used);
                break;
            }
        }
        done(&p);
        ++programs;
    }
    printf("PASS: random loops in pieces (%zu programs, %zu refused by admission, %zu pauses)\n", programs, refusals, pauses);
}

int main(int argc, char **argv) {
    if (argc == 4 && !strcmp(argv[1], "count")) {
        uint64_t slice = strtoull(argv[3], NULL, 0), pauses = 0;
        Program g = program(count_program(1), 0);
        clear_memory(slice);
        set_word(0, 0, strtoull(argv[2], NULL, 0));
        uint64_t regs[TISA_NUM_VREGS] = {(uint64_t)(uintptr_t)&mem.frame};
        TcIsaOutcome o;
        TcIsaLayout known = {0};
        while ((o = tisa_x86_run_again(&g.prog, &g.code, &mem.frame, regs, &known)) == TISA_OUTCOME_REFUSED) {
            mem.frame.fuel_used = 0;
            ++pauses;
        }
        printf("outcome %d, value %" PRIu64 ", %" PRIu64 " pauses\n", o, mem.frame.ret_val, pauses);
        return o != TISA_OUTCOME_FIRED;
    }
    if (argc == 2 && !strcmp(argv[1], "text")) { test_input(); return 0; }
    if (argc == 4 && !strcmp(argv[1], "random")) {
        test_forms(strtoull(argv[2], NULL, 0), (unsigned)strtoul(argv[3], NULL, 0) / 1000);
        test_places(strtoull(argv[2], NULL, 0), (unsigned)strtoul(argv[3], NULL, 0));
        test_decisions(strtoull(argv[2], NULL, 0), (unsigned)strtoul(argv[3], NULL, 0));
        test_random(strtoull(argv[2], NULL, 0), (unsigned)strtoul(argv[3], NULL, 0));
        test_resumed(strtoull(argv[2], NULL, 0), (unsigned)strtoul(argv[3], NULL, 0));
        return 0;
    }
    for (unsigned w = 0; w < 2; ++w) {
        writer = w ? tisa_x86_emit : tisa_x86_emit_fast;
        printf(w ? "Images to record:\n" : "Code to run:\n");
        test_constants();
        test_sums();
        test_operands();
        test_registers();
        test_divisors();
        test_bits();
        test_stored();
        test_count();
        test_ways_out();
        test_branches();
        test_nested();
        test_facts();
        test_indexes();
        test_words();
        test_shared();
        test_entries();
        test_admission();
        test_text();
        test_known();
        test_forms(1, 1);
        test_returned();
        test_places(1, 20000);
        test_decisions(1, 12000);
        test_random(1, 12000);
        test_resumed(1, 6000);
    }
    printf("ALL t-ISA constant and funded loop tests PASSED\n");
    return 0;
}
