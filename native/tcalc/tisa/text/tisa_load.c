/*
 * tisa_load.c -- t-ISA programs from their text (tisa_load.h).
 *
 * A recursive-descent reader of exactly the text tisa_print.c writes. Each
 * instruction and statement uses the printer's declared field order.
 * Every literal is matched character for character, so the only
 * freedom left is in the numbers, and those are read in their canonical
 * decimal form and checked against the field that holds them.
 */
#include "tisa_load.h"
#include "tisa_shapes.h"

#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct TisaStmtBlock {
    TisaStmtBlock  *next;
    size_t    used, cap;
    TcIsaStmt items[];
};

typedef struct {
    const char     *s;
    size_t          n, i;
    bool            hol;
    TisaProgram      *out;
    TisaTextError        *err;
    bool            failed;
} Parser;

/* ---- errors -------------------------------------------------------------- */

static bool fail_at(Parser *p, size_t at, const char *format, ...) {
    if (!p->failed && p->err) {
        TisaTextError *e = p->err;
        memset(e, 0, sizeof *e);
        e->offset = at;
        e->line = 1; e->column = 1;
        for (size_t k = 0; k < at && k < p->n; ++k) {
            if (p->s[k] == '\n') { e->line++; e->column = 1; }
            else e->column++;
        }
        va_list args;
        va_start(args, format);
        vsnprintf(e->message, sizeof e->message, format, args);
        va_end(args);
    }
    p->failed = true;
    return false;
}

/* What the text holds at a position, for messages: a few characters, or the end. */
static const char *shown(const Parser *p, size_t at, char buf[24]) {
    if (at >= p->n) return "the end of the text";
    size_t k = 0;
    buf[k++] = '"';
    for (size_t j = at; j < p->n && k < 16; ++j) {
        unsigned char c = (unsigned char)p->s[j];
        buf[k++] = (c >= 0x20 && c < 0x7f) ? (char)c : '?';
    }
    buf[k++] = '"';
    buf[k] = 0;
    return buf;
}

/* ---- statement storage ---------------------------------------------------- */

static TcIsaStmt *new_stmt(Parser *p, TcIsaCtrlKind kind) {
    TisaStmtBlock *b = p->out->blocks;
    if (!b || b->used == b->cap) {
        size_t cap = b ? 2 * b->cap : 256;
        TisaStmtBlock *nb = malloc(sizeof *nb + cap * sizeof(TcIsaStmt));
        if (!nb) { fail_at(p, p->i, "out of memory after %zu statements", p->out->nstmts); return NULL; }
        nb->next = b; nb->used = 0; nb->cap = cap;
        p->out->blocks = b = nb;
    }
    TcIsaStmt *s = &b->items[b->used++];
    memset(s, 0, sizeof *s);
    s->kind = kind;
    p->out->nstmts++;
    return s;
}

/* ---- lexical pieces ------------------------------------------------------- */

static bool starts(const Parser *p, const char *x) {
    size_t k = strlen(x);
    return p->n - p->i >= k && !memcmp(p->s + p->i, x, k);
}

/* The literal x, character for character. */
static bool lit(Parser *p, const char *x) {
    size_t k = 0;
    while (x[k] && p->i + k < p->n && p->s[p->i + k] == x[k]) ++k;
    if (x[k]) {
        char buf[24];
        return fail_at(p, p->i + k, "expected \"%s\", found %s", x + k, shown(p, p->i + k, buf));
    }
    p->i += k;
    return true;
}

/* A natural number in canonical decimal ("0" or a non-zero digit first), at
 * most max; field names what holds it. */
static bool natural(Parser *p, uint64_t max, uint64_t *v, const char *field) {
    size_t at = p->i;
    char buf[24];
    if (at >= p->n || p->s[at] < '0' || p->s[at] > '9')
        return fail_at(p, at, "expected a number (%s), found %s", field, shown(p, at, buf));
    if (p->s[at] == '0' && at + 1 < p->n && p->s[at + 1] >= '0' && p->s[at + 1] <= '9')
        return fail_at(p, at, "%s: a number with a leading zero is not printed that way", field);
    uint64_t x = 0;
    bool over = false;
    size_t j = at;
    for (; j < p->n && p->s[j] >= '0' && p->s[j] <= '9'; ++j) {
        unsigned d = (unsigned)(p->s[j] - '0');
        if (x > (UINT64_MAX - d) / 10) over = true;
        else x = 10 * x + d;
    }
    if (over || x > max)
        return fail_at(p, at, "%.*s is out of range for %s (at most %" PRIu64 ")",
                       (int)(j - at < 40 ? j - at : 40), p->s + at, field, max);
    p->i = j;
    *v = x;
    return true;
}

static bool u8f(Parser *p, uint8_t *v, uint64_t max, const char *field) {
    uint64_t x;
    if (!natural(p, max, &x, field)) return false;
    *v = (uint8_t)x;
    return true;
}

static bool u32f(Parser *p, uint32_t *v, const char *field) {
    uint64_t x;
    if (!natural(p, UINT32_MAX, &x, field)) return false;
    *v = (uint32_t)x;
    return true;
}

/* A constructor or type name: letters and digits. */
static bool ident(Parser *p, char *buf, size_t cap, const char *what) {
    size_t at = p->i, k = 0;
    while (p->i < p->n && k + 1 < cap &&
           ((p->s[p->i] >= 'A' && p->s[p->i] <= 'Z') || (p->s[p->i] >= 'a' && p->s[p->i] <= 'z') ||
            (p->s[p->i] >= '0' && p->s[p->i] <= '9')))
        buf[k++] = p->s[p->i++];
    buf[k] = 0;
    if (!k) {
        char b[24];
        return fail_at(p, at, "expected %s, found %s", what, shown(p, at, b));
    }
    return true;
}

/* One of names[0..count), as its index. */
static bool choice(Parser *p, const char *const *names, unsigned count, unsigned *v, const char *what) {
    size_t at = p->i;
    char name[32];
    if (!ident(p, name, sizeof name, what)) return false;
    for (unsigned k = 0; k < count; ++k)
        if (!strcmp(name, names[k])) { *v = k; return true; }
    return fail_at(p, at, "\"%s\" is not %s", name, what);
}

/* The UNINIT sentinel has no external spelling. */
static bool type(Parser *p, TcIsaValType *t) {
    unsigned k;
    if (!choice(p, tisa_types + 1, TISA_LEN(tisa_types) - 1, &k, "a value type")) return false;
    *t = (TcIsaValType)(1 + k);
    return true;
}

/* word(): "(word N)" in HOL, N in S-expressions. */
static bool word(Parser *p, uint64_t *v) {
    if (!p->hol) return natural(p, UINT64_MAX, v, "a 64-bit word");
    return lit(p, "(word ") && natural(p, UINT64_MAX, v, "a 64-bit word") && lit(p, ")");
}

/* integer() on an int32_t: "(&N:int)" or "(-- &N:int)" with N > 0 in HOL,
 * N or -N in S-expressions. */
static bool integer(Parser *p, int32_t *v) {
    uint64_t m;
    size_t at;
    bool negative;
    if (p->hol) {
        negative = starts(p, "(-- &");
        if (!lit(p, negative ? "(-- &" : "(&")) return false;
    } else {
        negative = p->i < p->n && p->s[p->i] == '-';
        if (negative) p->i++;
    }
    at = p->i;
    if (!natural(p, negative ? (uint64_t)INT32_MAX + 1 : (uint64_t)INT32_MAX, &m, "a 32-bit displacement"))
        return false;
    if (negative && m == 0) return fail_at(p, at, "a negative zero is printed as zero");
    *v = negative ? (int32_t)(-(int64_t)m) : (int32_t)m;
    return !p->hol || lit(p, ":int)");
}

/* ---- instructions: instr() in tisa_print.c ---------------------------------- */

static bool reg(Parser *p, uint8_t *v) { return u8f(p, v, UINT8_MAX, "a register field"); }

static bool subop(Parser *p, const char *const *names, unsigned count, const char *description, uint8_t *value) {
    unsigned code;
    if (!choice(p, names, count, &code, description)) return false;
    *value = (uint8_t)code;
    return true;
}

static bool field(Parser *p, TcIsaInstr *i, TcIsaSlot slot) {
    switch (slot) {
    case TISA_SLOT_TYPE:   return type(p, &i->ty);
    case TISA_SLOT_BIN:    return subop(p, tisa_bin_names, TISA_NUM_BINS, "a binary operation", &i->subop);
    case TISA_SLOT_SHIFT:  return subop(p, tisa_shifts, TISA_LEN(tisa_shifts), "a shift operation", &i->subop);
    case TISA_SLOT_CMP:    return subop(p, tisa_comparisons, TISA_LEN(tisa_comparisons), "a comparison", &i->subop);
    case TISA_SLOT_DST:    return reg(p, &i->dst);
    case TISA_SLOT_SRC1:   return reg(p, &i->src1);
    case TISA_SLOT_SRC2:   return reg(p, &i->src2);
    case TISA_SLOT_SRC3:   return reg(p, &i->src3);
    case TISA_SLOT_WIDTH:  return u8f(p, &i->subop, UINT8_MAX, "a width");
    case TISA_SLOT_REGION:
        if (i->op == TISA_OP_LOAD) return u8f(p, &i->region_id, TISA_REGION_FRAME - 1u, "a region (255 is the frame: TLoadFrame)");
        return u8f(p, &i->region_id, UINT8_MAX, "a region");
    case TISA_SLOT_LSB:    return u8f(p, &i->scale_lg2, UINT8_MAX, "an EXTRACT lsb");
    case TISA_SLOT_SCALE:  return u8f(p, &i->scale_lg2, UINT8_MAX, "an ADDR scale");
    case TISA_SLOT_BITS:   return u8f(p, &i->bit_width, UINT8_MAX, "an EXTRACT width");
    case TISA_SLOT_AMOUNT: return u8f(p, &i->bit_width, UINT8_MAX, "a shift amount");
    case TISA_SLOT_DISP:   return integer(p, &i->disp32);
    case TISA_SLOT_WORD:   return word(p, &i->imm64);
    case TISA_SLOT_INDEX:
        if (starts(p, "NONE")) { i->src2 = UINT8_MAX; return lit(p, "NONE"); }
        return lit(p, "(SOME ") && u8f(p, &i->src2, UINT8_MAX - 1u, "an index register (0xFF means NONE)") && lit(p, ")");
    case TISA_SLOT_OPERAND:
        if (starts(p, "(OpImm ")) {
            i->bit_width = 1;
            return lit(p, "(OpImm ") && word(p, &i->imm64) && lit(p, ")");
        }
        return lit(p, "(OpReg ") && reg(p, &i->src2) && lit(p, ")");
    case TISA_SLOT_FRAME: {
        uint64_t index;
        if (!natural(p, (uint64_t)INT32_MAX / 8u, &index, "a frame word index (its displacement 8w is an int32)"))
            return false;
        i->disp32 = (int32_t)(8u * index);
        return true;
    }
    case TISA_SLOT_END: break;
    }
    return fail_at(p, p->i, "unexpected empty instruction field");
}

static bool instr(Parser *p, TcIsaInstr *i) {
    if (!lit(p, "(")) return false;
    size_t at = p->i;
    char name[32];
    if (!ident(p, name, sizeof name, "an instruction constructor")) return false;
    for (size_t n = 0; n < TISA_LEN(tisa_forms); ++n) {
        const TcIsaForm *form = &tisa_forms[n];
        if (strcmp(form->name, name)) continue;
        *i = (TcIsaInstr){.op = form->op};
        if (form->variant == TISA_FORM_IMMEDIATE) i->bit_width = 1;
        if (form->variant == TISA_FORM_FRAME) {
            i->region_id = TISA_REGION_FRAME;
            i->subop = TISA_MEM_U64;
            i->src1 = TISA_V0;
        }
        if (i->op == TISA_OP_ADDR) i->ty = TISA_TYPE_PTR;
        if (i->op == TISA_OP_STORE) i->ty = TISA_TYPE_U64;
        for (size_t k = 0; form->slots[k] != TISA_SLOT_END; ++k)
            if (!lit(p, " ") || !field(p, i, form->slots[k])) return false;
        if (i->op == TISA_OP_BIN && tisa_bin_checked(i->subop) && i->ty != TISA_TYPE_U64)
            return fail_at(p, at, "checked binary operations accept only TyU64");
        return lit(p, ")");
    }
    return fail_at(p, at, "\"%s\" is not an instruction constructor", name);
}

/* ---- statements: tisa_print_stmt -------------------------------------------- */

static bool stmt(Parser *p, const TcIsaStmt **out, size_t depth) {
    if (depth > p->out->depth) p->out->depth = depth;
    if (starts(p, "TSkip")) { *out = NULL; return lit(p, "TSkip"); }
    bool compound = starts(p, "(");
    if (compound) ++p->i;
    size_t at = p->i;
    char name[32];
    if (!ident(p, name, sizeof name, "a statement constructor or TSkip")) return false;
    size_t kind = 0;
    while (kind < TISA_LEN(tisa_controls) && strcmp(name, tisa_controls[kind].name)) ++kind;
    if (kind == TISA_LEN(tisa_controls)) return fail_at(p, at, "\"%s\" is not a statement constructor", name);
    const TcIsaControl *ctrl = &tisa_controls[kind];
    if (compound != (ctrl->parts[0] != TISA_PART_END))
        return fail_at(p, at, "incorrect parentheses for %s", name);
    TcIsaStmt *s = new_stmt(p, (TcIsaCtrlKind)kind);
    if (!s) return false;
    for (size_t k = 0; ctrl->parts[k] != TISA_PART_END; ++k) {
        const TcIsaPartInfo *part = &tisa_parts[ctrl->parts[k]];
        void *slot = (unsigned char *)s + part->offset;
        if (!lit(p, " ")) return false;
        switch (part->format) {
        case TISA_FORMAT_INSTR: if (!instr(p, slot)) return false; break;
        case TISA_FORMAT_CHILD: if (!stmt(p, slot, depth + 1)) return false; break;
        case TISA_FORMAT_REG:   if (!reg(p, slot)) return false; break;
        case TISA_FORMAT_CAP:   if (!u32f(p, slot, "a loop cap")) return false; break;
        case TISA_FORMAT_PRICE: if (!u32f(p, slot, "FUND units")) return false; break;
        case TISA_FORMAT_OUTCOME: {
            uint8_t value;
            if (!u8f(p, &value, TISA_OUTCOME_OVERFLOW, "an outcome code (0..5)")) return false;
            *(TcIsaOutcome *)slot = (TcIsaOutcome)value;
            break;
        }
        case TISA_FORMAT_END: return fail_at(p, at, "unexpected empty statement field");
        }
    }
    *out = s;
    return !compound || lit(p, ")");
}

/* ---- programs: tisa_print_program ------------------------------------------- */

/* After a list item: another follows exactly when the separator's first
 * character does; the rest of the separator must then be there too (so the
 * error falls on the first character that leaves the grammar). True when an
 * item follows, or when the separator is broken (p->failed is then set). */
static bool next_item(Parser *p, const char *item) {
    if (p->i >= p->n || p->s[p->i] != item[0]) return false;
    lit(p, item);
    return true;
}

static bool program(Parser *p) {
    TcIsaProgram *g = &p->out->prog;
    const char *item = p->hol ? "; " : " ", *field = p->hol ? "," : " ";
    if (!lit(p, "(TProg ") || !lit(p, p->hol ? "[" : "(")) return false;
    /* Region declarations (mode, minimum length, alignment), regions 0, 1, ... */
    if (!starts(p, p->hol ? "]" : ")")) {
        for (;;) {
            uint8_t mode;
            uint32_t min, align;
            size_t at = p->i;
            if (g->nregions == TISA_MAX_REGIONS)
                return fail_at(p, at, "a tenth region declaration: t-ISA declares at most %u", TISA_MAX_REGIONS);
            if (!lit(p, "(") || !u8f(p, &mode, TISA_CAP_RW, "a region mode (0 none, 1 RO, 2 RW)") ||
                !lit(p, field) || !u32f(p, &min, "a minimum length") || !lit(p, field) ||
                !u32f(p, &align, "an alignment") || !lit(p, ")"))
                return false;
            g->regions[g->nregions] = (TcIsaRegionDecl){g->nregions, (TcIsaCapMode)mode, min, align, NULL};
            g->nregions++;
            if (!next_item(p, item)) break;
            if (p->failed) return false;
        }
    }
    if (!lit(p, p->hol ? "] [" : ") (")) return false;
    /* Initialized registers, printed for v1..v11 in increasing order. */
    if (!starts(p, p->hol ? "]" : ")")) {
        int last = 0;
        for (;;) {
            uint8_t r, region;
            TcIsaValType t;
            if (!lit(p, "(")) return false;
            size_t at = p->i;
            if (!u8f(p, &r, TISA_NUM_VREGS - 1u, "an entry register (v1..v11)")) return false;
            if (r <= last)
                return fail_at(p, at, "entry register v%u: registers are listed once each, v1..v11 in increasing order",
                               (unsigned)r);
            if (!lit(p, field) || !type(p, &t) || !lit(p, field)) return false;
            at = p->i;
            if (!u8f(p, &region, UINT8_MAX, "an entry pointer's region")) return false;
            if (t != TISA_TYPE_PTR && region != 0)
                return fail_at(p, at, "a register that is not a pointer has region 0");
            if (!lit(p, ")")) return false;
            g->init_reg_mask |= (uint16_t)(1u << r);
            g->init_reg_types[r] = t;
            g->init_reg_region[r] = t == TISA_TYPE_PTR ? region : 0;
            last = r;
            if (!next_item(p, item)) break;
            if (p->failed) return false;
        }
    }
    if (!lit(p, p->hol ? "] " : ") ")) return false;
    return stmt(p, &g->root, 1) && lit(p, ")");
}

/* ---- the interface ---------------------------------------------------------- */

void tisa_program_free(TisaProgram *p) {
    if (!p) return;
    for (TisaStmtBlock *b = p->blocks, *next; b; b = next) { next = b->next; free(b); }
    memset(p, 0, sizeof *p);
}

bool tisa_detect_style(const char *text, size_t len, TcIsaTextStyle *style) {
    static const char head[] = "(TProg ";
    if (len < sizeof head || memcmp(text, head, sizeof head - 1)) return false;
    char c = text[sizeof head - 1];
    if (c == '[') { *style = TISA_TEXT_HOL; return true; }
    if (c == '(') { *style = TISA_TEXT_SEXPR; return true; }
    return false;
}

bool tisa_parse_prefix(const char *text, size_t len, TcIsaTextStyle style,
                     TisaProgram *out, size_t *end, TisaTextError *err) {
    memset(out, 0, sizeof *out);
    Parser p = {.s = text, .n = len, .i = 0, .hol = style == TISA_TEXT_HOL, .out = out, .err = err};
    if (!program(&p)) { tisa_program_free(out); return false; }
    if (end) *end = p.i;
    return true;
}

bool tisa_parse(const char *text, size_t len, TcIsaTextStyle style, TisaProgram *out, TisaTextError *err) {
    size_t end;
    if (!tisa_parse_prefix(text, len, style, out, &end, err)) return false;
    if (end != len) {
        Parser p = {.s = text, .n = len, .err = err};
        char buf[24];
        fail_at(&p, end, "the text goes on after the program: %s", shown(&p, end, buf));
        tisa_program_free(out);
        return false;
    }
    return true;
}

bool tisa_load_file(const char *path, TisaProgram *out, TcIsaTextStyle *style, TisaTextError *err) {
    memset(out, 0, sizeof *out);
    FILE *f = fopen(path, "rb");
    char *text = NULL;
    size_t len = 0, cap = 0;
    if (f) {
        for (;;) {
            if (cap - len < 65536) {
                char *t = realloc(text, cap ? 2 * cap : 65536);
                if (!t) { free(text); fclose(f); f = NULL; text = NULL; break; }
                text = t; cap = cap ? 2 * cap : 65536;
            }
            size_t got = fread(text + len, 1, cap - len, f);
            len += got;
            if (got == 0) break;
        }
        if (f && ferror(f)) { free(text); text = NULL; }
        if (f) fclose(f);
    }
    if (!text) {
        if (err) { memset(err, 0, sizeof *err); snprintf(err->message, sizeof err->message, "cannot read the file"); }
        return false;
    }
    TcIsaTextStyle st;
    if (!tisa_detect_style(text, len, &st)) {
        Parser p = {.s = text, .n = len, .err = err, .hol = true};
        lit(&p, "(TProg ");
        if (!p.failed) {
            char buf[24];
            fail_at(&p, p.i, "expected \"[\" (HOL text) or \"(\" (S-expression), found %s", shown(&p, p.i, buf));
        }
        free(text);
        return false;
    }
    size_t body = len > 0 && text[len - 1] == '\n' ? len - 1 : len;
    bool ok = tisa_parse(text, body, st, out, err);
    free(text);
    if (ok && style) *style = st;
    return ok;
}

void tisa_print_text_error(FILE *f, const char *path, const TisaTextError *err) {
    fprintf(f, "%s%s%u:%u: %s (byte %zu)\n", path ? path : "", path ? ":" : "", err->line, err->column,
            err->message, err->offset);
}
