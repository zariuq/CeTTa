/*
 * tisa_print.c -- t-ISA programs as HOL Light terms or
 * S-expressions. Compound forms print as (Constructor arg ...) in both
 * styles; only literals, lists and tuples are spelled differently.
 */
#include "tisa_print.h"
#include "tisa_flow.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static void word(FILE *f, TcIsaTextStyle style, uint64_t w) {
    if (style == TISA_TEXT_HOL) fprintf(f, "(word %" PRIu64 ")", w);
    else fprintf(f, "%" PRIu64, w);
}

static void integer(FILE *f, TcIsaTextStyle style, int64_t k) {
    if (style == TISA_TEXT_HOL) {
        if (k < 0) fprintf(f, "(-- &%" PRIu64 ":int)", (uint64_t)0 - (uint64_t)k);
        else fprintf(f, "(&%" PRId64 ":int)", k);
    } else fprintf(f, "%" PRId64, k);
}

static bool instr(FILE *f, TcIsaTextStyle style, const TcIsaInstr *i) {
    const TcIsaForm *form = tisa_form(i);
    if (!form) return false;
    fprintf(f, "(%s", form->name);
    for (size_t n = 0; form->slots[n] != TISA_SLOT_END; ++n) {
        const char *name;
        fputc(' ', f);
        switch (form->slots[n]) {
        case TISA_SLOT_TYPE:
            if (!(name = tisa_type_name(i->ty))) return false;
            fputs(name, f);
            break;
        case TISA_SLOT_BIN:
            if (i->subop >= TISA_NUM_BINS || (tisa_bin_checked(i->subop) && i->ty != TISA_TYPE_U64))
                return false;
            fputs(tisa_bin_names[i->subop], f);
            break;
        case TISA_SLOT_SHIFT:
            if (i->subop >= TISA_LEN(tisa_shifts)) return false;
            fputs(tisa_shifts[i->subop], f);
            break;
        case TISA_SLOT_CMP:
            if (i->subop >= TISA_LEN(tisa_comparisons)) return false;
            fputs(tisa_comparisons[i->subop], f);
            break;
        case TISA_SLOT_DST:    fprintf(f, "%u", i->dst); break;
        case TISA_SLOT_SRC1:   fprintf(f, "%u", i->src1); break;
        case TISA_SLOT_SRC2:   fprintf(f, "%u", i->src2); break;
        case TISA_SLOT_SRC3:   fprintf(f, "%u", i->src3); break;
        case TISA_SLOT_WIDTH:  fprintf(f, "%u", i->subop); break;
        case TISA_SLOT_REGION: fprintf(f, "%u", i->region_id); break;
        case TISA_SLOT_LSB:
        case TISA_SLOT_SCALE:  fprintf(f, "%u", i->scale_lg2); break;
        case TISA_SLOT_BITS:
        case TISA_SLOT_AMOUNT: fprintf(f, "%u", i->bit_width); break;
        case TISA_SLOT_DISP:   integer(f, style, i->disp32); break;
        case TISA_SLOT_WORD:   word(f, style, i->imm64); break;
        case TISA_SLOT_INDEX:
            if (i->src2 == UINT8_MAX) fputs("NONE", f);
            else fprintf(f, "(SOME %u)", i->src2);
            break;
        case TISA_SLOT_OPERAND:
            if (i->bit_width) { fputs("(OpImm ", f); word(f, style, i->imm64); fputc(')', f); }
            else fprintf(f, "(OpReg %u)", i->src2);
            break;
        case TISA_SLOT_FRAME:
            if (i->disp32 < 0 || i->disp32 % 8) return false;
            fprintf(f, "%u", (unsigned)i->disp32 / 8u);
            break;
        case TISA_SLOT_END: return false;
        }
    }
    return fputc(')', f) != EOF;
}

bool tisa_print_stmt(FILE *f, TcIsaTextStyle style, const TcIsaStmt *s) {
    if (!s) return fputs("TSkip", f) >= 0;
    if ((unsigned)s->kind >= TISA_LEN(tisa_controls)) return false;
    const TcIsaControl *ctrl = &tisa_controls[s->kind];
    if (ctrl->parts[0] == TISA_PART_END) return fputs(ctrl->name, f) >= 0;
    fprintf(f, "(%s", ctrl->name);
    for (size_t k = 0; ctrl->parts[k] != TISA_PART_END; ++k) {
        const TcIsaPartInfo *part = &tisa_parts[ctrl->parts[k]];
        const void *field = (const unsigned char *)s + part->offset;
        fputc(' ', f);
        switch (part->format) {
        case TISA_FORMAT_INSTR:
            if (!instr(f, style, field)) return false;
            break;
        case TISA_FORMAT_CHILD:
            if (!tisa_print_stmt(f, style, *(const TcIsaStmt *const *)field)) return false;
            break;
        case TISA_FORMAT_REG: fprintf(f, "%u", *(const uint8_t *)field); break;
        case TISA_FORMAT_CAP:
        case TISA_FORMAT_PRICE: fprintf(f, "%" PRIu32, *(const uint32_t *)field); break;
        case TISA_FORMAT_OUTCOME: fprintf(f, "%u", (unsigned)*(const TcIsaOutcome *)field); break;
        case TISA_FORMAT_END: return false;
        }
    }
    return fputc(')', f) != EOF;
}

bool tisa_print_program(FILE *f, TcIsaTextStyle style, const TcIsaProgram *p) {
    bool hol = style == TISA_TEXT_HOL;
    fputs(hol ? "(TProg [" : "(TProg (", f);
    for (uint8_t r = 0; r < p->nregions; ++r) {
        const TcIsaRegionDecl *d = &p->regions[r];
        if (r) fputs(hol ? "; " : " ", f);
        fprintf(f, hol ? "(%u,%u,%u)" : "(%u %u %u)", (unsigned)d->mode, d->min_byte_len, d->align_bytes);
    }
    fputs(hol ? "] [" : ") (", f);
    bool first = true;
    for (uint8_t r = 1; r < TISA_NUM_VREGS; ++r) {
        if (!(p->init_reg_mask & (1u << r))) continue;
        const char *t = tisa_type_name(p->init_reg_types[r]);
        if (!t) return false;
        if (!first) fputs(hol ? "; " : " ", f);
        first = false;
        fprintf(f, hol ? "(%u,%s,%u)" : "(%u %s %u)", r, t, p->init_reg_types[r] == TISA_TYPE_PTR ? p->init_reg_region[r] : 0u);
    }
    fputs(hol ? "] " : ") ", f);
    if (!tisa_print_stmt(f, style, p->root)) return false;
    fputc(')', f);
    return true;
}

/* Use the emitter's preorder. Equal statement pointers at different paths
 * remain distinct, and the two copies of a loop keep the same paths. */
typedef struct { const TcIsaStmt *s; char *path; } StmtPath;
typedef struct PathEdge {
    const struct PathEdge *parent;
    char digit;
} PathEdge;

static void free_paths(StmtPath *paths) {
    for (size_t i = 0; paths[i].s; ++i) free(paths[i].path);
    free(paths);
}

static bool stmt_paths(const TcIsaStmt *s, const PathEdge *prefix, size_t depth, StmtPath **at) {
    if (!s) return true;
    if (s->kind != TISA_CTRL_SEQ) {
        if (depth > SIZE_MAX / 2) return false;
        size_t len = depth ? 2 * depth - 1 : 0;
        char *path = malloc(len + 1);
        if (!path) return false;
        path[len] = '\0';
        for (const PathEdge *edge = prefix; edge; edge = edge->parent) {
            path[--len] = edge->digit;
            if (edge->parent) path[--len] = '.';
        }
        **at = (StmtPath){s, path};
        ++(*at);
    }
    if ((unsigned)s->kind >= TISA_LEN(tisa_controls)) return false;
    const TcIsaControl *ctrl = &tisa_controls[s->kind];
    for (size_t field = 0; field < TISA_LEN(ctrl->parts); ++field) {
        const TcIsaPartInfo *part = &tisa_parts[ctrl->parts[field]];
        if (part->format != TISA_FORMAT_CHILD) continue;
        const void *slot = (const unsigned char *)s + part->offset;
        const TcIsaStmt *next = *(const TcIsaStmt *const *)slot;
        if (part->path > 9) return false;
        PathEdge edge = {prefix, (char)('0' + part->path)};
        if (!stmt_paths(next, &edge, depth + 1, at)) return false;
    }
    return true;
}

static StmtPath *image_paths(const TcIsaProgram *p, const TcIsaX86 *code) {
    size_t count = tisa_step_count(p->root);
    if (count == SIZE_MAX) return NULL;
    StmtPath *paths = calloc(count + 1, sizeof *paths), *at = paths;
    if (!paths) return NULL;
    if (!stmt_paths(p->root, NULL, 0, &at)) goto failed;
    for (size_t k = 0; k < code->nspans; ++k) {
        const TcIsaX86Span *span = &code->spans[k];
        if (span->stmt && (span->occurrence >= count || paths[span->occurrence].s != span->stmt))
            goto failed;
    }
    for (size_t k = 0; k < code->nloops; ++k) {
        const TcIsaX86Loop *loop = &code->loops[k];
        if (loop->occurrence >= count || paths[loop->occurrence].s != loop->loop)
            goto failed;
    }
    return paths;
failed:
    free_paths(paths);
    return NULL;
}

size_t tisa_span_paths(const TcIsaProgram *p, const TcIsaX86 *code, char (*paths)[256]) {
    StmtPath *table = image_paths(p, code);
    if (!table) return 0;
    for (size_t k = 0; k < code->nspans; ++k) {
        const TcIsaX86Span *span = &code->spans[k];
        const char *path = span->stmt ? table[span->occurrence].path : "-";
        size_t n = strlen(path) + 1;
        if (n > sizeof paths[k]) {
            free_paths(table);
            return 0;
        }
        memcpy(paths[k], path, n);
    }
    free_paths(table);
    return code->nspans;
}

/* Spans name their statement's path, "-" for the wrapper and handlers; a span
   in a loop's copy without hoisted checks has its path prefixed by "F". */
static bool print_image(FILE *f, const char *name, const TcIsaProgram *p, const TcIsaX86 *code,
                        const StmtPath *paths) {
    fprintf(f, "tisa_image \"%s\" `", name);
    if (!tisa_print_program(f, TISA_TEXT_HOL, p)) return false;
    fputs("` \"", f);
    for (size_t b = 0; b < code->len; b++) fprintf(f, "%02x", code->bytes[b]);
    fputs("\" [", f);
    for (size_t k = 0; k < code->nspans; k++) {
        const TcIsaX86Span *span = &code->spans[k];
        const char *path = span->stmt ? paths[span->occurrence].path : "-";
        fprintf(f, "%s(%u,%u,\"%s\",\"%s%s\")", k ? "; " : "", code->spans[k].offset, code->spans[k].length,
                code->spans[k].template_name, code->spans[k].fast ? "F" : "", path);
    }
    fputs("];;\n", f);
    /* Hoisted loops: tisa_hoist "name" [("path", [(region, base, k, lo, hi)], fund units)];; */
    bool any = false;
    for (size_t l = 0; l < code->nloops; ++l) any |= code->loops[l].hoisted;
    if (!any) return true;
    fprintf(f, "tisa_hoist \"%s\" [", name);
    bool first = true;
    for (size_t l = 0; l < code->nloops; ++l) {
        const TcIsaX86Loop *lp = &code->loops[l];
        if (!lp->hoisted) continue;
        fprintf(f, "%s(\"%s\", [", first ? "" : "; ", paths[lp->occurrence].path);
        for (uint32_t q = 0; q < lp->nranges; ++q)
            fprintf(f, "%s(%u, %u, %u, %lld, %lld)", q ? "; " : "", lp->ranges[q].region, lp->ranges[q].base,
                    lp->ranges[q].k, (long long)lp->ranges[q].lo, (long long)lp->ranges[q].hi);
        fprintf(f, "], %llu)", (unsigned long long)lp->fund_units);
        first = false;
    }
    fputs("];;\n", f);
    return true;
}

bool tisa_print_image_record(FILE *f, const char *name, const TcIsaProgram *p, const TcIsaX86 *code) {
    if (!code->bytes) return false;
    StmtPath *paths = image_paths(p, code);
    if (!paths) return false;
    bool ok = print_image(f, name, p, code, paths);
    free_paths(paths);
    return ok;
}
