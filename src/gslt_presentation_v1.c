/* Presentations of MeTTa atoms compiled at build time from GSLT modules.
 * See gslt_presentation_v1.h and tools/gslt_presentation_compile_v1.c. */

#include "gslt_presentation_v1.h"

#include "atom.h"
#include "parser.h"
#include "petta_compiled_reader.h"
#include "native/bnfc_layout_v1.h"
#include "native/offside_layout_v1.h"
#include "symbol.h"

#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* every presentation of PRESENTATIONS in the Makefile, with its tables */
#include "generated/gslt_presentation_registry_v1.generated.h"

const GSLTPresentationTablesV1 *gslt_presentation_v1_find(const char *name) {
    if (!name) return NULL;
    for (size_t i = 0; i < sizeof gslt_presentation_registry / sizeof gslt_presentation_registry[0]; i++)
        if (strcmp(gslt_presentation_registry[i]->name, name) == 0) return gslt_presentation_registry[i];
    return NULL;
}

const char *gslt_presentation_v1_names(void) {
    return gslt_presentation_registry_names;
}

const GSLTPresentationTablesV1 *gslt_presentation_v1_at(size_t i) {
    return i < sizeof gslt_presentation_registry / sizeof gslt_presentation_registry[0]
               ? gslt_presentation_registry[i] : NULL;
}

static void set_error(char *buf, size_t size, const char *fmt, ...) {
    va_list ap;
    if (!buf || !size || buf[0]) return; /* keep the first diagnosis */
    va_start(ap, fmt);
    vsnprintf(buf, size, fmt, ap);
    va_end(ap);
}

/* ------------------------------------------------------------ grounding */

typedef struct {
    GSLTPresentationGroundingKindV1 kind;
    ParserHostProjectionV1 *host;
    PeTTaGroundingV1 *petta;
} Ground;

static bool ground_open(Ground *g, GSLTPresentationGroundingKindV1 kind, TermUniverse *u) {
    memset(g, 0, sizeof *g);
    g->kind = kind;
    if (kind == GSLT_PRES_GROUNDING_PETTA) {
        g->petta = petta_grounding_v1_new(u);
        return g->petta != NULL;
    }
    g->host = parser_host_projection_v1_new(u);
    if (g->host && kind == GSLT_PRES_GROUNDING_RELAY)
        parser_host_projection_v1_set_namespace_sugar(g->host, false);
    return g->host != NULL;
}

static void ground_close(Ground *g) {
    if (g->petta) petta_grounding_v1_free(g->petta);
    if (g->host) parser_host_projection_v1_free(g->host);
    memset(g, 0, sizeof *g);
}

static bool ground_begin(Ground *g) {
    return g->petta ? petta_grounding_v1_begin_form(g->petta)
                    : parser_host_projection_v1_begin_form(g->host);
}

/* The name of the symbol or variable ID.  A symbol that is only data has a
 * name and no number. */
static const char *name_text(const TermUniverse *u, AtomId id, size_t *n) {
    const Atom *named = term_universe_get_atom(u, id);
    *n = atom_symbol_length(named);
    return atom_symbol_bytes(named);
}

static bool same_text(const char *a, size_t an, const char *b, size_t bn) {
    return an == bn && memcmp(a, b, an) == 0;
}

/* The child K of the expression ID.  One that holds such a name is stored as
 * it is, and its children have no place of their own yet. */
static AtomId child_of(TermUniverse *u, AtomId id, CettaExprIndex k) {
    if (tu_hdr(u, id)) return tu_child(u, id, k);
    const Atom *whole = term_universe_get_atom(u, id);
    return whole && whole->kind == ATOM_EXPR && k < whole->expr.len
        ? term_universe_store_atom_id(u, NULL, whole->expr.elems[k]) : CETTA_ATOM_ID_NONE;
}

static AtomId ground_word(Ground *g, const uint8_t *b, size_t n) {
    return g->petta ? petta_grounding_v1_word(g->petta, b, n)
                    : parser_host_projection_v1_word_bytes(g->host, b, n);
}

static AtomId ground_variable(Ground *g, const uint8_t *b, size_t n) {
    if (g->petta) return petta_grounding_v1_variable(g->petta, b, n);
    if (n == 0) return parser_host_projection_v1_word_bytes(g->host, (const uint8_t *)"$", 1u);
    if (g->kind != GSLT_PRES_GROUNDING_RELAY && n == 1 && b[0] == '_')
        return parser_host_projection_v1_anonymous_variable(g->host);
    return parser_host_projection_v1_variable_bytes(g->host, b, n);
}

static AtomId ground_string(Ground *g, const uint8_t *b, size_t n) {
    return g->petta ? petta_grounding_v1_string(g->petta, b, n)
                    : parser_host_projection_v1_string_bytes(g->host, b, n);
}

static AtomId ground_expression(Ground *g, const AtomId *kids, size_t n) {
    return g->petta ? petta_grounding_v1_expression(g->petta, kids, n)
                    : parser_host_projection_v1_expression(g->host, kids, (CettaExprLen)n);
}

/* ------------------------------------------------------------ lexing */

typedef struct {
    uint32_t start, end;
    int term;
    int raw_term; /* the token a reserved word was lexed as, or -1 */
    bool virt;    /* inserted by layout: no text */
} Tok;

/* the comments a reading skipped: their text spans, in order */
typedef struct {
    uint32_t *start, *end;
    size_t n, cap;
} CommentCap;

static bool comment_cap_push(CommentCap *c, uint32_t a, uint32_t b) {
    if (!c) return true;
    if (c->n == c->cap) {
        size_t nc = c->cap ? c->cap * 2 : 32;
        uint32_t *s = realloc(c->start, nc * sizeof *s);
        if (!s) return false;
        c->start = s;
        uint32_t *e = realloc(c->end, nc * sizeof *e);
        if (!e) return false;
        c->end = e;
        c->cap = nc;
    }
    c->start[c->n] = a;
    c->end[c->n] = b;
    c->n++;
    return true;
}

static size_t utf8_decode(const uint8_t *s, size_t n, size_t i, uint32_t *cp) {
    uint8_t c = s[i];
    if (c < 0x80) { *cp = c; return 1; }
    if ((c & 0xE0) == 0xC0 && i + 1 < n && (s[i + 1] & 0xC0) == 0x80) {
        *cp = (uint32_t)(c & 0x1F) << 6 | (s[i + 1] & 0x3F);
        return *cp >= 0x80 ? 2 : 0;
    }
    if ((c & 0xF0) == 0xE0 && i + 2 < n && (s[i + 1] & 0xC0) == 0x80 && (s[i + 2] & 0xC0) == 0x80) {
        *cp = (uint32_t)(c & 0x0F) << 12 | (uint32_t)(s[i + 1] & 0x3F) << 6 | (s[i + 2] & 0x3F);
        return *cp >= 0x800 && (*cp < 0xD800 || *cp > 0xDFFF) ? 3 : 0;
    }
    if ((c & 0xF8) == 0xF0 && i + 3 < n && (s[i + 1] & 0xC0) == 0x80 && (s[i + 2] & 0xC0) == 0x80 &&
        (s[i + 3] & 0xC0) == 0x80) {
        *cp = (uint32_t)(c & 0x07) << 18 | (uint32_t)(s[i + 1] & 0x3F) << 12 | (uint32_t)(s[i + 2] & 0x3F) << 6 |
              (s[i + 3] & 0x3F);
        return *cp >= 0x10000 && *cp < 0x110000 ? 4 : 0;
    }
    return 0;
}

static int class_of(const GSLTPresentationTablesV1 *tb, uint32_t cp) {
    if (cp < 256) return tb->class_of_low[cp];
    int lo = 0, hi = (int)tb->n_high - 1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        if (cp < tb->high_lo[mid]) hi = mid - 1;
        else if (cp > tb->high_hi[mid]) lo = mid + 1;
        else return tb->high_class[mid];
    }
    return -1;
}

static void line_col(const uint8_t *s, size_t pos, unsigned *line, unsigned *col) {
    unsigned l = 1, c = 1;
    for (size_t i = 0; i < pos; i++) {
        if (s[i] == '\n') { l++; c = 1; } else if ((s[i] & 0xC0) != 0x80) c++;
    }
    *line = l;
    *col = c;
}

static bool starts_with(const uint8_t *s, size_t n, size_t i, const char *lit) {
    size_t k = strlen(lit);
    return k && i + k <= n && memcmp(s + i, lit, k) == 0;
}

/* The terminal a lexeme denotes when it is a reserved word, or -1. */
static int reserved_terminal(const GSLTPresentationTablesV1 *tb, const uint8_t *s, size_t len) {
    for (uint16_t r = 0; r < tb->n_reserved; r++) {
        const char *w = tb->reserved_text[r];
        if (strlen(w) == len && memcmp(w, s, len) == 0) return tb->reserved_terminal[r];
    }
    return -1;
}

/* 1 a token, 0 end of input, -1 an error; CAP, when given, receives the
   text spans of the comments skipped */
static int lex_next_cap(const GSLTPresentationTablesV1 *tb, const uint8_t *s, size_t n, size_t *pos, Tok *tok,
                        char *err, size_t errsz, CommentCap *cap) {
    size_t i = *pos;
    for (;;) {
        if (i >= n) { *pos = i; return 0; }
        bool skipped = false;
        for (uint16_t k = 0; k < tb->n_line_comments && !skipped; k++) {
            if (starts_with(s, n, i, tb->line_comment[k])) {
                size_t body = i + strlen(tb->line_comment[k]);
                while (i < n && s[i] != '\n') i++;
                if (!comment_cap_push(cap, (uint32_t)body, (uint32_t)i)) return -1;
                skipped = true;
            }
        }
        for (uint16_t k = 0; k < tb->n_block_comments && !skipped; k++) {
            if (starts_with(s, n, i, tb->block_open[k])) {
                size_t j = i + strlen(tb->block_open[k]);
                while (j < n && !starts_with(s, n, j, tb->block_close[k])) j++;
                if (j >= n) {
                    unsigned l, c;
                    line_col(s, i, &l, &c);
                    set_error(err, errsz, "line %u, column %u: unterminated comment", l, c);
                    return -1;
                }
                if (!comment_cap_push(cap, (uint32_t)(i + strlen(tb->block_open[k])), (uint32_t)j)) return -1;
                i = j + strlen(tb->block_close[k]);
                skipped = true;
            }
        }
        if (skipped) continue;
        int st = 0, last_rule = -1;
        size_t j = i, last_end = i;
        while (j < n) {
            uint32_t cp;
            size_t w = utf8_decode(s, n, j, &cp);
            if (!w) break;
            int c = class_of(tb, cp);
            if (c < 0) break;
            int nx = tb->dfa_next[(size_t)st * tb->n_classes + (size_t)c];
            if (nx < 0) break;
            st = nx;
            j += w;
            if (tb->dfa_accept[st] >= 0) { last_rule = tb->dfa_accept[st]; last_end = j; }
        }
        if (last_rule < 0) {
            unsigned l, c;
            line_col(s, i, &l, &c);
            uint32_t cp = 0;
            size_t w = utf8_decode(s, n, i, &cp);
            if (!w) set_error(err, errsz, "line %u, column %u: invalid UTF-8", l, c);
            else set_error(err, errsz, "line %u, column %u: no token begins with '%.*s'", l, c, (int)w, s + i);
            return -1;
        }
        if (tb->rule_kind[last_rule] == GSLT_PRES_RULE_TRIVIA) { i = last_end; continue; }
        tok->start = (uint32_t)i;
        tok->end = (uint32_t)last_end;
        tok->raw_term = -1;
        tok->virt = false;
        if (tb->rule_kind[last_rule] == GSLT_PRES_RULE_SYMBOL) {
            tok->term = tb->rule_terminal[last_rule];
        } else {
            int r = reserved_terminal(tb, s + i, last_end - i);
            tok->term = r >= 0 ? r : tb->rule_terminal[last_rule];
            if (r >= 0 && tb->terminal_kind[r] == GSLT_PRES_TERM_KEYWORD) tok->raw_term = tb->rule_terminal[last_rule];
        }
        *pos = last_end;
        return 1;
    }
}

static int lex_next(const GSLTPresentationTablesV1 *tb, const uint8_t *s, size_t n, size_t *pos, Tok *tok,
                    char *err, size_t errsz) {
    return lex_next_cap(tb, s, n, pos, tok, err, errsz, NULL);
}

/* ------------------------------------------------------------ layout */

/* A token with its position (BNFC's layout works on lines and columns); an
   inserted token has no text; `extra` carries the token a keyword was
   lexed as. */
typedef CettaBnfcLayoutTokenV1 LTok;
typedef CettaBnfcLayoutTokensV1 LToks;

/* Interpolated strings (the tables' interp fields): a stack of regions over
   the lexer.  A region is the literal text of a string, a field of it, or a
   field's format spec; outside every region, and inside a field, the
   lexer's own tokens are read. */
enum { REGION_TEXT, REGION_FIELD, REGION_SPEC };

typedef struct {
    uint8_t kind;
    bool raw;            /* text: backslashes keep no named escape */
    bool resumed;        /* spec: a nested field just closed */
    uint32_t quote, quote_len; /* text: its closing quote, a span of the opener */
    uint32_t depth;      /* field: brackets open inside it */
} Region;

static bool region_push(Region **rs, size_t *nr, size_t *cr, Region r) {
    if (*nr == *cr) {
        size_t nc = *cr ? *cr * 2 : 16;
        Region *v = realloc(*rs, nc * sizeof *v);
        if (!v) return false;
        *rs = v;
        *cr = nc;
    }
    (*rs)[(*nr)++] = r;
    return true;
}

static bool lex_tok_push(LToks *out, size_t a, size_t b, int term, int raw) {
    LTok k = {.start = (uint32_t)a, .end = (uint32_t)b, .term = term, .extra = raw};
    return cetta_bnfc_layout_v1_push(out, k);
}

static size_t utf8_width(const uint8_t *s, size_t n, size_t i) {
    uint32_t cp;
    size_t w = utf8_decode(s, n, i, &cp);
    return w ? w : 1;
}

static int lex_regions(const GSLTPresentationTablesV1 *tb, const uint8_t *s, size_t n, LToks *out, char *err,
                       size_t errsz, CommentCap *cap) {
    Region *rs = NULL;
    size_t nr = 0, cr = 0, pos = 0, opened = 0;
    int rc = -1;
    const char *fo = tb->terminal_text[tb->interp_field_open], *fc = tb->terminal_text[tb->interp_field_close];
    size_t fol = strlen(fo), fcl = strlen(fc);
#define RG_FAIL(p, msg) do { unsigned l_, c_; line_col(s, (p), &l_, &c_); \
        set_error(err, errsz, "line %u, column %u: %s", l_, c_, (msg)); goto rg_done; } while (0)
#define RG_TOK(a, b, term) do { if (!lex_tok_push(out, (a), (b), (term), -1)) goto rg_oom; } while (0)
    for (;;) {
        Region *top = nr ? &rs[nr - 1] : NULL;
        if (!top || top->kind == REGION_FIELD) {
            Tok tok;
            int r = lex_next_cap(tb, s, n, &pos, &tok, err, errsz, cap);
            if (r < 0) goto rg_done;
            if (r == 0) {
                if (nr) RG_FAIL(opened, "unterminated interpolated string");
                break;
            }
            if (top && top->depth == 0 && tok.term != tb->interp_spec) {
                /* at a field's top level the spec delimiter ends the
                   expression, whatever longer token begins with it (x:=1
                   is x with the spec =1, as PEP 701 reads it) */
                const char *spec_text = tb->terminal_text[tb->interp_spec];
                size_t sl = strlen(spec_text);
                if (tok.end - tok.start > sl && memcmp(s + tok.start, spec_text, sl) == 0) {
                    tok.term = tb->interp_spec;
                    tok.raw_term = -1;
                    tok.end = tok.start + (uint32_t)sl;
                    pos = tok.end;
                }
            }
            if (!lex_tok_push(out, tok.start, tok.end, tok.term, tok.raw_term)) goto rg_oom;
            if (top) {
                if (top->depth == 0 && tok.term == tb->interp_field_close) {
                    nr--; /* the field ends */
                    if (nr && rs[nr - 1].kind == REGION_SPEC) rs[nr - 1].resumed = true;
                    continue;
                }
                if (top->depth == 0 && tok.term == tb->interp_spec) {
                    Region spec = {REGION_SPEC, false, false, 0, 0, 0};
                    if (!region_push(&rs, &nr, &cr, spec)) goto rg_oom;
                    continue;
                }
                int kind = tb->terminal_bracket ? tb->terminal_bracket[tok.term]
                         : tok.term == tb->interp_field_open ? 1 : tok.term == tb->interp_field_close ? 2 : 0;
                if (kind == 1) top->depth++;
                else if (kind == 2 && top->depth > 0) top->depth--;
            }
            if (tok.term == tb->interp_open) {
                /* the closing quote is the opener's text after its letters */
                uint32_t q = tok.start;
                for (uint32_t i = tok.start; i < tok.end; i++)
                    if ((s[i] >= 'a' && s[i] <= 'z') || (s[i] >= 'A' && s[i] <= 'Z')) q = i + 1;
                bool raw = false;
                for (uint32_t i = tok.start; tb->interp_raw && i < q; i++)
                    if (strchr(tb->interp_raw, s[i])) raw = true;
                Region text = {REGION_TEXT, raw, false, q, tok.end - q, 0};
                if (q == tok.end) RG_FAIL(tok.start, "an interpolated string's opener has no quote");
                if (!region_push(&rs, &nr, &cr, text)) goto rg_oom;
                opened = tok.start;
            }
            continue;
        }
        bool spec = top->kind == REGION_SPEC;
        /* the nearest enclosing string's quote */
        const Region *string_region = top;
        for (size_t k = nr; k-- > 0;)
            if (rs[k].kind == REGION_TEXT) { string_region = &rs[k]; break; }
        size_t start = pos;
        for (;;) {
            if (pos >= n) RG_FAIL(opened, "unterminated interpolated string");
            if (!spec && pos + top->quote_len <= n && memcmp(s + pos, s + top->quote, top->quote_len) == 0) {
                if (pos > start) RG_TOK(start, pos, tb->interp_text);
                RG_TOK(pos, pos + top->quote_len, tb->interp_close);
                pos += top->quote_len;
                nr--;
                break;
            }
            if (starts_with(s, n, pos, fo)) {
                if (!spec && starts_with(s, n, pos + fol, fo)) {
                    /* a doubled bracket is one literal bracket: the text so
                       far ends with the pair (CPython's tokenizer reports the
                       text without the second; print_tokens does too) */
                    RG_TOK(start, pos + 2 * fol, tb->interp_text);
                    pos += 2 * fol;
                    start = pos;
                    continue;
                }
                /* a spec's text before a nested field is emitted only when
                   there is some; before its closing bracket, after a nested
                   field, it is emitted even when empty (as CPython's
                   tokenizer does) */
                if (pos > start) RG_TOK(start, pos, tb->interp_text);
                top->resumed = false;
                RG_TOK(pos, pos + fol, tb->interp_field_open);
                pos += fol;
                Region field = {REGION_FIELD, false, false, 0, 0, 0};
                if (!region_push(&rs, &nr, &cr, field)) goto rg_oom;
                break;
            }
            if (starts_with(s, n, pos, fc)) {
                if (!spec) {
                    if (!starts_with(s, n, pos + fcl, fc))
                        RG_FAIL(pos, "a single closing field bracket in an interpolated string's text");
                    RG_TOK(start, pos + 2 * fcl, tb->interp_text);
                    pos += 2 * fcl;
                    start = pos;
                    continue;
                }
                /* the spec ends, and its field with it */
                if (pos > start || top->resumed) RG_TOK(start, pos, tb->interp_text);
                RG_TOK(pos, pos + fcl, tb->interp_field_close);
                pos += fcl;
                nr -= 2;
                if (nr && rs[nr - 1].kind == REGION_SPEC) rs[nr - 1].resumed = true;
                break;
            }
            uint8_t c = s[pos];
            if (c == '\\' && pos + 1 < n) {
                if (starts_with(s, n, pos + 1, fo) || starts_with(s, n, pos + 1, fc)) {
                    pos++; /* a backslash before a field bracket is text; the bracket is read */
                    continue;
                }
                if (!string_region->raw && tb->interp_named && tb->interp_named[0] &&
                    (uint8_t)tb->interp_named[0] == s[pos + 1] && starts_with(s, n, pos + 2, fo)) {
                    size_t j = pos + 2 + fol; /* a named escape runs to the closing bracket */
                    while (j < n && !starts_with(s, n, j, fc)) j++;
                    if (j >= n) RG_FAIL(pos, "unterminated named escape in an interpolated string");
                    pos = j + fcl;
                    /* its closing bracket ends the text, as a doubled one does */
                    RG_TOK(start, pos, tb->interp_text);
                    start = pos;
                    continue;
                }
                pos++;
                pos += utf8_width(s, n, pos);
                continue;
            }
            if ((c == '\n' || c == '\r') && string_region->quote_len == 1)
                RG_FAIL(pos, "unterminated interpolated string: a line end before its quote");
            pos += utf8_width(s, n, pos);
        }
    }
    cetta_bnfc_layout_v1_positions(s, n, out->v, out->n);
    rc = 0;
    goto rg_done;
rg_oom:
    set_error(err, errsz, "out of memory reading interpolated strings");
rg_done:
#undef RG_FAIL
#undef RG_TOK
    free(rs);
    return rc;
}

/* Every token, with its line and column (a tab advances to the next
   multiple of 8, as BNFC's lexer counts). */
static int lex_all(const GSLTPresentationTablesV1 *tb, const uint8_t *s, size_t n, LToks *out, char *err,
                   size_t errsz, CommentCap *cap) {
    if (tb->interp) return lex_regions(tb, s, n, out, err, errsz, cap);
    size_t pos = 0;
    for (;;) {
        Tok tok;
        int r = lex_next_cap(tb, s, n, &pos, &tok, err, errsz, cap);
        if (r < 0) return -1;
        if (r == 0) break;
        LTok k = {.start = tok.start, .end = tok.end, .term = tok.term, .extra = tok.raw_term};
        if (!cetta_bnfc_layout_v1_push(out, k)) return -1;
    }
    cetta_bnfc_layout_v1_positions(s, n, out->v, out->n);
    return 0;
}

/* BNFC's layout resolution, shared with the run-time token route
   (native/bnfc_layout_v1.h). */
static int resolve_layout(const GSLTPresentationTablesV1 *tb, const LToks *in, LToks *out, char *err,
                          size_t errsz) {
    CettaBnfcLayoutRulesV1 rules = {tb->layout_open, tb->layout_sep, tb->layout_close, tb->layout_toplevel,
                                    tb->terminal_layout, tb->n_terminals};
    char lerr[256] = "";
    if (!cetta_bnfc_layout_v1_resolve(&rules, in->v, in->n, out, lerr, sizeof lerr)) {
        set_error(err, errsz, "%s", lerr);
        return -1;
    }
    return 0;
}

/* The offside rule of indented blocks (native/offside_layout_v1.h); TRIVIA,
   when given, receives the comments and the line ends that end no logical
   line. */
static int resolve_offside(const GSLTPresentationTablesV1 *tb, const uint8_t *s, size_t n, const LToks *in,
                           LToks *out, CettaOffsideTriviasV1 *trivia, char *err, size_t errsz) {
    CettaOffsideLayoutRulesV1 rules = {tb->offside_newline, tb->offside_indent, tb->offside_dedent,
                                       tb->terminal_bracket, tb->n_terminals, tb->offside_continuation,
                                       tb->line_comment, tb->n_line_comments};
    char lerr[256] = "";
    if (!cetta_offside_layout_v1_resolve(&rules, s, n, in->v, in->n, out, trivia, lerr, sizeof lerr)) {
        set_error(err, errsz, "%s", lerr);
        return -1;
    }
    return 0;
}

/* Soft keywords (the tables' has_soft), over the resolved tokens: a keyword
   with a line or a following-token condition is one only where it holds, and
   is otherwise the token it was lexed as; a keyword soft by the grammar stays
   for the parser to decide; every other keyword is hard. */
static void resolve_soft(const GSLTPresentationTablesV1 *tb, LToks *toks) {
    for (size_t i = 0; i < toks->n; i++) {
        LTok *t = &toks->v[i];
        if (t->term < 0 || tb->terminal_kind[t->term] != GSLT_PRES_TERM_KEYWORD || t->extra < 0) continue;
        int kind = tb->terminal_soft[t->term];
        if (kind == 3) continue; /* the parser decides */
        bool keep = true;
        if (kind == 1) {
            /* the first token of its logical line, which ends with the terminal */
            bool first = i == 0;
            if (!first && tb->offside) {
                int prev = toks->v[i - 1].term;
                first = prev == tb->offside_newline || prev == tb->offside_indent || prev == tb->offside_dedent;
            }
            int last = -1;
            for (size_t j = i + 1; j < toks->n && toks->v[j].term != tb->offside_newline; j++)
                last = toks->v[j].term;
            keep = first && last == tb->terminal_soft_arg[t->term];
        } else if (kind == 2) {
            /* before a token of the category, or a soft keyword lexed as one
               (a hard keyword is never a name) */
            const LTok *next = i + 1 < toks->n ? &toks->v[i + 1] : NULL;
            int arg = tb->terminal_soft_arg[t->term];
            keep = next && (next->term == arg ||
                            (next->extra == arg && tb->terminal_kind[next->term] == GSLT_PRES_TERM_KEYWORD &&
                             tb->terminal_soft[next->term] != 0));
        }
        if (kind && !keep) t->term = t->extra;
        t->extra = -1; /* decided: the parser reads it as it stands */
    }
}

/* The parser's tokens: lexed as it goes, or resolved for layout first. */
typedef struct {
    const GSLTPresentationTablesV1 *tb;
    const uint8_t *s;
    size_t n, pos;
    const LToks *arr;
    size_t idx;
    CommentCap *cap;
} TokSrc;

static int src_next(TokSrc *ts, Tok *tok, char *err, size_t errsz) {
    if (ts->arr) {
        if (ts->idx >= ts->arr->n) return 0;
        const LTok *k = &ts->arr->v[ts->idx++];
        tok->start = k->start;
        tok->end = k->end;
        tok->term = k->term;
        tok->raw_term = k->extra;
        tok->virt = k->virt;
        return 1;
    }
    return lex_next_cap(ts->tb, ts->s, ts->n, &ts->pos, tok, err, errsz, ts->cap);
}

/* the terminal of TEXT when it lexes as exactly one token, else -1; with RAW,
   the token a keyword was lexed as (a keyword is a name where the grammar
   cannot take the keyword) */
static int lex_single_as(const GSLTPresentationTablesV1 *tb, const char *text, size_t len, bool raw) {
    size_t pos = 0;
    Tok tok;
    char err[8] = "";
    if (lex_next(tb, (const uint8_t *)text, len, &pos, &tok, err, sizeof err) != 1) return -1;
    if (tok.start != 0 || tok.end != len) return -1;
    return raw && tok.raw_term >= 0 ? tok.raw_term : tok.term;
}

static int lex_single(const GSLTPresentationTablesV1 *tb, const char *text, size_t len) {
    return lex_single_as(tb, text, len, false);
}

/* Whether the parser could shift TERM from the state stack, after the
   reductions it would make first: an LALR(1) table may reduce on a
   terminal it later rejects, so the first action alone does not tell. */
/* Whether the parser can take TERM from the stack made of the real stack's
   first K states and then the NE states of EXTRA (its own copy). */
static bool lr_viable_from(const GSLTPresentationTablesV1 *tb, const int *states, size_t k,
                           const int *over, int nover, int term) {
    int extra[256];
    int ne = nover;
    for (int i = 0; i < nover; i++) extra[i] = over[i];
    for (int guard = 0; guard < 100000; guard++) {
        int st = ne ? extra[ne - 1] : states[k - 1];
        int16_t act = tb->action[(size_t)st * tb->n_terminals + (size_t)term];
        if (act == 0) return false;
        if (act > 0) return true; /* a shift, or the accepting action */
        int p = -act - 1;
        int len = tb->prod_len[p];
        while (len > 0) {
            if (ne) ne--;
            else if (k > 1) k--;
            else return false;
            len--;
        }
        int top = ne ? extra[ne - 1] : states[k - 1];
        int to = tb->goto_[(size_t)top * tb->n_nonterminals + (size_t)tb->prod_lhs[p]];
        if (to < 0 || ne == 256) return false;
        extra[ne++] = to;
    }
    return false;
}

/* Whether the parser can take T1 and then T2 (or its other reading T2RAW, a
   soft keyword's name): T1's reductions and shift simulated, T2 asked of the
   stack they leave. */
static bool lr_viable_then(const GSLTPresentationTablesV1 *tb, const int *states, size_t sp,
                           int t1, int t2, int t2raw) {
    int extra[256];
    int ne = 0;
    size_t k = sp;
    for (int guard = 0; guard < 100000; guard++) {
        int st = ne ? extra[ne - 1] : states[k - 1];
        int16_t act = tb->action[(size_t)st * tb->n_terminals + (size_t)t1];
        if (act == 0 || act == GSLT_PRES_ACCEPT) return false;
        if (act > 0) {
            if (ne == 256) return false;
            extra[ne++] = act - 1;
            return lr_viable_from(tb, states, k, extra, ne, t2) ||
                   (t2raw >= 0 && lr_viable_from(tb, states, k, extra, ne, t2raw));
        }
        int p = -act - 1;
        int len = tb->prod_len[p];
        while (len > 0) {
            if (ne) ne--;
            else if (k > 1) k--;
            else return false;
            len--;
        }
        int top = ne ? extra[ne - 1] : states[k - 1];
        int to = tb->goto_[(size_t)top * tb->n_nonterminals + (size_t)tb->prod_lhs[p]];
        if (to < 0 || ne == 256) return false;
        extra[ne++] = to;
    }
    return false;
}

static bool lr_viable(const GSLTPresentationTablesV1 *tb, const int *states, size_t sp, int term) {
    int extra[256];
    int ne = 0;
    size_t k = sp;
    for (int guard = 0; guard < 100000; guard++) {
        int st = ne ? extra[ne - 1] : states[k - 1];
        int16_t act = tb->action[(size_t)st * tb->n_terminals + (size_t)term];
        if (act == 0) return false;
        if (act > 0) return true; /* a shift, or the accepting action */
        int p = -act - 1;
        int len = tb->prod_len[p];
        while (len > 0) {
            if (ne) ne--;
            else if (k > 1) k--;
            else return false;
            len--;
        }
        int top = ne ? extra[ne - 1] : states[k - 1];
        int to = tb->goto_[(size_t)top * tb->n_nonterminals + (size_t)tb->prod_lhs[p]];
        if (to < 0 || ne == 256) return false;
        extra[ne++] = to;
    }
    return false;
}

/* ------------------------------------------------------------ reading */

enum { V_NONE = 0, V_ATOM, V_LIST, V_RUN, V_TOKEN };

typedef struct {
    uint8_t kind;
    AtomId id;           /* V_ATOM, V_RUN */
    uint32_t head, len;  /* V_LIST: first cell, length; V_TOKEN: start, end */
    uint32_t pos;        /* where its text begins, or UINT32_MAX */
    uint32_t node;       /* its node in a recorded parse tree (the lint) */
    uint32_t end;        /* where its text ends, or 0 */
    uint32_t prev_end;   /* where the token before its text ends */
} Val;

/* The parse tree a reading records for the lint: a node per token and per
   reduction, with its production, its children and its atom. */
typedef struct {
    int16_t prod;        /* -1 for a token */
    uint32_t first_kid, n_kids;
    AtomId atom;         /* the node's atom, or CETTA_ATOM_ID_NONE */
    uint32_t pos;
} LNode;

typedef struct {
    LNode *nodes;
    uint32_t n, cap;
    uint32_t *kids;
    uint32_t nk, capk;
    uint32_t root;
} LintTree;

static bool lint_node(LintTree *lt, int16_t prod, const Val *kids, int n_kids, AtomId atom, uint32_t pos,
                      uint32_t *out) {
    if (lt->n == lt->cap) {
        uint32_t nc = lt->cap ? lt->cap * 2u : 1024u;
        LNode *nn = realloc(lt->nodes, (size_t)nc * sizeof *nn);
        if (!nn) return false;
        lt->nodes = nn;
        lt->cap = nc;
    }
    while (lt->nk + (uint32_t)n_kids > lt->capk) {
        uint32_t nc = lt->capk ? lt->capk * 2u : 1024u;
        uint32_t *nk = realloc(lt->kids, (size_t)nc * sizeof *nk);
        if (!nk) return false;
        lt->kids = nk;
        lt->capk = nc;
    }
    LNode *node = &lt->nodes[lt->n];
    node->prod = prod;
    node->first_kid = lt->nk;
    node->n_kids = (uint32_t)n_kids;
    node->atom = atom;
    node->pos = pos;
    for (int k = 0; k < n_kids; k++) lt->kids[lt->nk++] = kids[k].node;
    *out = lt->n++;
    return true;
}

typedef struct {
    Val v;
    uint32_t next;
} Cell;

#define NIL UINT32_MAX

typedef struct {
    const GSLTPresentationTablesV1 *tb;
    TermUniverse *u;
    Ground g;
    const uint8_t *src;
    size_t src_len;
    Cell *cells;
    uint32_t n_cells, cap_cells;
    AtomId *tmp;
    size_t n_tmp, cap_tmp;
    AtomId *consts;
    char *err;
    size_t errsz;
    char *buf; /* token text scratch */
    size_t cap_buf;
    /* channel scopes: the channels each category named, and per open
       scope the heights its channels start at */
    AtomId *chs[GSLT_PRES_MAX_CHANNELS];
    size_t ch_len[GSLT_PRES_MAX_CHANNELS], ch_cap[GSLT_PRES_MAX_CHANNELS];
    size_t (*scopes)[GSLT_PRES_MAX_CHANNELS];
    size_t n_scopes, cap_scopes;
    uint32_t scope_pos;
    /* positions: the span of the production being reduced, the span of its
       text with the trivia around it, and the starts of the text's lines,
       built on first use */
    uint32_t span_pos, span_end;
    uint32_t full_pos, full_end;
    uint32_t *line_starts;
    size_t n_lines;
} Rd;

/* line (from 1) and byte column (from 0) of byte P */
static bool rd_place(Rd *r, uint32_t p, uint32_t *line, uint32_t *col) {
    if (!r->line_starts) {
        size_t n = 1;
        for (size_t i = 0; i < r->src_len; i++) if (r->src[i] == '\n') n++;
        r->line_starts = malloc(n * sizeof *r->line_starts);
        if (!r->line_starts) return false;
        r->line_starts[0] = 0;
        r->n_lines = 1;
        for (size_t i = 0; i < r->src_len; i++)
            if (r->src[i] == '\n') r->line_starts[r->n_lines++] = (uint32_t)(i + 1);
    }
    size_t lo = 0, hi = r->n_lines - 1;
    while (lo < hi) {
        size_t mid = (lo + hi + 1) / 2;
        if (r->line_starts[mid] <= p) lo = mid; else hi = mid - 1;
    }
    *line = (uint32_t)lo + 1;
    *col = p - r->line_starts[lo];
    return true;
}

static bool scope_open(Rd *r) {
    if (r->n_scopes == r->cap_scopes) {
        size_t nc = r->cap_scopes ? r->cap_scopes * 2 : 8;
        size_t (*s)[GSLT_PRES_MAX_CHANNELS] = realloc(r->scopes, nc * sizeof *s);
        if (!s) return false;
        r->scopes = s;
        r->cap_scopes = nc;
    }
    for (int k = 0; k < GSLT_PRES_MAX_CHANNELS; k++) r->scopes[r->n_scopes][k] = r->ch_len[k];
    r->n_scopes++;
    return true;
}

static void scope_close(Rd *r) {
    if (!r->n_scopes) return;
    r->n_scopes--;
    for (int k = 0; k < GSLT_PRES_MAX_CHANNELS; k++) r->ch_len[k] = r->scopes[r->n_scopes][k];
}

static bool channel_push(Rd *r, int k, AtomId id) {
    if (r->ch_len[k] == r->ch_cap[k]) {
        size_t nc = r->ch_cap[k] ? r->ch_cap[k] * 2 : 16;
        AtomId *c = realloc(r->chs[k], nc * sizeof *c);
        if (!c) return false;
        r->chs[k] = c;
        r->ch_cap[k] = nc;
    }
    r->chs[k][r->ch_len[k]++] = id;
    return true;
}

static bool cell_push(Rd *r, Val v, uint32_t next, uint32_t *out) {
    if (r->n_cells == r->cap_cells) {
        uint32_t nc = r->cap_cells ? r->cap_cells * 2u : 1024u;
        Cell *c = realloc(r->cells, (size_t)nc * sizeof *c);
        if (!c) return false;
        r->cells = c;
        r->cap_cells = nc;
    }
    r->cells[r->n_cells].v = v;
    r->cells[r->n_cells].next = next;
    *out = r->n_cells++;
    return true;
}

static bool tmp_push(Rd *r, AtomId id) {
    if (r->n_tmp == r->cap_tmp) {
        size_t nc = r->cap_tmp ? r->cap_tmp * 2u : 256u;
        AtomId *t = realloc(r->tmp, nc * sizeof *t);
        if (!t) return false;
        r->tmp = t;
        r->cap_tmp = nc;
    }
    r->tmp[r->n_tmp++] = id;
    return true;
}

static uint8_t *scratch(Rd *r, size_t n) {
    if (n + 1 > r->cap_buf) {
        size_t nc = n + 64;
        char *b = realloc(r->buf, nc);
        if (!b) return NULL;
        r->buf = b;
        r->cap_buf = nc;
    }
    return (uint8_t *)r->buf;
}

/* a leaf from a token, as the production's token form reads it */
static AtomId leaf_of(Rd *r, int kind, uint32_t a, uint32_t b) {
    const uint8_t *s = r->src + a;
    size_t n = b - a;
    switch (kind) {
    case GSLT_PRES_LEAF_VAR:
        return n >= 1 && s[0] == '$' ? ground_variable(&r->g, s + 1, n - 1) : CETTA_ATOM_ID_NONE;
    case GSLT_PRES_LEAF_VARIABLE_NAME:
        return n && s[0] != '$' ? ground_variable(&r->g, s, n) : CETTA_ATOM_ID_NONE;
    case GSLT_PRES_LEAF_WORD:
        if (n >= 1 && s[0] == '$') return ground_variable(&r->g, s + 1, n - 1);
        return ground_word(&r->g, s, n);
    case GSLT_PRES_LEAF_NAME:
    case GSLT_PRES_LEAF_NUMBER:
        return ground_word(&r->g, s, n);
    case GSLT_PRES_LEAF_NEGATIVE: {
        uint8_t *t = scratch(r, n + 1);
        if (!t) return CETTA_ATOM_ID_NONE;
        t[0] = '-';
        memcpy(t + 1, s, n);
        return ground_word(&r->g, t, n + 1);
    }
    case GSLT_PRES_LEAF_QUOTED:
    case GSLT_PRES_LEAF_QUOTED_VAR: {
        bool variable = kind == GSLT_PRES_LEAF_QUOTED_VAR;
        size_t start = variable ? 2 : 1;
        if (n <= start + 1 || (variable && s[0] != '$') ||
            s[start - 1] != '`' || s[n - 1] != '`') return CETTA_ATOM_ID_NONE;
        uint8_t *t = scratch(r, n);
        size_t k = 0;
        if (!t) return CETTA_ATOM_ID_NONE;
        for (size_t i = start; i + 1 < n; i++) {
            if (s[i] == '\\' && i + 2 < n) i++;
            t[k++] = s[i];
        }
        if (!k) return CETTA_ATOM_ID_NONE;
        return variable ? ground_variable(&r->g, t, k) : ground_word(&r->g, t, k);
    }
    case GSLT_PRES_LEAF_STRING: {
        if (n < 2) return CETTA_ATOM_ID_NONE;
        uint8_t *t = scratch(r, n);
        size_t k = 0;
        if (!t) return CETTA_ATOM_ID_NONE;
        for (size_t i = 1; i + 1 < n; i++) {
            uint8_t c = s[i];
            if (c == '\\' && i + 2 < n) {
                uint8_t e = s[++i];
                switch (e) {
                case 'n': c = '\n'; break;
                case 't': c = '\t'; break;
                case 'r': c = '\r'; break;
                case 'f': c = '\f'; break;
                default: c = e; break;
                }
            }
            t[k++] = c;
        }
        return ground_string(&r->g, t, k);
    }
    case GSLT_PRES_LEAF_TEXT:
        return ground_string(&r->g, s, n);
    case GSLT_PRES_LEAF_RAW:
        /* r#"..."# */
        if (n < 5) return CETTA_ATOM_ID_NONE;
        return ground_string(&r->g, s + 3, n - 5);
    default:
        return CETTA_ATOM_ID_NONE;
    }
}

static AtomId val_leaf_atom(Rd *r, Val v) {
    switch (v.kind) {
    case V_ATOM: return v.id;
    case V_TOKEN:
        if (r->tb->token_default) return leaf_of(r, r->tb->token_default, v.head, v.len);
        return ground_word(&r->g, r->src + v.head, v.len - v.head);
    case V_RUN:
        set_error(r->err, r->errsz, "a !-statement inside an expression");
        return CETTA_ATOM_ID_NONE;
    default: return CETTA_ATOM_ID_NONE;
    }
}

typedef struct {
    uint32_t cell;
    uint32_t rem;
    size_t tmp_base;
} ValAtomFrame;

static AtomId val_atom(Rd *r, Val root) {
    if (root.kind != V_LIST) return val_leaf_atom(r, root);
    ValAtomFrame inline_stack[64];
    ValAtomFrame *stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    size_t root_tmp = r->n_tmp;
    stack[sp++] = (ValAtomFrame){.cell = root.head, .rem = root.len, .tmp_base = r->n_tmp};
    AtomId result = CETTA_ATOM_ID_NONE;
    while (sp) {
        ValAtomFrame *f = &stack[sp - 1];
        if (f->cell == NIL || f->rem == 0) {
            size_t base = f->tmp_base;
            AtomId out;
            if (r->tb->lists_cons) {
                /* (LCons item rest) ... (LNil), built from the last item back */
                AtomId nil_head = ground_word(&r->g, (const uint8_t *)"LNil", 4);
                out = ground_expression(&r->g, &nil_head, 1);
                AtomId cons_head = ground_word(&r->g, (const uint8_t *)"LCons", 5);
                for (size_t i = r->n_tmp; out != CETTA_ATOM_ID_NONE && i-- > base;) {
                    AtomId kids[3] = {cons_head, r->tmp[i], out};
                    out = ground_expression(&r->g, kids, 3);
                }
            } else {
                out = ground_expression(&r->g, r->tmp + base, r->n_tmp - base);
            }
            r->n_tmp = base;
            if (out == CETTA_ATOM_ID_NONE) goto fail;
            --sp;
            if (!sp) { result = out; break; }
            if (!tmp_push(r, out)) goto fail;
            continue;
        }
        Val item = r->cells[f->cell].v;
        f->cell = r->cells[f->cell].next;
        --f->rem;
        if (item.kind == V_LIST) {
            if (sp == cap) {
                size_t nc = cap * 2;
                if (nc <= cap || nc > SIZE_MAX / sizeof *stack) goto fail;
                ValAtomFrame *grown = stack == inline_stack
                    ? malloc(nc * sizeof *grown)
                    : realloc(stack, nc * sizeof *grown);
                if (!grown) goto fail;
                if (stack == inline_stack) memcpy(grown, inline_stack, sp * sizeof *grown);
                stack = grown; cap = nc;
            }
            stack[sp++] = (ValAtomFrame){.cell = item.head, .rem = item.len, .tmp_base = r->n_tmp};
        } else {
            AtomId id = val_leaf_atom(r, item);
            if (id == CETTA_ATOM_ID_NONE || !tmp_push(r, id)) goto fail;
        }
    }
    if (stack != inline_stack) free(stack);
    return result;
fail:
    r->n_tmp = root_tmp;
    if (stack != inline_stack) free(stack);
    return CETTA_ATOM_ID_NONE;
}

/* the items of V as list cells */
static bool val_list(Rd *r, Val v, uint32_t *head, uint32_t *len) {
    if (v.kind == V_LIST) { *head = v.head; *len = v.len; return true; }
    AtomId id = val_atom(r, v);
    if (id == CETTA_ATOM_ID_NONE || tu_kind(r->u, id) != ATOM_EXPR) {
        set_error(r->err, r->errsz, "a template puts items in front of an atom that is no expression");
        return false;
    }
    CettaExprLen n = tu_arity(r->u, id);
    uint32_t h = NIL;
    for (CettaExprLen k = n; k > 0; k--) {
        Val e = {V_ATOM, child_of(r->u, id, (CettaExprIndex)(k - 1)), 0, 0};
        if (!cell_push(r, e, h, &h)) return false;
    }
    *head = h;
    *len = (uint32_t)n;
    return true;
}

static bool t_eval(Rd *r, const int32_t **pc, const Val *args, int nargs, Val *out) {
    int32_t op = *(*pc)++;
    switch (op) {
    case GSLT_PRES_T_WORD:
    case GSLT_PRES_T_STRING: {
        int32_t k = *(*pc)++;
        out->kind = V_ATOM;
        out->id = r->consts[k];
        return out->id != CETTA_ATOM_ID_NONE;
    }
    case GSLT_PRES_T_ARG: {
        int32_t i = *(*pc)++;
        if (i < 0 || i >= nargs) return false;
        *out = args[i];
        return true;
    }
    case GSLT_PRES_T_FULL_TEXT:
        out->kind = V_ATOM;
        out->id = ground_string(&r->g, r->src + r->full_pos, r->full_end - r->full_pos);
        return out->id != CETTA_ATOM_ID_NONE;
    case GSLT_PRES_T_SPAN:
    case GSLT_PRES_T_FULL_SPAN: {
        uint32_t place[4];
        uint32_t from = op == GSLT_PRES_T_SPAN ? r->span_pos : r->full_pos;
        uint32_t to = op == GSLT_PRES_T_SPAN ? r->span_end : r->full_end;
        if (!rd_place(r, from, &place[0], &place[1]) || !rd_place(r, to, &place[2], &place[3]))
            return false;
        AtomId kids[5];
        kids[0] = ground_word(&r->g, (const uint8_t *)"Span", 4);
        for (int k = 0; k < 4; k++) {
            char digits[16];
            int n = snprintf(digits, sizeof digits, "%u", (unsigned)place[k]);
            kids[k + 1] = ground_word(&r->g, (const uint8_t *)digits, (size_t)n);
        }
        out->kind = V_ATOM;
        out->id = ground_expression(&r->g, kids, 5);
        return out->id != CETTA_ATOM_ID_NONE;
    }
    case GSLT_PRES_T_EXPR: {
        int32_t n = *(*pc)++;
        size_t base = r->n_tmp;
        for (int32_t k = 0; k < n; k++) {
            Val v;
            if (!t_eval(r, pc, args, nargs, &v)) { r->n_tmp = base; return false; }
            AtomId id = val_atom(r, v);
            if (id == CETTA_ATOM_ID_NONE || !tmp_push(r, id)) { r->n_tmp = base; return false; }
        }
        out->kind = V_ATOM;
        out->id = ground_expression(&r->g, r->tmp + base, (size_t)n);
        r->n_tmp = base;
        return out->id != CETTA_ATOM_ID_NONE;
    }
    case GSLT_PRES_T_CONS: {
        Val x, l;
        uint32_t head, len, cell;
        if (!t_eval(r, pc, args, nargs, &x) || !t_eval(r, pc, args, nargs, &l)) return false;
        AtomId xid = val_atom(r, x);
        if (xid == CETTA_ATOM_ID_NONE || !val_list(r, l, &head, &len)) return false;
        Val xv = {V_ATOM, xid, 0, 0};
        if (!cell_push(r, xv, head, &cell)) return false;
        out->kind = V_LIST;
        out->head = cell;
        out->len = len + 1u;
        return true;
    }
    case GSLT_PRES_T_RUN: {
        Val e;
        if (!t_eval(r, pc, args, nargs, &e)) return false;
        out->kind = V_RUN;
        out->id = val_atom(r, e);
        return out->id != CETTA_ATOM_ID_NONE;
    }
    case GSLT_PRES_T_FIXED: {
        int32_t i = *(*pc)++;
        int32_t k = *(*pc)++;
        if (i < 0 || i >= nargs) return false;
        AtomId got = val_atom(r, args[i]);
        if (got != r->consts[k]) {
            unsigned l, c;
            line_col(r->src, args[i].pos != UINT32_MAX ? args[i].pos : 0u, &l, &c);
            set_error(r->err, r->errsz, "line %u, column %u: only %s has an atom here", l, c, r->tb->tconst[k]);
            return false;
        }
        return t_eval(r, pc, args, nargs, out);
    }
    case GSLT_PRES_T_CHANNEL: {
        int32_t k = *(*pc)++;
        unsigned l, c;
        if (!r->n_scopes || k < 0 || k >= GSLT_PRES_MAX_CHANNELS) return false;
        size_t from = r->scopes[r->n_scopes - 1][k];
        line_col(r->src, r->scope_pos, &l, &c);
        if (r->ch_len[k] <= from) {
            set_error(r->err, r->errsz, "line %u, column %u: the construct names no %s", l, c,
                      r->tb->nonterminal_name[0] ? "channel" : "channel");
            return false;
        }
        AtomId v = r->chs[k][from];
        for (size_t i = from + 1; i < r->ch_len[k]; i++) {
            if (r->chs[k][i] != v) {
                set_error(r->err, r->errsz,
                          "line %u, column %u: every channel of one construct must name the same atom "
                          "(one step reads one store and routes into one destination)", l, c);
                return false;
            }
        }
        out->kind = V_ATOM;
        out->id = v;
        return true;
    }
    default:
        return false;
    }
}

static void expected_terms(const GSLTPresentationTablesV1 *tb, int state, char *out, size_t n) {
    size_t k = 0;
    int shown = 0;
    out[0] = '\0';
    for (int t = 0; t < tb->n_terminals && k + 32 < n; t++) {
        if (!tb->action[(size_t)state * tb->n_terminals + (size_t)t]) continue;
        if (shown == 12) { k += (size_t)snprintf(out + k, n - k, ", ..."); break; }
        bool named = tb->terminal_kind[t] == GSLT_PRES_TERM_TOKEN || tb->terminal_kind[t] == GSLT_PRES_TERM_LAYOUT;
        k += (size_t)snprintf(out + k, n - k, "%s%s%s%s", shown ? ", " : "", named ? "" : "'",
                              tb->terminal_text[t], named ? "" : "'");
        shown++;
    }
}

static int read_ids_internal(const GSLTPresentationTablesV1 *tb, GSLTPresentationGroundingKindV1 grounding,
                             const char *text, size_t len, TermUniverse *universe, AtomId **out_ids,
                             GSLTPresentationCommentV1 **comments, size_t *n_comments, char *err,
                             size_t errsz, LintTree *lint);

/* The text a presentation with the offside rule reads: its line ends, \r\n
   and a lone \r as well as \n, are read as \n (the Python Language
   Reference, "Physical lines").  NULL when TEXT needs no change, or on
   failure with *FAILED set. */
static char *line_ends_read(const GSLTPresentationTablesV1 *tb, const char *text, size_t len, size_t *out_len,
                            bool *failed) {
    *failed = false;
    if (!tb || !tb->offside || !text || !memchr(text, '\r', len)) return NULL;
    char *out = malloc(len + 1u);
    if (!out) { *failed = true; return NULL; }
    size_t k = 0;
    for (size_t i = 0; i < len; i++) {
        if (text[i] == '\r') {
            out[k++] = '\n';
            if (i + 1 < len && text[i + 1] == '\n') i++;
        } else {
            out[k++] = text[i];
        }
    }
    out[k] = '\0';
    *out_len = k;
    return out;
}

int gslt_presentation_v1_read_ids(const GSLTPresentationTablesV1 *tb, GSLTPresentationGroundingKindV1 grounding,
                                  const char *text, size_t len, TermUniverse *universe, AtomId **out_ids,
                                  char *err, size_t errsz) {
    bool failed;
    size_t read_len = len;
    char *read = line_ends_read(tb, text, len, &read_len, &failed);
    if (failed) { set_error(err, errsz, "out of memory reading line ends"); return -1; }
    int n = read_ids_internal(tb, grounding, read ? read : text, read_len, universe, out_ids, NULL, NULL, err,
                              errsz, NULL);
    free(read);
    return n;
}

int gslt_presentation_v1_read_ids_comments(const GSLTPresentationTablesV1 *tb,
                                           GSLTPresentationGroundingKindV1 grounding, const char *text,
                                           size_t len, TermUniverse *universe, AtomId **out_ids,
                                           GSLTPresentationCommentV1 **comments, size_t *n_comments,
                                           char *err, size_t errsz) {
    if (comments) *comments = NULL;
    if (n_comments) *n_comments = 0;
    if (!comments || !n_comments) return -1;
    bool failed;
    size_t read_len = len;
    char *read = line_ends_read(tb, text, len, &read_len, &failed);
    if (failed) { set_error(err, errsz, "out of memory reading line ends"); return -1; }
    int n = read_ids_internal(tb, grounding, read ? read : text, read_len, universe, out_ids, comments, n_comments,
                              err, errsz, NULL);
    free(read);
    return n;
}

/* ------------------------------------------------------------ token dump */

static void json_text(FILE *out, const uint8_t *s, size_t n) {
    fputc('"', out);
    for (size_t i = 0; i < n; i++) {
        uint8_t c = s[i];
        if (c == '"' || c == '\\') { fputc('\\', out); fputc(c, out); }
        else if (c == '\n') fputs("\\n", out);
        else if (c == '\r') fputs("\\r", out);
        else if (c == '\t') fputs("\\t", out);
        else if (c < 0x20 || c == 0x7f) fprintf(out, "\\u%04x", c);
        else fputc(c, out);
    }
    fputc('"', out);
}

/* line (from 1) and column (from 0, in code points) of byte P */
static void dump_place(const uint8_t *s, const size_t *ls, size_t nls, size_t p, unsigned *line, unsigned *col) {
    size_t lo = 0, hi = nls - 1;
    while (lo < hi) {
        size_t mid = (lo + hi + 1) / 2;
        if (ls[mid] <= p) lo = mid; else hi = mid - 1;
    }
    unsigned c = 0;
    for (size_t q = ls[lo]; q < p; q++)
        if ((s[q] & 0xC0) != 0x80) c++;
    *line = (unsigned)lo + 1u;
    *col = c;
}

typedef struct {
    uint32_t start, end;
    int rank;           /* at one place: an inserted token, then trivia, then a token */
    const char *class_; /* or NULL: the class of TERM */
    int term, raw;
    bool virt, line_end;
} DumpItem;

static int dump_item_cmp(const void *a, const void *b) {
    const DumpItem *x = a, *y = b;
    if (x->start != y->start) return x->start < y->start ? -1 : 1;
    return (x->rank > y->rank) - (x->rank < y->rank);
}

int gslt_presentation_v1_print_tokens(const GSLTPresentationTablesV1 *tb, const char *text, size_t len, void *file,
                                      char *err, size_t errsz) {
    FILE *out = file;
    LToks lexed = {0}, resolved = {0};
    CommentCap ccap = {0};
    CettaOffsideTriviasV1 trivia = {0};
    DumpItem *items = NULL;
    size_t *ls = NULL, nls = 0;
    int rc = -1;
    if (err && errsz) err[0] = '\0';
    if (!tb || !text || !out) return -1;
    bool failed;
    size_t read_len = len;
    char *read = line_ends_read(tb, text, len, &read_len, &failed);
    if (failed) { set_error(err, errsz, "out of memory reading line ends"); return -1; }
    if (read) { text = read; len = read_len; }
    const uint8_t *s = (const uint8_t *)text;
    /* a last line without its line end: the end of the input stands on the
       line after it, as if the line ended (CPython's tokenizer does so) */
    bool open_last = len > 0 && s[len - 1] != '\n';
    if (lex_all(tb, s, len, &lexed, err, errsz, &ccap) < 0) goto done;
    const LToks *toks = &lexed;
    if (tb->offside) {
        if (resolve_offside(tb, s, len, &lexed, &resolved, &trivia, err, errsz) < 0) goto done;
        toks = &resolved;
    } else if (tb->has_layout) {
        if (resolve_layout(tb, &lexed, &resolved, err, errsz) < 0) goto done;
        toks = &resolved;
        for (size_t k = 0; k < ccap.n; k++)
            if (!cetta_offside_layout_v1_trivia(&trivia, CETTA_OFFSIDE_COMMENT, ccap.start[k], ccap.end[k])) goto done;
    } else {
        for (size_t k = 0; k < ccap.n; k++)
            if (!cetta_offside_layout_v1_trivia(&trivia, CETTA_OFFSIDE_COMMENT, ccap.start[k], ccap.end[k])) goto done;
    }
    size_t n_items = toks->n + trivia.n;
    items = calloc(n_items ? n_items : 1u, sizeof *items);
    ls = malloc((len + 2u) * sizeof *ls);
    if (!items || !ls) { set_error(err, errsz, "out of memory dumping tokens"); goto done; }
    ls[nls++] = 0;
    for (size_t p = 0; p < len;) {
        size_t e = cetta_offside_layout_v1_eol(s, len, p);
        if (e) { p += e; ls[nls++] = p; } else p++;
    }
    size_t k = 0;
    for (size_t i = 0; i < toks->n; i++) {
        const LTok *t = &toks->v[i];
        DumpItem *d = &items[k++];
        d->start = t->start;
        d->end = t->end;
        if (tb->interp && t->term == tb->interp_text) {
            /* a text ending with a doubled field bracket: CPython's tokenize
               reports it without the second bracket (only doubling ends a
               text with two brackets: one alone opens a field or is refused,
               and a named escape ends with one) */
            const char *pair[2] = {tb->terminal_text[tb->interp_field_open], tb->terminal_text[tb->interp_field_close]};
            for (int b = 0; b < 2; b++) {
                size_t w = strlen(pair[b]);
                if (w && t->end - t->start >= 2 * w && memcmp(s + t->end - w, pair[b], w) == 0 &&
                    memcmp(s + t->end - 2 * w, pair[b], w) == 0) {
                    d->end -= (uint32_t)w;
                    break;
                }
            }
        }
        d->term = t->term;
        d->raw = t->extra;
        d->virt = t->virt;
        d->rank = t->virt && t->start == t->end ? 0 : 2;
        d->line_end = tb->offside && t->term == tb->offside_newline;
    }
    for (size_t i = 0; i < trivia.n; i++) {
        DumpItem *d = &items[k++];
        d->start = trivia.v[i].start;
        d->end = trivia.v[i].end;
        d->rank = 1;
        d->term = -1;
        d->raw = -1;
        d->class_ = trivia.v[i].kind == CETTA_OFFSIDE_COMMENT ? "comment" : "nl";
        d->line_end = trivia.v[i].kind == CETTA_OFFSIDE_NL;
    }
    qsort(items, n_items, sizeof *items, dump_item_cmp);
    for (size_t i = 0; i < n_items; i++) {
        const DumpItem *d = &items[i];
        const char *cls = d->class_;
        if (!cls) {
            uint8_t kind = tb->terminal_kind[d->term];
            if (kind == GSLT_PRES_TERM_SYMBOL) cls = "symbol";
            else if (kind == GSLT_PRES_TERM_KEYWORD && d->raw >= 0) cls = tb->terminal_text[d->raw];
            else cls = tb->terminal_text[d->term];
        }
        size_t a = d->start, b = d->end;
        if (d->line_end && d->virt) b = a + cetta_offside_layout_v1_eol(s, len, a); /* the line end it stands for */
        unsigned l0, c0, l1, c1;
        dump_place(s, ls, nls, a, &l0, &c0);
        if (d->line_end) { l1 = l0; c1 = c0 + 1u; }
        else dump_place(s, ls, nls, b, &l1, &c1);
        if (open_last && a == len && !d->line_end) { l0 = l1 = (unsigned)nls + 1u; c0 = c1 = 0; }
        fputc('[', out);
        json_text(out, (const uint8_t *)cls, strlen(cls));
        fputc(',', out);
        json_text(out, s + a, b - a);
        fprintf(out, ",%u,%u,%u,%u]\n", l0, c0, l1, c1);
    }
    {
        unsigned l0, c0;
        dump_place(s, ls, nls, len, &l0, &c0);
        if (open_last) { l0 = (unsigned)nls + 1u; c0 = 0; }
        fprintf(out, "[\"end\",\"\",%u,%u,%u,%u]\n", l0, c0, l0, c0);
    }
    rc = 0;
done:
    free(read);
    free(lexed.v);
    free(resolved.v);
    free(ccap.start);
    free(ccap.end);
    free(trivia.v);
    free(items);
    free(ls);
    return rc;
}

void gslt_presentation_v1_comments_free(GSLTPresentationCommentV1 *comments, size_t n) {
    for (size_t i = 0; comments && i < n; i++) free(comments[i].text);
    free(comments);
}

static int read_ids_internal(const GSLTPresentationTablesV1 *tb, GSLTPresentationGroundingKindV1 grounding,
                             const char *text, size_t len, TermUniverse *universe, AtomId **out_ids,
                             GSLTPresentationCommentV1 **comments, size_t *n_comments, char *err,
                             size_t errsz, LintTree *lint) {
    Rd r;
    int result = -1;
    int *states = NULL;
    Val *vals = NULL;
    size_t sp = 0, cap = 0;
    AtomId *out = NULL;
    size_t n_out = 0, cap_out = 0;
    LToks resolved = {0};
    CommentCap ccap = {0};
    uint32_t *stmt_pos = NULL;
    size_t n_stmt = 0, cap_stmt = 0;
    if (err && errsz) err[0] = '\0';
    if (out_ids) *out_ids = NULL;
    if (!tb || !text || !universe || !out_ids) return -1;
    memset(&r, 0, sizeof r);
    r.tb = tb;
    r.u = universe;
    r.src = (const uint8_t *)text;
    r.src_len = len;
    r.err = err;
    r.errsz = errsz;
    if (!ground_open(&r.g, grounding, universe) || !ground_begin(&r.g)) {
        set_error(err, errsz, "cannot open the reader's grounding");
        ground_close(&r.g);
        return -1;
    }
    r.consts = calloc(tb->n_tconst ? tb->n_tconst : 1u, sizeof *r.consts);
    if (!r.consts) goto done;
    for (uint16_t k = 0; k < tb->n_tconst; k++) {
        const char *c = tb->tconst[k];
        size_t n = tb->tconst_len[k] & 0x7fffffffu;
        r.consts[k] = (tb->tconst_len[k] & 0x80000000u) ? ground_string(&r.g, (const uint8_t *)c, n)
                                                        : ground_word(&r.g, (const uint8_t *)c, n);
    }
    AtomId bang = ground_word(&r.g, (const uint8_t *)"!", 1u);
    if (!ground_begin(&r.g)) goto done;

    TokSrc ts = {tb, r.src, len, 0, NULL, 0, comments ? &ccap : NULL};
    if (tb->has_layout || tb->offside || tb->interp || tb->has_soft) {
        LToks lexed = {0};
        int lr = lex_all(tb, r.src, len, &lexed, err, errsz, comments ? &ccap : NULL);
        if (lr == 0) {
            if (tb->offside) lr = resolve_offside(tb, r.src, len, &lexed, &resolved, NULL, err, errsz);
            else if (tb->has_layout) lr = resolve_layout(tb, &lexed, &resolved, err, errsz);
            else { resolved = lexed; memset(&lexed, 0, sizeof lexed); }
        }
        free(lexed.v);
        if (lr < 0) goto done;
        if (tb->has_soft) resolve_soft(tb, &resolved);
        ts.arr = &resolved;
    }
    Tok tok;
    tok.raw_term = -1;
    int have = src_next(&ts, &tok, err, errsz);
    if (have < 0) goto done;
    if (have == 0) { tok.term = tb->eof_terminal; tok.start = tok.end = (uint32_t)len; tok.raw_term = -1; }
    cap = 256;
    states = malloc(cap * sizeof *states);
    vals = malloc(cap * sizeof *vals);
    if (!states || !vals) goto done;
    states[0] = 0;
    sp = 1;
    uint32_t last_end = 0; /* where the last real token shifted ends */
    for (;;) {
        int st = states[sp - 1];
        if (tok.raw_term >= 0) {
            /* A keyword is a name wherever the grammar cannot take the
               keyword but can take the name.  Where it can take both, the
               keyword is read unless the token after it can follow only the
               name (lazy = 1 assigns; lazy import x imports). */
            bool as_keyword = lr_viable(tb, states, sp, tok.term);
            bool as_name = lr_viable(tb, states, sp, tok.raw_term);
            if (!as_keyword && as_name) {
                tok.term = tok.raw_term;
            } else if (as_keyword && as_name && ts.arr && ts.idx < ts.arr->n) {
                const LTok *next = &ts.arr->v[ts.idx];
                if (!lr_viable_then(tb, states, sp, tok.term, next->term, next->extra) &&
                    lr_viable_then(tb, states, sp, tok.raw_term, next->term, next->extra))
                    tok.term = tok.raw_term;
            }
            tok.raw_term = -1;
        }
        int16_t act = tb->action[(size_t)st * tb->n_terminals + (size_t)tok.term];
        if (act == 0) {
            unsigned l, c;
            char exp[512];
            line_col(r.src, tok.start, &l, &c);
            expected_terms(tb, st, exp, sizeof exp);
            if (tok.term == tb->eof_terminal)
                set_error(err, errsz, "line %u, column %u: unexpected end of input; expected %s", l, c, exp);
            else
                set_error(err, errsz, "line %u, column %u: unexpected '%.*s'; expected %s", l, c,
                          (int)(tok.end - tok.start > 40 ? 40 : tok.end - tok.start), r.src + tok.start, exp);
            goto done;
        }
        if (act == GSLT_PRES_ACCEPT) break;
        if (sp + 1 >= cap) {
            cap *= 2;
            int *ns = realloc(states, cap * sizeof *states);
            if (!ns) goto done;
            states = ns;
            Val *nv = realloc(vals, cap * sizeof *vals);
            if (!nv) goto done;
            vals = nv;
        }
        if (act > 0) {
            if (tb->terminal_scope[tok.term]) {
                if (!scope_open(&r)) goto done;
                r.scope_pos = tok.start;
            }
            states[sp] = act - 1;
            vals[sp].kind = V_TOKEN;
            vals[sp].head = tok.start;
            vals[sp].len = tok.end;
            vals[sp].id = CETTA_ATOM_ID_NONE;
            vals[sp].pos = tok.virt ? UINT32_MAX : tok.start;
            vals[sp].end = tok.virt ? 0 : tok.end;
            vals[sp].prev_end = last_end;
            if (!tok.virt) last_end = tok.end;
            vals[sp].node = 0;
            if (lint && !lint_node(lint, -1, NULL, 0, CETTA_ATOM_ID_NONE, vals[sp].pos, &vals[sp].node))
                goto done;
            sp++;
            if (tok.term == tb->eof_terminal) {
                set_error(err, errsz, "the parse table shifts past the end of input");
                goto done;
            }
            have = src_next(&ts, &tok, err, errsz);
            if (have < 0) goto done;
            if (have == 0) { tok.term = tb->eof_terminal; tok.start = tok.end = (uint32_t)len; tok.raw_term = -1; }
            continue;
        }
        int p = -act - 1;
        int plen = tb->prod_len[p];
        const int16_t *rhs = tb->prod_rhs + tb->prod_rhs_off[p];
        Val *kids = vals + (sp - (size_t)plen);
        Val args[32];
        int nargs = 0;
        for (int k = 0; k < plen; k++) {
            if (rhs[k] < 0 || tb->terminal_kind[rhs[k]] == GSLT_PRES_TERM_TOKEN) {
                if (nargs == 32) goto done;
                args[nargs++] = kids[k];
            }
        }
        /* the production's span: its first real token to its last; an empty
           one stands, with no width, at the next token */
        r.span_pos = UINT32_MAX;
        r.span_end = 0;
        for (int k = 0; k < plen; k++) {
            if (kids[k].pos < r.span_pos) r.span_pos = kids[k].pos;
            if (kids[k].end > r.span_end) r.span_end = kids[k].end;
        }
        if (r.span_pos == UINT32_MAX) r.span_pos = r.span_end = tok.start;
        /* the production's text with the trivia around it: from the end of
           the token before its first real token to the start of the next */
        r.full_pos = last_end;
        for (int k = 0; k < plen; k++)
            if (kids[k].pos != UINT32_MAX) { r.full_pos = kids[k].prev_end; break; }
        r.full_end = tok.start;
        Val res;
        memset(&res, 0, sizeof res);
        switch (tb->prod_kind[p]) {
        case GSLT_PRES_PROD_COERCION:
            for (int k = 0; k < plen; k++) if (rhs[k] < 0) res = kids[k];
            break;
        case GSLT_PRES_PROD_LIST_EMPTY:
            res.kind = V_LIST; res.head = NIL; res.len = 0;
            break;
        case GSLT_PRES_PROD_LIST_ONE: {
            uint32_t cell;
            if (nargs != 1) goto done;
            Val x = args[0];
            if (x.kind == V_TOKEN) { x.id = val_atom(&r, x); x.kind = V_ATOM; }
            if (!cell_push(&r, x, NIL, &cell)) goto done;
            res.kind = V_LIST; res.head = cell; res.len = 1;
            break;
        }
        case GSLT_PRES_PROD_LIST_CONS: {
            uint32_t cell;
            if (nargs != 2 || args[1].kind != V_LIST) goto done;
            Val x = args[0];
            if (x.kind == V_TOKEN) { x.id = val_atom(&r, x); x.kind = V_ATOM; }
            if (!cell_push(&r, x, args[1].head, &cell)) goto done;
            res.kind = V_LIST; res.head = cell; res.len = args[1].len + 1u;
            break;
        }
        case GSLT_PRES_PROD_TOKEN:
            if (nargs != 1 || args[0].kind != V_TOKEN) goto done;
            res.kind = V_ATOM;
            res.id = leaf_of(&r, tb->prod_leaf[p], args[0].head, args[0].len);
            if (res.id == CETTA_ATOM_ID_NONE) {
                unsigned l, c;
                line_col(r.src, args[0].head, &l, &c);
                set_error(err, errsz, "line %u, column %u: cannot read the token '%.*s'", l, c,
                          (int)(args[0].len - args[0].head), r.src + args[0].head);
                goto done;
            }
            break;
        case GSLT_PRES_PROD_PLAIN: {
            const int32_t *pc = tb->tcode + tb->prod_template[p];
            if (!t_eval(&r, &pc, args, nargs, &res)) {
                unsigned l, c;
                line_col(r.src, kids[0].kind == V_TOKEN ? kids[0].head : tok.start, &l, &c);
                set_error(err, errsz, "line %u: the form %s does not build an atom", l, tb->prod_label[p]);
                goto done;
            }
            break;
        }
        default:
            goto done;
        }
        res.pos = UINT32_MAX;
        res.end = 0;
        for (int k = 0; k < plen; k++) {
            if (kids[k].pos < res.pos) res.pos = kids[k].pos;
            if (kids[k].end > res.end) res.end = kids[k].end;
        }
        res.prev_end = r.full_pos;
        if (lint) {
            /* the program and a list of statements have no atom of their own */
            bool statements = tb->prod_lhs[p] == tb->entry_nt ||
                              (res.kind == V_LIST && plen > 0 && rhs[0] < 0 && -rhs[0] - 1 == tb->statement_nt);
            AtomId atom = res.kind == V_RUN ? res.id
                        : statements ? CETTA_ATOM_ID_NONE
                        : res.kind == V_ATOM || res.kind == V_LIST ? val_atom(&r, res) : CETTA_ATOM_ID_NONE;
            if (!lint_node(lint, (int16_t)p, kids, plen, atom, res.pos, &res.node)) goto done;
            lint->root = res.node;
        }
        sp -= (size_t)plen;
        int lhs = tb->prod_lhs[p];
        if (tb->prod_scope[p]) scope_close(&r);
        if (lhs == tb->statement_nt && comments) {
            if (n_stmt == cap_stmt) {
                cap_stmt = cap_stmt ? cap_stmt * 2 : 256;
                uint32_t *np = realloc(stmt_pos, cap_stmt * sizeof *np);
                if (!np) goto done;
                stmt_pos = np;
            }
            stmt_pos[n_stmt++] = res.pos;
        }
        if (tb->nt_channel[lhs] >= 0) {
            AtomId cid = val_atom(&r, res);
            if (cid == CETTA_ATOM_ID_NONE || !channel_push(&r, tb->nt_channel[lhs], cid)) goto done;
        }
        int to = tb->goto_[(size_t)states[sp - 1] * tb->n_nonterminals + (size_t)lhs];
        if (to < 0) { set_error(err, errsz, "the parse table has no goto"); goto done; }
        states[sp] = to;
        vals[sp] = res;
        sp++;
        if (lhs == tb->statement_nt && !ground_begin(&r.g)) goto done;
    }
    /* the entry's value: the statements */
    size_t *first_atom = NULL;
    {
        Val prog = vals[sp - 1];
        uint32_t head, n;
        if (prog.kind != V_LIST) {
            if (!val_list(&r, prog, &head, &n)) goto done;
        } else {
            head = prog.head;
            n = prog.len;
        }
        if (comments && !(first_atom = calloc((size_t)n + 1u, sizeof *first_atom))) goto done;
        for (uint32_t c = head, k = 0; c != NIL && k < n; c = r.cells[c].next, k++) {
            Val v = r.cells[c].v;
            if (first_atom) first_atom[k] = n_out;
            if (n_out + 2 > cap_out) {
                cap_out = cap_out ? cap_out * 2 : 256;
                AtomId *no = realloc(out, cap_out * sizeof *no);
                if (!no) { free(first_atom); goto done; }
                out = no;
            }
            if (v.kind == V_RUN) {
                out[n_out++] = bang;
                out[n_out++] = v.id;
            } else {
                AtomId id = val_atom(&r, v);
                if (id == CETTA_ATOM_ID_NONE) { free(first_atom); goto done; }
                out[n_out++] = id;
            }
        }
        if (comments) {
            /* each comment before the first statement that begins after it */
            GSLTPresentationCommentV1 *cs = calloc(ccap.n ? ccap.n : 1u, sizeof *cs);
            if (!cs) { free(first_atom); goto done; }
            size_t s = 0;
            for (size_t i = 0; i < ccap.n; i++) {
                while (s < n_stmt && s < n && stmt_pos[s] <= ccap.start[i]) s++;
                cs[i].before = s < n_stmt && s < n ? first_atom[s] : n_out;
                size_t tl = ccap.end[i] - ccap.start[i];
                cs[i].text = malloc(tl + 1u);
                if (!cs[i].text) { gslt_presentation_v1_comments_free(cs, i); free(first_atom); goto done; }
                memcpy(cs[i].text, r.src + ccap.start[i], tl);
                cs[i].text[tl] = '\0';
            }
            *comments = cs;
            *n_comments = ccap.n;
        }
        free(first_atom);
    }
    *out_ids = out;
    out = NULL;
    result = (int)n_out;
done:
    if (result < 0) set_error(err, errsz, "the %s presentation could not read the text", tb->name);
    free(ccap.start);
    free(ccap.end);
    free(stmt_pos);
    free(out);
    free(states);
    free(vals);
    free(r.cells);
    free(r.tmp);
    free(r.consts);
    free(r.line_starts);
    free(r.buf);
    for (int k = 0; k < GSLT_PRES_MAX_CHANNELS; k++) free(r.chs[k]);
    free(r.scopes);
    free(resolved.v);
    ground_close(&r.g);
    return result;
}

/* ------------------------------------------------------------ printing */

enum { P_ATOM = 0, P_RUN, P_SLICE, P_NONE };

typedef struct {
    uint8_t kind;
    AtomId id;
    uint32_t off; /* P_SLICE: the items of id from off */
} PT;

typedef struct {
    uint32_t off, len; /* into text */
    bool gl, gr, glue;
    int16_t term;      /* the terminal, or -1 for a leaf or glue */
} PTok;

/* The role a position gives the atom printed there; for a list, the role of
   each item (a call's arguments, by its head's declared positions). */
typedef struct {
    uint8_t role;
    const uint8_t *items; /* the roles of the first n_items items, or NULL */
    uint8_t n_items;
    uint8_t rest;         /* the role of the items after them */
} Role;

/* a document's own declaration (: f (-> A1 .. An R)): Ai = Atom holds */
typedef struct {
    AtomId head;
    uint8_t n;
    uint8_t roles[32];
} DocSig;

typedef struct {
    const GSLTPresentationTablesV1 *tb;
    TermUniverse *u;
    Ground g;
    AtomId *consts;
    DocSig *sigs;
    size_t n_sigs;
    PTok *toks;
    size_t n_toks, cap_toks;
    char *text;
    size_t n_text, cap_text;
    Arena arena;
    char *err;
    size_t errsz;
    bool has_run;
    /* channels the template of the form being matched names, and the
       channels of the scopes being printed */
    AtomId mbind[GSLT_PRES_MAX_CHANNELS];
    bool mbind_set[GSLT_PRES_MAX_CHANNELS];
    AtomId ctx[GSLT_PRES_MAX_CHANNELS];
    bool ctx_set[GSLT_PRES_MAX_CHANNELS];
    uint32_t ctx_used[GSLT_PRES_MAX_CHANNELS];
    /* soft: a symbol spelled like a keyword may be written bare, to be
       kept only if the statement reads back as the same atoms */
    bool soft, used_soft;
    GSLTPresentationGroundingKindV1 grounding;
} Pr;

static bool pt_is_expr(const Pr *p, PT t) {
    return t.kind == P_SLICE || (t.kind == P_ATOM && tu_kind(p->u, t.id) == ATOM_EXPR);
}
static uint32_t pt_len(const Pr *p, PT t) {
    if (t.kind == P_SLICE) return (uint32_t)tu_arity(p->u, t.id) - t.off;
    return (uint32_t)tu_arity(p->u, t.id);
}
static PT pt_item(const Pr *p, PT t, uint32_t k) {
    PT out = {P_ATOM, child_of(p->u, t.id, (CettaExprIndex)((t.kind == P_SLICE ? t.off : 0u) + k)), 0};
    return out;
}

static bool tok_push(Pr *p, const char *s, size_t n, bool gl, bool gr, bool glue) {
    if (p->n_toks == p->cap_toks) {
        size_t nc = p->cap_toks ? p->cap_toks * 2 : 256;
        PTok *t = realloc(p->toks, nc * sizeof *t);
        if (!t) return false;
        p->toks = t;
        p->cap_toks = nc;
    }
    if (p->n_text + n + 1 > p->cap_text) {
        size_t nc = (p->n_text + n + 1) * 2;
        char *t = realloc(p->text, nc);
        if (!t) return false;
        p->text = t;
        p->cap_text = nc;
    }
    memcpy(p->text + p->n_text, s, n);
    p->toks[p->n_toks].off = (uint32_t)p->n_text;
    p->toks[p->n_toks].len = (uint32_t)n;
    p->toks[p->n_toks].gl = gl;
    p->toks[p->n_toks].gr = gr;
    p->toks[p->n_toks].glue = glue;
    p->toks[p->n_toks].term = -1;
    p->n_text += n;
    p->n_toks++;
    return true;
}

/* a terminal token, remembering which terminal it is */
static bool term_push(Pr *p, int term, const char *s, bool gl, bool gr) {
    if (!tok_push(p, s, strlen(s), gl, gr, false)) return false;
    p->toks[p->n_toks - 1].term = (int16_t)term;
    return true;
}

static bool word_like(const char *s) { return (*s >= 'a' && *s <= 'z') || (*s >= 'A' && *s <= 'Z'); }

static bool tmatch(Pr *p, const int32_t **pc, PT t, PT *env) {
    int32_t op = *(*pc)++;
    switch (op) {
    case GSLT_PRES_T_WORD:
    case GSLT_PRES_T_STRING: {
        int32_t k = *(*pc)++;
        return t.kind == P_ATOM && t.id == p->consts[k];
    }
    case GSLT_PRES_T_ARG: {
        int32_t i = *(*pc)++;
        env[i] = t;
        return true;
    }
    case GSLT_PRES_T_RUN:
        if (t.kind != P_RUN) return false;
        t.kind = P_ATOM;
        return tmatch(p, pc, t, env);
    case GSLT_PRES_T_FIXED: {
        /* the fixed child is written as its constant */
        int32_t i = *(*pc)++;
        int32_t k = *(*pc)++;
        env[i].kind = P_ATOM;
        env[i].id = p->consts[k];
        env[i].off = 0;
        return tmatch(p, pc, t, env);
    }
    case GSLT_PRES_T_EXPR: {
        /* a failed match abandons the template, so the code position after
           a failure is never read */
        int32_t n = *(*pc)++;
        if (!pt_is_expr(p, t) || pt_len(p, t) != (uint32_t)n) return false;
        for (int32_t k = 0; k < n; k++)
            if (!tmatch(p, pc, pt_item(p, t, (uint32_t)k), env)) return false;
        return true;
    }
    case GSLT_PRES_T_CONS: {
        if (!pt_is_expr(p, t) || pt_len(p, t) < 1) return false;
        if (!tmatch(p, pc, pt_item(p, t, 0), env)) return false;
        PT rest = {P_SLICE, t.id, (t.kind == P_SLICE ? t.off : 0u) + 1u};
        return tmatch(p, pc, rest, env);
    }
    case GSLT_PRES_T_CHANNEL: {
        int32_t k = *(*pc)++;
        if (t.kind != P_ATOM || k < 0 || k >= GSLT_PRES_MAX_CHANNELS) return false;
        if (p->mbind_set[k]) return p->mbind[k] == t.id;
        p->mbind[k] = t.id;
        p->mbind_set[k] = true;
        return true;
    }
    default:
        return false;
    }
}

/* whether the template at *pc builds a !-statement; advances past it */
static bool t_has_run(const int32_t **pc) {
    int32_t op = *(*pc)++;
    bool run = false;
    switch (op) {
    case GSLT_PRES_T_WORD:
    case GSLT_PRES_T_STRING:
    case GSLT_PRES_T_ARG:
        (*pc)++;
        break;
    case GSLT_PRES_T_RUN:
        (void)t_has_run(pc);
        run = true;
        break;
    case GSLT_PRES_T_FIXED:
        (*pc) += 2;
        run = t_has_run(pc);
        break;
    case GSLT_PRES_T_EXPR: {
        int32_t n = *(*pc)++;
        for (int32_t k = 0; k < n; k++) run = t_has_run(pc) || run;
        break;
    }
    case GSLT_PRES_T_CONS:
        run = t_has_run(pc);
        run = t_has_run(pc) || run;
        break;
    case GSLT_PRES_T_CHANNEL:
        (*pc)++;
        break;
    default:
        break;
    }
    return run;
}

static bool render(Pr *p, PT t, int nt, Role r);

static Role role_plain(uint8_t role) {
    Role r = {role, NULL, 0, role};
    return r;
}

/* the role of item I of a list in role R */
static Role item_role(Role r, uint32_t i) {
    if (r.role == GSLT_PRES_ROLE_DATA) return role_plain(GSLT_PRES_ROLE_DATA);
    if (r.items) return role_plain(i < r.n_items ? r.items[i] : r.rest);
    if (r.role == GSLT_PRES_ROLE_LIST) return role_plain(GSLT_PRES_ROLE_RUN);
    return role_plain(r.role);
}

/* the rest of a list after its first item */
static Role role_shift(Role r) {
    if (r.items) {
        if (r.n_items > 1) { r.items++; r.n_items--; }
        else { r.items = NULL; r.n_items = 0; r.role = r.rest; }
    }
    return r;
}

/* the text of a leaf as the standard printer writes it */
static const char *leaf_text(Pr *p, AtomId id) {
    return term_universe_atom_to_parseable_string(&p->arena, p->u, id);
}

static bool reads_back(Pr *p, const char *word, size_t n, AtomId id) {
    AtomId back = ground_word(&p->g, (const uint8_t *)word, n);
    return back == id || (back != CETTA_ATOM_ID_NONE &&
        tu_kind(p->u, back) == tu_kind(p->u, id) &&
        term_universe_atom_id_eq(p->u, back, term_universe_get_atom(p->u, id)));
}

/* the shortest digits that read back to the same double, written with a
   point and an exponent without '+': 2.0, 1.9999999999999998, 1.0e17 */
static bool float_spelling(double v, char *out, size_t cap) {
    char tmp[64];
    if (v != v || v - v != 0.0) return false;
    for (int prec = 1; prec <= 17; prec++) {
        snprintf(tmp, sizeof tmp, "%.*g", prec, v);
        double back = strtod(tmp, NULL);
        if (memcmp(&back, &v, sizeof v) == 0) break;
    }
    char *e = strchr(tmp, 'e');
    size_t mant = e ? (size_t)(e - tmp) : strlen(tmp);
    size_t k = 0;
    if (mant + 24 > cap) return false;
    memcpy(out, tmp, mant);
    k = mant;
    if (!memchr(tmp, '.', mant)) { out[k++] = '.'; out[k++] = '0'; }
    if (e) {
        const char *q = e + 1;
        out[k++] = 'e';
        if (*q == '+') q++;
        while (*q && k + 1 < cap) out[k++] = *q++;
    }
    out[k] = '\0';
    return true;
}

/* the first token production of leaf kind KIND in family FAM, or -1 */
static int leaf_prod_in(const GSLTPresentationTablesV1 *tb, int kind, int fam) {
    for (int q = 0; q < tb->n_productions; q++)
        if (tb->prod_kind[q] == GSLT_PRES_PROD_TOKEN && tb->prod_leaf[q] == kind &&
            tb->nt_family[tb->prod_lhs[q]] == fam)
            return q;
    return -1;
}

static int token_term_of(const GSLTPresentationTablesV1 *tb, int prod) {
    const int16_t *rhs = tb->prod_rhs + tb->prod_rhs_off[prod];
    for (int k = 0; k < tb->prod_len[prod]; k++)
        if (rhs[k] >= 0 && tb->terminal_kind[rhs[k]] == GSLT_PRES_TERM_TOKEN) return rhs[k];
    return -1;
}

/* Iterative presentation renderer: no C recursion on term or list depth. */
static bool render(Pr *p, PT t, int nt, Role r);

static bool quoted_token(Pr *p, int prod, const char *text, size_t n, bool variable) {
    if (prod < 0 || !n || n > (SIZE_MAX - 4) / 2) return false;
    char *s = arena_alloc(&p->arena, 2 * n + 4);
    if (!s) return false;
    size_t k = 0;
    if (variable) s[k++] = '$';
    s[k++] = '`';
    for (size_t i = 0; i < n; i++) {
        if (text[i] == '`' || text[i] == '\\') s[k++] = '\\';
        s[k++] = text[i];
    }
    s[k++] = '`';
    s[k] = '\0';
    return lex_single(p->tb, s, k) == token_term_of(p->tb, prod) &&
           tok_push(p, s, k, false, false, false);
}

/* the spelling of a leaf in family FAM: the first of its token forms whose
   token reads it back */
static bool render_leaf(Pr *p, PT t, int fam) {
    const GSLTPresentationTablesV1 *tb = p->tb;
    if (t.kind != P_ATOM) return false;
    AtomKind kind = tu_kind(p->u, t.id);
    if (kind == ATOM_VAR) {
        size_t n;
        const char *name = name_text(p->u, t.id, &n);
        char *s = arena_alloc(&p->arena, n + 2);
        s[0] = '$';
        memcpy(s + 1, name, n);
        s[n + 1] = '\0';
        int bare = leaf_prod_in(tb, GSLT_PRES_LEAF_VARIABLE_NAME, fam);
        if (bare >= 0 && n && name[0] != '$' &&
            lex_single(tb, s + 1, n) == token_term_of(tb, bare)) {
            const int16_t *rhs = tb->prod_rhs + tb->prod_rhs_off[bare];
            for (int k = 0; k < tb->prod_len[bare]; ++k) {
                int term = rhs[k];
                if (term < 0) return false;
                if (tb->terminal_kind[term] == GSLT_PRES_TERM_TOKEN) {
                    if (!tok_push(p, s + 1, n, false, false, false)) return false;
                } else if (!term_push(p, term, tb->terminal_text[term], false, false)) return false;
            }
            return true;
        }
        for (int k = 0; k < 9; k++) {
            if (k != GSLT_PRES_LEAF_VAR && k != GSLT_PRES_LEAF_WORD) continue;
            int prod = leaf_prod_in(tb, k, fam);
            if (prod < 0) continue;
            int term = token_term_of(tb, prod);
            if (lex_single(tb, s, n + 1) == term) return tok_push(p, s, n + 1, false, false, false);
        }
        int quoted = leaf_prod_in(tb, GSLT_PRES_LEAF_QUOTED_VAR, fam);
        if (quoted_token(p, quoted, name, n, true)) return true;
        set_error(p->err, p->errsz, "no spelling for the variable $%.*s", (int)n, name);
        return false;
    }
    if (kind == ATOM_GROUNDED && tu_ground_kind(p->u, t.id) == GV_STRING) {
        Atom *a = term_universe_get_atom(p->u, t.id);
        const char *sv = a->ground.sval;
        size_t n = a->ground.slen;
        /* What is printed is a C string, which would end there. */
        if (memchr(sv, '\0', n)) {
            set_error(p->err, p->errsz, "no spelling for a string that holds a zero character");
            return false;
        }
        bool newline = memchr(sv, '\n', n) != NULL;
        bool fence = false;
        for (size_t i = 0; i + 1 < n; i++) if (sv[i] == '"' && sv[i + 1] == '#') fence = true;
        int raw = leaf_prod_in(tb, GSLT_PRES_LEAF_RAW, fam), str = leaf_prod_in(tb, GSLT_PRES_LEAF_STRING, fam);
        if (raw >= 0 && newline && !fence) {
            char *s = arena_alloc(&p->arena, n + 6);
            memcpy(s, "r#\"", 3);
            memcpy(s + 3, sv, n);
            memcpy(s + 3 + n, "\"#", 3);
            if (lex_single(tb, s, n + 5) == token_term_of(tb, raw))
                return tok_push(p, s, n + 5, false, false, false);
        }
        if (str >= 0) {
            char *s = arena_alloc(&p->arena, 2 * n + 3);
            size_t k = 0;
            s[k++] = '"';
            for (size_t i = 0; i < n; i++) {
                char c = sv[i];
                if (c == '"' || c == '\\') { s[k++] = '\\'; s[k++] = c; }
                else if (c == '\n') { s[k++] = '\\'; s[k++] = 'n'; }
                else if (c == '\t') { s[k++] = '\\'; s[k++] = 't'; }
                else if (c == '\r') { s[k++] = '\\'; s[k++] = 'r'; }
                else if (c == '\f') { s[k++] = '\\'; s[k++] = 'f'; }
                else s[k++] = c;
            }
            s[k++] = '"';
            s[k] = '\0';
            if (lex_single(tb, s, k) == token_term_of(tb, str))
                return tok_push(p, s, k, false, false, false);
        }
        set_error(p->err, p->errsz, "no spelling for a string");
        return false;
    }
    if (kind == ATOM_EXPR) return false;
    const char *text = NULL;
    if (kind == ATOM_GROUNDED && tu_ground_kind(p->u, t.id) == GV_FLOAT) {
        /* The standard printer's float text may not read back (it writes
           1.9999999999999998 as 2); a float is spelled by its shortest
           digits that read back to the same bits, as d.d[e[-]d]. */
        char *s = arena_alloc(&p->arena, 64);
        if (!float_spelling(tu_float(p->u, t.id), s, 64)) {
            set_error(p->err, p->errsz, "no spelling for a float that is not finite");
            return false;
        }
        text = s;
    } else {
        text = leaf_text(p, t.id);
    }
    if (!text) return false;
    size_t n = strlen(text);
    const char *num = NULL;
    size_t num_n = 0;
    for (int p_i = 0; p_i < tb->n_productions; p_i++) {
        if (tb->prod_kind[p_i] != GSLT_PRES_PROD_TOKEN || tb->nt_family[tb->prod_lhs[p_i]] != fam) continue;
        int lk = tb->prod_leaf[p_i];
        const int16_t *rhs = tb->prod_rhs + tb->prod_rhs_off[p_i];
        int term = -1;
        for (int k = 0; k < tb->prod_len[p_i]; k++)
            if (rhs[k] >= 0 && tb->terminal_kind[rhs[k]] == GSLT_PRES_TERM_TOKEN) term = rhs[k];
        if (term < 0) continue;
        if (lk == GSLT_PRES_LEAF_NAME || lk == GSLT_PRES_LEAF_NUMBER || lk == GSLT_PRES_LEAF_WORD) {
            if (lex_single(tb, text, n) == term && reads_back(p, text, n, t.id))
                return tok_push(p, text, n, false, false, false);
            if (p->soft && lk == GSLT_PRES_LEAF_NAME && lex_single_as(tb, text, n, true) == term &&
                reads_back(p, text, n, t.id)) {
                p->used_soft = true;
                return tok_push(p, text, n, false, false, false);
            }
            if (num && lex_single(tb, num, num_n) == term && reads_back(p, num, num_n, t.id))
                return tok_push(p, num, num_n, false, false, false);
        } else if (lk == GSLT_PRES_LEAF_NEGATIVE) {
            const char *body = num ? num : text;
            size_t bn = num ? num_n : n;
            if (bn > 1 && body[0] == '-' && lex_single(tb, body + 1, bn - 1) == term &&
                reads_back(p, body, bn, t.id))
                return tok_push(p, body, bn, false, false, false);
        }
    }
    int q = leaf_prod_in(tb, GSLT_PRES_LEAF_QUOTED, fam);
    if (q >= 0 && reads_back(p, text, n, t.id) && quoted_token(p, q, text, n, false)) return true;
    set_error(p->err, p->errsz, "no spelling for the atom %s", text);
    return false;
}

static bool guard_ok(Pr *p, int guard, PT t) {
    if (guard == GSLT_PRES_GUARD_SYMBOL_HEAD) {
        if (!pt_is_expr(p, t) || pt_len(p, t) == 0) return false;
        PT h = pt_item(p, t, 0);
        AtomKind k = tu_kind(p->u, h.id);
        if (k == ATOM_SYMBOL) return true;
        if (k != ATOM_GROUNDED || tu_ground_kind(p->u, h.id) == GV_STRING) return false;
        /* an operation spelled by a name, not a number */
        const char *s = leaf_text(p, h.id);
        return s && !(s[0] >= '0' && s[0] <= '9') && !(s[0] == '-' && s[1] >= '0' && s[1] <= '9');
    }
    if (guard == GSLT_PRES_GUARD_CALLABLE_HEAD) {
        if (!pt_is_expr(p, t) || pt_len(p, t) == 0) return false;
        PT h = pt_item(p, t, 0);
        AtomKind k = tu_kind(p->u, h.id);
        if (k == ATOM_EXPR || k == ATOM_SYMBOL) return true;
        if (k == ATOM_VAR) return false;
        if (k == ATOM_GROUNDED) {
            /* a literal (a string or a number of any width) is no callee */
            if (tu_ground_kind(p->u, h.id) == GV_STRING) return false;
            const char *s = leaf_text(p, h.id);
            if (!s) return false;
            if (s[0] >= '0' && s[0] <= '9') return false;
            if (s[0] == '-' && s[1] >= '0' && s[1] <= '9') return false;
            return true;
        }
        return false;
    }
    return true;
}

static int16_t item_at(const GSLTPresentationTablesV1 *tb, int prod, int k) {
    return tb->prod_rhs[tb->prod_rhs_off[prod] + (uint32_t)k];
}

static bool is_arg_item(const GSLTPresentationTablesV1 *tb, int prod, int k) {
    int16_t sym = item_at(tb, prod, k);
    return sym < 0 || tb->terminal_kind[sym] == GSLT_PRES_TERM_TOKEN;
}

static bool same_head(Pr *p, AtomId a, AtomId b) {
    if (a == b) return true;
    if (tu_kind(p->u, a) != ATOM_SYMBOL || tu_kind(p->u, b) != ATOM_SYMBOL) return false;
    size_t an, bn;
    const char *at = name_text(p->u, a, &an), *bt = name_text(p->u, b, &bn);
    return same_text(at, an, bt, bn);
}

/* The roles of a call's N arguments: the document's own declaration of its
   head with N arguments, else the builtins' declaration of the head with N
   arguments, else every argument runs (an undeclared position runs). */
static Role call_args_role(Pr *p, PT head, uint32_t n) {
    const GSLTPresentationTablesV1 *tb = p->tb;
    Role r = role_plain(GSLT_PRES_ROLE_RUN);
    if (head.kind != P_ATOM) return r;
    for (size_t k = 0; k < p->n_sigs; k++) {
        if (p->sigs[k].n == n && same_head(p, p->sigs[k].head, head.id)) {
            r.items = p->sigs[k].roles;
            r.n_items = p->sigs[k].n;
            return r;
        }
    }
    const char *name = NULL;
    size_t len = 0;
    AtomKind kind = tu_kind(p->u, head.id);
    if (kind == ATOM_SYMBOL) {
        name = name_text(p->u, head.id, &len);
    } else if (kind == ATOM_GROUNDED && tu_ground_kind(p->u, head.id) != GV_STRING) {
        name = leaf_text(p, head.id);
        len = name ? strlen(name) : 0;
    }
    if (!name || !tb->n_sigs) return r;
    for (uint16_t k = 0; k < tb->n_sigs; k++) {
        if (tb->sig_len[k] == n && strlen(tb->sig_head[k]) == len && memcmp(tb->sig_head[k], name, len) == 0) {
            r.items = tb->role_code + tb->sig_off[k];
            r.n_items = tb->sig_len[k];
            return r;
        }
    }
    return r;
}

/* The role of child K of production PROD printed in role PARENT: inside data
   everything is data; a definition's head is a call pattern whose arguments
   are data; otherwise the production's declared role for the child. */
static Role child_role(Pr *p, int prod, int k, const PT *env, Role parent) {
    const GSLTPresentationTablesV1 *tb = p->tb;
    if (parent.role == GSLT_PRES_ROLE_DATA) return role_plain(GSLT_PRES_ROLE_DATA);
    uint8_t kind = tb->prod_kind[prod];
    if (kind == GSLT_PRES_PROD_LIST_ONE || kind == GSLT_PRES_PROD_LIST_CONS)
        return k == 0 ? item_role(parent, 0) : role_shift(parent);
    int32_t off = tb->prod_role_off ? tb->prod_role_off[prod] : -1;
    uint8_t code = off < 0 ? GSLT_PRES_ROLE_INHERIT : tb->role_code[off + k];
    if (parent.role == GSLT_PRES_ROLE_HEAD)
        return role_plain(code == GSLT_PRES_ROLE_RUN ? GSLT_PRES_ROLE_HEAD : GSLT_PRES_ROLE_DATA);
    if (code == GSLT_PRES_ROLE_PATTERN)
        code = parent.role == GSLT_PRES_ROLE_SOURCE ? GSLT_PRES_ROLE_DATA : GSLT_PRES_ROLE_INHERIT;
    if (code == GSLT_PRES_ROLE_INHERIT)
        return role_plain(parent.role == GSLT_PRES_ROLE_LIST ? GSLT_PRES_ROLE_RUN : parent.role);
    if (code == GSLT_PRES_ROLE_ARGS) {
        PT args = env[k];
        uint32_t n = pt_is_expr(p, args) ? pt_len(p, args) : 0;
        return call_args_role(p, env[0], n);
    }
    return role_plain(code);
}

static bool family_has_leaves(const GSLTPresentationTablesV1 *tb, int fam) {
    for (int q = 0; q < tb->n_productions; q++)
        if (tb->prod_kind[q] == GSLT_PRES_PROD_TOKEN && tb->nt_family[tb->prod_lhs[q]] == fam) return true;
    return false;
}

typedef enum {
    RF_ENTER,
    RF_LIST_STEP,
    RF_FORM_TRY,
    RF_ITEMS_LOOP,
} RenderStage;

typedef struct {
    PT t;
    int nt;
    Role r;
    RenderStage stage;
    bool is_list;
    uint16_t f;
    int prod;
    int item_k;
    int argk;
    int pp;
    bool paren;
    bool pending_glue;
    bool any_bound;
    size_t mark_t, mark_x;
    PT env[32];
    AtomId saved_ctx[GSLT_PRES_MAX_CHANNELS];
    bool saved_set[GSLT_PRES_MAX_CHANNELS];
    bool bound[GSLT_PRES_MAX_CHANNELS];
    uint32_t saved_used[GSLT_PRES_MAX_CHANNELS];
} RenderFrame;

static bool render_push(RenderFrame **stack, size_t *sp, size_t *cap, PT t, int nt, Role r) {
    if (*sp == *cap) {
        size_t nc = *cap ? (*cap) * 2 : 64;
        if (nc <= *cap || nc > SIZE_MAX / sizeof **stack) return false;
        RenderFrame *grown = realloc(*stack, nc * sizeof *grown);
        if (!grown) return false;
        *stack = grown;
        *cap = nc;
    }
    RenderFrame *fr = &(*stack)[(*sp)++];
    fr->t = t;
    fr->nt = nt;
    fr->r = r;
    fr->stage = RF_ENTER;
    fr->is_list = false;
    fr->f = 0;
    fr->prod = -1;
    fr->item_k = 0;
    fr->argk = 0;
    fr->pp = -1;
    fr->paren = false;
    fr->pending_glue = false;
    fr->any_bound = false;
    fr->mark_t = 0;
    fr->mark_x = 0;
    return true;
}

static bool render(Pr *p, PT root_t, int root_nt, Role root_r) {
    const GSLTPresentationTablesV1 *tb = p->tb;
    RenderFrame *stack = NULL;
    size_t sp = 0, cap = 0;
    if (!render_push(&stack, &sp, &cap, root_t, root_nt, root_r)) return false;

    bool has_child = false;
    bool child_ok = false;

    while (sp) {
        RenderFrame *fr = &stack[sp - 1];

        if (fr->stage == RF_ENTER) {
            if (tb->nt_is_list[fr->nt]) {
                fr->is_list = true;
                fr->stage = RF_LIST_STEP;
            } else {
                int fam = tb->nt_family[fr->nt];
                bool leaf = fr->t.kind == P_ATOM && tu_kind(p->u, fr->t.id) != ATOM_EXPR;
                if (leaf && fam == tb->leaf_family) {
                    child_ok = render_leaf(p, fr->t, fam);
                    has_child = true;
                    --sp;
                    continue;
                }
                if (leaf && family_has_leaves(tb, fam)) {
                    size_t mark_t = p->n_toks, mark_x = p->n_text;
                    if (render_leaf(p, fr->t, fam)) {
                        child_ok = true;
                        has_child = true;
                        --sp;
                        continue;
                    }
                    p->n_toks = mark_t;
                    p->n_text = mark_x;
                }
                fr->f = 0;
                fr->stage = RF_FORM_TRY;
            }
        }

        if (fr->stage == RF_LIST_STEP) {
            if (!pt_is_expr(p, fr->t)) {
                child_ok = false; has_child = true; --sp; continue;
            }
            uint32_t n = pt_len(p, fr->t);
            if (n == 0) {
                child_ok = tb->nt_list_empty[fr->nt] >= 0;
                has_child = true;
                --sp;
                continue;
            }
            PT head = pt_item(p, fr->t, 0);
            PT rest = {P_SLICE, fr->t.id, (fr->t.kind == P_SLICE ? fr->t.off : 0u) + 1u};
            if (n == 1 && tb->nt_list_one[fr->nt] >= 0) {
                fr->prod = tb->nt_list_one[fr->nt];
                fr->env[0] = head;
            } else {
                if (tb->nt_list_cons[fr->nt] < 0) {
                    child_ok = false; has_child = true; --sp; continue;
                }
                fr->prod = tb->nt_list_cons[fr->nt];
                fr->env[0] = head;
                fr->env[1] = rest;
            }
            fr->item_k = 0;
            fr->argk = 0;
            fr->paren = false;
            fr->pp = -1;
            fr->any_bound = false;
            fr->pending_glue = false;
            fr->stage = RF_ITEMS_LOOP;
        }

        if (fr->stage == RF_FORM_TRY) {
            int fam = tb->nt_family[fr->nt];
            int lvl = tb->nt_level[fr->nt];
            bool started = false;
            while (fr->f < tb->n_forms) {
                int prod = tb->forms[fr->f];
                int lhs = tb->prod_lhs[prod];
                if (tb->nt_family[lhs] != fam) { fr->f++; continue; }
                /* a form prints only in the roles of its look; a list prints only
                   in the forms that declare the list look */
                uint8_t look = tb->prod_look ? tb->prod_look[prod] : 0;
                if (look ? !(look & GSLT_PRES_LOOK_BIT(fr->r.role))
                         : fr->r.role == GSLT_PRES_ROLE_LIST) {
                    fr->f++;
                    continue;
                }
                for (int k = 0; k < 32; k++) fr->env[k].kind = P_NONE;
                for (int k = 0; k < GSLT_PRES_MAX_CHANNELS; k++) p->mbind_set[k] = false;
                const int32_t *pc = tb->tcode + tb->prod_template[prod];
                if (!tmatch(p, &pc, fr->t, fr->env)) { fr->f++; continue; }
                if (!guard_ok(p, tb->prod_guard[prod], fr->t)) { fr->f++; continue; }
                bool paren = tb->nt_level[lhs] < lvl;
                int pp = paren ? tb->family_paren[fam] : -1;
                if (paren && pp < 0) { fr->f++; continue; }
                /* the channels this form's template names become its scope's */
                fr->any_bound = false;
                for (int k = 0; k < GSLT_PRES_MAX_CHANNELS; k++) {
                    fr->bound[k] = p->mbind_set[k];
                    if (!fr->bound[k]) continue;
                    fr->any_bound = true;
                    fr->saved_ctx[k] = p->ctx[k];
                    fr->saved_set[k] = p->ctx_set[k];
                    fr->saved_used[k] = p->ctx_used[k];
                    p->ctx[k] = p->mbind[k];
                    p->ctx_set[k] = true;
                    p->ctx_used[k] = 0;
                }
                fr->mark_t = p->n_toks;
                fr->mark_x = p->n_text;
                bool prefix_ok = true;
                if (paren) {
                    /* the coercion's terminals before its category */
                    int plen = tb->prod_len[pp];
                    for (int k = 0; k < plen && item_at(tb, pp, k) >= 0; k++) {
                        const char *s = tb->terminal_text[item_at(tb, pp, k)];
                        if (!tok_push(p, s, strlen(s), false, true, false)) {
                            prefix_ok = false;
                            break;
                        }
                    }
                }
                if (!prefix_ok) {
                    for (int k = 0; k < GSLT_PRES_MAX_CHANNELS; k++) {
                        if (!fr->bound[k]) continue;
                        p->ctx[k] = fr->saved_ctx[k];
                        p->ctx_set[k] = fr->saved_set[k];
                        p->ctx_used[k] = fr->saved_used[k];
                    }
                    p->n_toks = fr->mark_t;
                    p->n_text = fr->mark_x;
                    fr->f++;
                    continue;
                }
                fr->prod = prod;
                fr->paren = paren;
                fr->pp = pp;
                fr->item_k = 0;
                fr->argk = 0;
                fr->pending_glue = false;
                fr->stage = RF_ITEMS_LOOP;
                started = true;
                break;
            }
            if (!started) {
                child_ok = false;
                has_child = true;
                --sp;
                continue;
            }
        }

        if (fr->stage == RF_ITEMS_LOOP) {
            bool items_ok = true;
            if (has_child) {
                has_child = false;
                if (!child_ok) {
                    items_ok = false;
                } else {
                    if (fr->pending_glue && !tok_push(p, "", 0, false, false, true))
                        items_ok = false;
                    fr->pending_glue = false;
                    fr->item_k++;
                }
            }
            bool pushed = false;
            bool tail_list = false;
            int prod = fr->prod;
            int len = tb->prod_len[prod];
            /* the data look's braces, f{a, b}, are brackets of a literal: glued to
               the head and tight inside, never a block */
            bool data_look = tb->prod_look && tb->prod_look[prod] == GSLT_PRES_LOOK_BIT(GSLT_PRES_ROLE_DATA);
            while (items_ok && fr->item_k < len) {
                int k = fr->item_k;
                int16_t sym = item_at(tb, prod, k);
                bool is_arg = sym < 0 || tb->terminal_kind[sym] == GSLT_PRES_TERM_TOKEN;
                /* a call f(a) and data f[a] or f{a} keep their bracket on the head */
                bool next_open = k + 1 < len && item_at(tb, prod, k + 1) >= 0 &&
                                 tb->terminal_kind[item_at(tb, prod, k + 1)] != GSLT_PRES_TERM_TOKEN &&
                                 (strcmp(tb->terminal_text[item_at(tb, prod, k + 1)], "(") == 0 ||
                                  (is_arg_item(tb, prod, k) &&
                                   (strcmp(tb->terminal_text[item_at(tb, prod, k + 1)], "[") == 0 ||
                                    (data_look && strcmp(tb->terminal_text[item_at(tb, prod, k + 1)], "{") == 0))));
                if (!is_arg) {
                    const char *s = tb->terminal_text[sym];
                    bool brace = data_look && (!strcmp(s, "{") || !strcmp(s, "}"));
                    bool closer = !strcmp(s, ")") || !strcmp(s, "]") || !strcmp(s, ",") || !strcmp(s, ";") ||
                                  (brace && !strcmp(s, "}"));
                    bool opener = !strcmp(s, "(") || !strcmp(s, "[") || (brace && !strcmp(s, "{"));
                    bool next_nt = k + 1 < len && (item_at(tb, prod, k + 1) < 0 ||
                                                   tb->terminal_kind[item_at(tb, prod, k + 1)] == GSLT_PRES_TERM_TOKEN);
                    bool gl = false, gr = false;
                    int spacing = tb->terminal_spacing ? tb->terminal_spacing[sym] : GSLT_PRES_SPACING_DEFAULT;
                    if (spacing == GSLT_PRES_SPACING_TIGHT) gl = gr = true;
                    else if (spacing == GSLT_PRES_SPACING_PREFIX) gr = true;
                    else if (closer) gl = true;
                    else if (opener) gr = true;
                    else if (k == 0 && next_nt && !word_like(s)) gr = true;
                    if (!term_push(p, sym, s, gl, gr)) { items_ok = false; break; }
                    if (brace) p->toks[p->n_toks - 1].term = -1; /* a literal's brace, no block */
                    if (word_like(s) && next_open && spacing != GSLT_PRES_SPACING_SPACED &&
                        !tok_push(p, "", 0, false, false, true)) {
                        items_ok = false;
                        break;
                    }
                    fr->item_k++;
                    continue;
                }
                Role sub_role = child_role(p, prod, fr->argk, fr->env, fr->r);
                PT sub = fr->env[fr->argk++];
                if (sub.kind == P_NONE) {
                    /* a channel item the template leaves to its scope */
                    int ch = sym < 0 ? tb->nt_channel[-sym - 1] : -1;
                    if (ch < 0 || !p->ctx_set[ch]) { items_ok = false; break; }
                    sub.kind = P_ATOM;
                    sub.id = p->ctx[ch];
                    sub.off = 0;
                    p->ctx_used[ch]++;
                }
                if (sym < 0) {
                    int child_nt = -sym - 1;
                    /* Tail-call eliminate the rest of a list so flat lists of
                       arbitrary length use O(1) stack frames. */
                    if (fr->is_list && k + 1 == len && !next_open && child_nt == fr->nt) {
                        fr->t = sub;
                        fr->r = sub_role;
                        fr->stage = RF_LIST_STEP;
                        tail_list = true;
                        break;
                    }
                    fr->pending_glue = next_open;
                    if (!render_push(&stack, &sp, &cap, sub, child_nt, sub_role)) {
                        while (sp) {
                            RenderFrame *unw = &stack[--sp];
                            if (!unw->is_list && unw->stage == RF_ITEMS_LOOP) {
                                for (int k = 0; k < GSLT_PRES_MAX_CHANNELS; k++) {
                                    if (!unw->bound[k]) continue;
                                    p->ctx[k] = unw->saved_ctx[k];
                                    p->ctx_set[k] = unw->saved_set[k];
                                    p->ctx_used[k] = unw->saved_used[k];
                                }
                            }
                        }
                        free(stack);
                        return false;
                    }
                    pushed = true;
                    break;
                } else {
                    if (!render_leaf(p, sub, tb->leaf_family)) { items_ok = false; break; }
                    if (next_open && !tok_push(p, "", 0, false, false, true)) {
                        items_ok = false;
                        break;
                    }
                    fr->item_k++;
                }
            }
            if (tail_list || pushed) continue;

            if (fr->is_list) {
                child_ok = items_ok;
                has_child = true;
                --sp;
                continue;
            }
            if (items_ok && fr->paren) {
                int plen = tb->prod_len[fr->pp], k = 0;
                while (k < plen && item_at(tb, fr->pp, k) >= 0) k++;
                for (k = k + 1; k < plen; k++) {
                    const char *s = tb->terminal_text[item_at(tb, fr->pp, k)];
                    if (!tok_push(p, s, strlen(s), true, false, false)) {
                        items_ok = false;
                        break;
                    }
                }
            }
            if (items_ok && fr->any_bound) {
                /* every channel the atom has must be written at least once */
                for (int k = 0; k < GSLT_PRES_MAX_CHANNELS; k++)
                    if (fr->bound[k] && p->ctx_used[k] == 0) items_ok = false;
            }
            for (int k = 0; k < GSLT_PRES_MAX_CHANNELS; k++) {
                if (!fr->bound[k]) continue;
                p->ctx[k] = fr->saved_ctx[k];
                p->ctx_set[k] = fr->saved_set[k];
                p->ctx_used[k] = fr->saved_used[k];
            }
            if (items_ok) {
                child_ok = true;
                has_child = true;
                --sp;
                continue;
            }
            p->n_toks = fr->mark_t;
            p->n_text = fr->mark_x;
            fr->f++;
            fr->stage = RF_FORM_TRY;
        }
    }

    free(stack);
    return child_ok;
}

typedef struct {
    char *s;
    size_t n, cap;
} SB;

static bool sb_put(SB *b, const char *s, size_t n) {
    if (b->n + n + 1 > b->cap) {
        size_t nc = (b->n + n + 1) * 2;
        char *t = realloc(b->s, nc);
        if (!t) return false;
        b->s = t;
        b->cap = nc;
    }
    memcpy(b->s + b->n, s, n);
    b->n += n;
    b->s[b->n] = '\0';
    return true;
}

static void join(Pr *p, size_t from, size_t to, SB *out) {
    bool nospace = true;
    for (size_t i = from; i < to; i++) {
        PTok *t = &p->toks[i];
        if (t->glue) { nospace = true; continue; }
        if (!(nospace || t->gl)) sb_put(out, " ", 1);
        sb_put(out, p->text + t->off, t->len);
        nospace = t->gr;
    }
}

static bool tok_is(Pr *p, size_t i, const char *s) {
    PTok *t = &p->toks[i];
    return !t->glue && t->len == strlen(s) && memcmp(p->text + t->off, s, t->len) == 0;
}

/* a block's brace (a literal's braces, f{a}, carry no terminal) */
static bool tok_is_block(Pr *p, size_t i, const char *s) {
    return tok_is(p, i, s) && p->toks[i].term >= 0;
}

#define LAYOUT_WIDTH 96

/* A statement too long for one line: a brace group stays flat when it fits,
   otherwise it breaks after "{", after each comma directly inside it and
   before "}"; a let chain breaks after "in".  Layout never changes the atoms. */
static void layout(Pr *p, size_t from, size_t to, SB *out) {
    char stack[256];
    int sp = 0, ind = 0;
    bool nospace = true, fresh = false;
    size_t col = 0;
    for (size_t i = from; i < to; i++) {
        PTok *t = &p->toks[i];
        if (t->glue) { nospace = true; continue; }
        const char *sep = fresh ? "" : ((nospace || t->gl) ? "" : " ");
        if (tok_is_block(p, i, "{")) {
            size_t j = i, depth = 0;
            for (; j < to; j++) {
                if (tok_is_block(p, j, "{")) depth++;
                else if (tok_is_block(p, j, "}") && --depth == 0) break;
            }
            SB flat = {0};
            join(p, i, j < to ? j + 1 : to, &flat);
            if (col + strlen(sep) + flat.n <= LAYOUT_WIDTH) {
                sb_put(out, sep, strlen(sep));
                sb_put(out, flat.s ? flat.s : "", flat.n);
                col += strlen(sep) + flat.n;
                free(flat.s);
                i = j < to ? j : to - 1;
                nospace = false;
                fresh = false;
                continue;
            }
            free(flat.s);
            ind++;
            sb_put(out, sep, strlen(sep));
            sb_put(out, "{\n", 2);
            for (int k = 0; k < ind; k++) sb_put(out, "  ", 2);
            if (sp < 255) stack[sp++] = '{';
            nospace = true;
            fresh = true;
            col = (size_t)(2 * ind);
            continue;
        }
        if (tok_is_block(p, i, "}") && sp > 0 && stack[sp - 1] == '{') {
            ind--;
            sb_put(out, "\n", 1);
            for (int k = 0; k < ind; k++) sb_put(out, "  ", 2);
            sb_put(out, "}", 1);
            sp--;
            nospace = false;
            fresh = false;
            col = (size_t)(2 * ind + 1);
            continue;
        }
        sb_put(out, sep, strlen(sep));
        sb_put(out, p->text + t->off, t->len);
        col += strlen(sep) + t->len;
        if (tok_is(p, i, "(") || tok_is(p, i, "[") || tok_is(p, i, "{")) {
            if (sp < 255) stack[sp++] = '(';
            nospace = t->gr;
            fresh = false;
        } else if (tok_is(p, i, ")") || tok_is(p, i, "]") || tok_is(p, i, "}")) {
            if (sp > 0) sp--;
            nospace = t->gr;
            fresh = false;
        } else if ((t->term >= 0 && p->tb->terminal_break && p->tb->terminal_break[t->term] && sp > 0 &&
                    stack[sp - 1] == '{') ||
                   (tok_is(p, i, "in") && !(sp > 0 && stack[sp - 1] != '{'))) {
            sb_put(out, "\n", 1);
            for (int k = 0; k < ind; k++) sb_put(out, "  ", 2);
            nospace = true;
            fresh = true;
            col = (size_t)(2 * ind);
        } else {
            nospace = t->gr;
            fresh = false;
        }
    }
}

static bool layout_boundary(Pr *p, size_t i) {
    int term = p->toks[i].term;
    return term >= 0 && ((p->tb->terminal_break && p->tb->terminal_break[term]) ||
                        term == p->tb->layout_sep || tok_is(p, i, "in") ||
                        tok_is(p, i, "=>") || tok_is(p, i, "=="));
}

static int group_change(Pr *p, size_t i) {
    if (tok_is(p, i, "(") || tok_is(p, i, "[") || tok_is(p, i, "{")) return 1;
    if (tok_is(p, i, ")") || tok_is(p, i, "]") || tok_is(p, i, "}")) return -1;
    return 0;
}

/* At a separator, keep the next field on this line if it fits. A
 * separator inside the field belongs to its own group. Look ahead at
 * most one line, independent of the total length of a binding list. */
static bool layout_field_fits(Pr *p, size_t i, size_t to, size_t col) {
    const GSLTPresentationTablesV1 *tb = p->tb;
    size_t first = i;
    int depth = 0;
    bool space = true;
    for (; i < to; ++i) {
        PTok *t = &p->toks[i];
        if (t->glue) { space = false; continue; }
        if (t->term == tb->layout_close || t->term == tb->layout_sep ||
            (i > first && depth <= 0 && tok_is_block(p, i, "for"))) break;
        if (space && !t->gl && !(t->term >= 0 && tb->terminal_layout[t->term] == 1)) ++col;
        col += t->len;
        if (col > LAYOUT_WIDTH) return false;
        if (depth <= 0 && layout_boundary(p, i)) break;
        depth += group_change(p, i);
        space = !t->gr;
    }
    return true;
}

static void layout_newline(SB *out, size_t *start, size_t indent) {
    sb_put(out, "\n", 1);
    *start = out->n;
    for (size_t i = 0; i < indent; ++i) sb_put(out, " ", 1);
}

/* A statement of a presentation with layout.  A block (the grammar's "{" ...
   "}" after a layout word) is written by indentation when nothing follows it
   on its line except the end of the statement, the separator of an enclosing
   indented block, or a stop word; otherwise with explicit braces, which the
   layout rules read the same way.  Indented blocks open 4 columns right of
   the line that opens them, so the layout rules give back the braces and
   separators the printer left out. */
static void layout_blocks(Pr *p, size_t from, size_t to, SB *out) {
    const GSLTPresentationTablesV1 *tb = p->tb;
    size_t n = to - from;
    enum { BRACED, INDENTED, INLINE_FIELD };
    uint8_t *implicit = calloc(n ? n : 1, sizeof *implicit); /* by the index of "{" */
    size_t *match = calloc(n ? n : 1, sizeof *match);     /* "}" -> its "{" */
    size_t *stk = calloc(n ? n : 1, sizeof *stk);
    uint8_t *stk_imp = calloc(n ? n : 1, sizeof *stk_imp);
    if (!implicit || !match || !stk || !stk_imp) goto out;
    size_t sp = 0;
    for (size_t i = 0; i < n; i++) {
        PTok *t = &p->toks[from + i];
        if (t->glue) continue;
        if (t->term == tb->layout_open) stk[sp++] = i;
        else if (t->term == tb->layout_close && sp > 0) match[i] = stk[--sp];
    }
    /* which blocks may be indented, from the end */
    {
        /* A block right before a stop word is always indented: under BNFC's
           layout rules a stop word after an explicit block would close the
           enclosing indented block instead. */
        bool tail = true;
        sp = 0;
        for (size_t j = n; j-- > 0;) {
            PTok *t = &p->toks[from + j];
            if (t->glue) continue;
            if (t->term == tb->layout_close) {
                /* The argument delimiter closes an inline annotation.
                 * Data braces have no preceding layout word. */
                size_t open = match[j];
                int intro = open ? p->toks[from + open - 1].term : -1;
                bool field = open >= 3 && intro >= 0 && tb->terminal_layout[intro] == 1 &&
                    (tok_is(p, from + open - 3, "(") || tok_is(p, from + open - 3, ",")) &&
                    j + 1 < n &&
                    (tok_is(p, from + j + 1, ",") || tok_is(p, from + j + 1, ")"));
                implicit[open] = tail ? INDENTED : field ? INLINE_FIELD : BRACED;
                stk_imp[sp++] = tail;
                continue;
            }
            if (t->term == tb->layout_open) {
                if (sp > 0) sp--;
                tail = false;
                continue;
            }
            if (t->term >= 0 && tb->terminal_layout[t->term] == 2) { tail = true; continue; }
            if (t->term == tb->layout_sep && sp > 0) { tail = stk_imp[sp - 1]; continue; }
            tail = false;
        }
    }
    /* write */
    {
        /* Reuse the two matching stacks for the enclosing block margin
         * and the indentation of the physical line that introduced it. */
        size_t line_indent = 0, margin = 0, start = out->n;
        int group = 0;
        bool nospace = true;
        sp = 0;
        for (size_t i = 0; i < n; i++) {
            PTok *t = &p->toks[from + i];
            if (t->glue) { nospace = true; continue; }
            if (t->term == tb->layout_open) {
                if (implicit[i] == INLINE_FIELD && group > 0) {
                    stk_imp[sp++] = INLINE_FIELD;
                } else if (implicit[i] == INDENTED) {
                    stk[sp] = line_indent;
                    match[sp] = margin;
                    stk_imp[sp++] = true;
                    line_indent = margin + 4;
                    margin = line_indent;
                    layout_newline(out, &start, margin);
                    nospace = true;
                } else {
                    stk_imp[sp++] = false;
                    if (!nospace) sb_put(out, " ", 1);
                    sb_put(out, "{", 1);
                    nospace = false;
                }
                continue;
            }
            if (t->term == tb->layout_close) {
                uint8_t imp = sp > 0 ? stk_imp[--sp] : BRACED;
                if (imp == INLINE_FIELD) continue;
                if (imp) {
                    line_indent = stk[sp];
                    margin = match[sp];
                    /* a stop word follows on a line of its own */
                    size_t j = i + 1;
                    while (j < n && p->toks[from + j].glue) j++;
                    if (j < n && p->toks[from + j].term >= 0 && tb->terminal_layout[p->toks[from + j].term] == 2) {
                        layout_newline(out, &start, margin);
                        nospace = true;
                    }
                } else {
                    sb_put(out, " }", 2);
                    nospace = false;
                }
                continue;
            }
            if (t->term == tb->layout_sep && sp > 0) {
                if (stk_imp[sp - 1] == INDENTED) {
                    margin = line_indent;
                    layout_newline(out, &start, margin);
                    nospace = true;
                } else {
                    sb_put(out, ";", 1);
                    nospace = false;
                }
                continue;
            }
            bool layout_word = t->term >= 0 && tb->terminal_layout[t->term] == 1;
            if (!(nospace || t->gl || layout_word)) {
                if (i && (layout_boundary(p, from + i - 1) || tok_is_block(p, from + i, "for")) &&
                    !layout_field_fits(p, from + i, to, out->n - start)) {
                    /* Stay strictly to the right of the active block, so
                     * the reader cannot insert a statement separator. */
                    margin = line_indent + 4 + (group <= 1 ? 0u : group >= 4 ? 6u : 2u * (group - 1));
                    layout_newline(out, &start, margin);
                } else sb_put(out, " ", 1);
            }
            sb_put(out, p->text + t->off, t->len);
            group += group_change(p, from + i);
            nospace = t->gr;
        }
    }
out:
    free(implicit);
    free(match);
    free(stk);
    free(stk_imp);
}

/* A canonical view of atoms for comparing readers: every leaf is tagged with
   its kind and written as a quoted string, so no two atoms share a view.
   (var "n") (sym "s") (str "...") (gnd "text"), expressions in parentheses,
   a !-statement as (run atom). */
static void put_quoted(SB *b, const char *s, size_t n) {
    sb_put(b, "\"", 1);
    for (size_t i = 0; i < n; i++) {
        char c = s[i];
        if (c == '"' || c == '\\') { sb_put(b, "\\", 1); sb_put(b, &c, 1); }
        else if (c == '\n') sb_put(b, "\\n", 2);
        else if (c == '\t') sb_put(b, "\\t", 2);
        else if (c == '\r') sb_put(b, "\\r", 2);
        else if (c == '\0') sb_put(b, "\\x00", 4); /* a view is a C string */
        else sb_put(b, &c, 1);
    }
    sb_put(b, "\"", 1);
}

/* the variables of one statement, numbered by first occurrence */
typedef struct {
    VarId *ids;
    size_t n, cap;
} VarOrder;

static size_t var_ordinal(VarOrder *vo, VarId v) {
    for (size_t i = 0; i < vo->n; i++)
        if (var_id_eq(vo->ids[i], v)) return i;
    if (vo->n == vo->cap) {
        size_t nc = vo->cap ? vo->cap * 2 : 16;
        VarId *ids = realloc(vo->ids, nc * sizeof *ids);
        if (!ids) return SIZE_MAX;
        vo->ids = ids;
        vo->cap = nc;
    }
    vo->ids[vo->n] = v;
    return vo->n++;
}

static bool symbol_named(const TermUniverse *u, AtomId a, const char *name) {
    if (tu_kind(u, a) != ATOM_SYMBOL) return false;
    size_t n;
    const char *text = name_text(u, a, &n);
    return same_text(text, n, name, strlen(name));
}

typedef struct {
    uint8_t kind; /* 0 = atom, 1 = space, 2 = rparen */
    AtomId id;
} CanonStep;

static void canonical_atom(TermUniverse *u, Arena *a, AtomId root, SB *out, VarOrder *vo) {
    CanonStep inline_stack[64];
    CanonStep *stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    stack[sp++] = (CanonStep){0, root};
    while (sp) {
        CanonStep step = stack[--sp];
        if (step.kind == 1) { sb_put(out, " ", 1); continue; }
        if (step.kind == 2) { sb_put(out, ")", 1); continue; }
        AtomId id = step.id;
        switch (tu_kind(u, id)) {
        case ATOM_VAR: {
            size_t length;
            const char *name = name_text(u, id, &length);
            char num[32];
            sb_put(out, "(var ", 5);
            put_quoted(out, name, length);
            snprintf(num, sizeof num, " %zu)", var_ordinal(vo, tu_var_id(u, id)));
            sb_put(out, num, strlen(num));
            break;
        }
        case ATOM_SYMBOL: {
            size_t length;
            const char *name = name_text(u, id, &length);
            sb_put(out, "(sym ", 5);
            put_quoted(out, name, length);
            sb_put(out, ")", 1);
            break;
        }
        case ATOM_GROUNDED: {
            if (tu_ground_kind(u, id) == GV_STRING) {
                Atom *atom = term_universe_get_atom(u, id);
                sb_put(out, "(str ", 5);
                put_quoted(out, atom->ground.sval, atom->ground.slen);
                sb_put(out, ")", 1);
                break;
            }
            char buf[64];
            const char *text;
            if (tu_ground_kind(u, id) == GV_FLOAT && float_spelling(tu_float(u, id), buf, sizeof buf)) text = buf;
            else text = term_universe_atom_to_parseable_string(a, u, id);
            sb_put(out, "(gnd ", 5);
            put_quoted(out, text ? text : "?", text ? strlen(text) : 1);
            sb_put(out, ")", 1);
            break;
        }
        case ATOM_EXPR: {
            CettaExprLen n = tu_arity(u, id);
            sb_put(out, "(", 1);
            size_t need = (size_t)n * 2u + 1u;
            if (need > SIZE_MAX - sp) goto done;
            if (sp + need > cap) {
                size_t nc = cap;
                while (nc < sp + need) {
                    if (nc > SIZE_MAX / 2) goto done;
                    nc *= 2;
                }
                if (nc > SIZE_MAX / sizeof *stack) goto done;
                CanonStep *grown = stack == inline_stack
                    ? malloc(nc * sizeof *grown)
                    : realloc(stack, nc * sizeof *grown);
                if (!grown) goto done;
                if (stack == inline_stack) memcpy(grown, inline_stack, sp * sizeof *grown);
                stack = grown; cap = nc;
            }
            stack[sp++] = (CanonStep){2, CETTA_ATOM_ID_NONE};
            for (CettaExprLen k = n; k-- > 0;) {
                stack[sp++] = (CanonStep){0, child_of(u, id, (CettaExprIndex)k)};
                if (k) stack[sp++] = (CanonStep){1, CETTA_ATOM_ID_NONE};
            }
            break;
        }
        }
    }
done:
    if (stack != inline_stack) free(stack);
}

char *gslt_presentation_v1_canonical_ids(TermUniverse *universe, const AtomId *ids, size_t n) {
    SB out = {0};
    Arena a;
    arena_init(&a);
    sb_put(&out, "", 0);
    VarOrder vo = {0};
    for (size_t i = 0; i < n; i++) {
        vo.n = 0; /* a statement is a variable scope */
        if (symbol_named(universe, ids[i], "!") && i + 1 < n) {
            sb_put(&out, "(run ", 5);
            canonical_atom(universe, &a, ids[++i], &out, &vo);
            sb_put(&out, ")\n", 2);
            continue;
        }
        canonical_atom(universe, &a, ids[i], &out, &vo);
        sb_put(&out, "\n", 1);
    }
    free(vo.ids);
    arena_free(&a);
    return out.s;
}

#include "gslt_canonical_reader.inc"

/* a kept comment in the presentation's comment syntax, a line at a time */
static void put_comment(const GSLTPresentationTablesV1 *tb, const char *text, SB *out) {
    const char *open = tb->n_line_comments ? tb->line_comment[0] : NULL;
    if (!open && tb->n_block_comments && !strstr(text, tb->block_close[0])) {
        sb_put(out, tb->block_open[0], strlen(tb->block_open[0]));
        sb_put(out, text, strlen(text));
        sb_put(out, tb->block_close[0], strlen(tb->block_close[0]));
        sb_put(out, "\n", 1);
        return;
    }
    if (!open) return;
    const char *line = text;
    for (;;) {
        const char *nl = strchr(line, '\n');
        size_t ln = nl ? (size_t)(nl - line) : strlen(line);
        sb_put(out, open, strlen(open));
        if (ln && line[0] != ' ') sb_put(out, " ", 1);
        sb_put(out, line, ln);
        sb_put(out, "\n", 1);
        if (!nl) break;
        line = nl + 1;
    }
}

void gslt_presentation_v1_put_metta_comment(const char *text, void *file) {
    FILE *f = file;
    const char *line = text;
    for (;;) {
        const char *nl = strchr(line, '\n');
        size_t ln = nl ? (size_t)(nl - line) : strlen(line);
        fputc(';', f);
        if (ln && line[0] != ' ') fputc(' ', f);
        fwrite(line, 1, ln, f);
        fputc('\n', f);
        if (!nl) break;
        line = nl + 1;
    }
}

static char *print_ids_internal(const GSLTPresentationTablesV1 *tb, GSLTPresentationGroundingKindV1 grounding,
                                TermUniverse *universe, const AtomId *ids, size_t n,
                                const GSLTPresentationCommentV1 *comments, size_t n_comments, char *err,
                                size_t errsz);

static bool g_soft_keywords = true;

/* The document's own declarations (: f (-> A1 .. An R)) give the positions
   of f's arguments: Ai = Atom or (Data T) holds, every other type runs. */
static bool collect_doc_sigs(Pr *p, const AtomId *ids, size_t n, AtomId bang) {
    TermUniverse *u = p->u;
    size_t cap = 0;
    for (size_t i = 0; i < n; i++) {
        if (ids[i] == bang && i + 1 < n) { i++; continue; }
        AtomId d = ids[i];
        if (tu_kind(u, d) != ATOM_EXPR || tu_arity(u, d) != 3 || !symbol_named(u, child_of(u, d, 0), ":"))
            continue;
        AtomId ty = child_of(u, d, 2);
        if (tu_kind(u, ty) != ATOM_EXPR || tu_arity(u, ty) < 2 || !symbol_named(u, child_of(u, ty, 0), "->"))
            continue;
        size_t na = (size_t)tu_arity(u, ty) - 2u;
        if (na > 32) continue;
        if (p->n_sigs == cap) {
            cap = cap ? cap * 2 : 16;
            DocSig *s = realloc(p->sigs, cap * sizeof *s);
            if (!s) return false;
            p->sigs = s;
        }
        DocSig *s = &p->sigs[p->n_sigs++];
        s->head = child_of(u, d, 1);
        s->n = (uint8_t)na;
        for (size_t j = 0; j < na; j++) {
            /* one rule with the builtins' declarations */
            AtomId a = child_of(u, ty, (CettaExprIndex)(1u + j));
            bool expr = tu_kind(u, a) == ATOM_EXPR;
            AtomId h = expr && tu_arity(u, a) > 0 ? child_of(u, a, 0) : a;
            const char *hn = NULL;
            size_t hl = 0;
            if (tu_kind(u, h) == ATOM_SYMBOL) {
                hn = name_text(u, h, &hl);
            }
            s->roles[j] = gslt_presentation_v1_role_of_type(hn, hl, expr ? (size_t)tu_arity(u, a) : 0u);
        }
    }
    return true;
}

void gslt_presentation_v1_set_soft_keywords(bool enabled) {
    g_soft_keywords = enabled;
}

char *gslt_presentation_v1_print_ids(const GSLTPresentationTablesV1 *tb, GSLTPresentationGroundingKindV1 grounding,
                                     TermUniverse *universe, const AtomId *ids, size_t n, char *err,
                                     size_t errsz) {
    return print_ids_internal(tb, grounding, universe, ids, n, NULL, 0, err, errsz);
}

char *gslt_presentation_v1_print_ids_comments(const GSLTPresentationTablesV1 *tb,
                                              GSLTPresentationGroundingKindV1 grounding, TermUniverse *universe,
                                              const AtomId *ids, size_t n,
                                              const GSLTPresentationCommentV1 *comments, size_t n_comments,
                                              char *err, size_t errsz) {
    return print_ids_internal(tb, grounding, universe, ids, n, comments, n_comments, err, errsz);
}

static char *print_ids_internal(const GSLTPresentationTablesV1 *tb, GSLTPresentationGroundingKindV1 grounding,
                                TermUniverse *universe, const AtomId *ids, size_t n,
                                const GSLTPresentationCommentV1 *comments, size_t n_comments, char *err,
                                size_t errsz) {
    Pr p;
    SB out = {0};
    bool ok = false;
    size_t next_comment = 0;
    if (err && errsz) err[0] = '\0';
    if (!tb || !universe || (n && !ids)) return NULL;
    if (tb->offside) {
        /* the printer lays out BNFC blocks; indented lines are not built */
        set_error(err, errsz, "the %s presentation reads indented lines; printing in it is not built", tb->name);
        return NULL;
    }
    memset(&p, 0, sizeof p);
    p.tb = tb;
    p.u = universe;
    p.err = err;
    p.errsz = errsz;
    arena_init(&p.arena);
    if (!ground_open(&p.g, grounding, universe) || !ground_begin(&p.g)) goto done;
    p.consts = calloc(tb->n_tconst ? tb->n_tconst : 1u, sizeof *p.consts);
    if (!p.consts) goto done;
    for (uint16_t k = 0; k < tb->n_tconst; k++) {
        size_t len = tb->tconst_len[k] & 0x7fffffffu;
        p.consts[k] = (tb->tconst_len[k] & 0x80000000u) ? ground_string(&p.g, (const uint8_t *)tb->tconst[k], len)
                                                        : ground_word(&p.g, (const uint8_t *)tb->tconst[k], len);
    }
    for (uint16_t q = 0; q < tb->n_productions; q++) {
        if (tb->prod_template[q] < 0) continue;
        const int32_t *pc = tb->tcode + tb->prod_template[q];
        if (t_has_run(&pc)) p.has_run = true;
    }
    AtomId bang = ground_word(&p.g, (const uint8_t *)"!", 1u);
    p.grounding = grounding;
    if (!collect_doc_sigs(&p, ids, n, bang)) goto done;
    sb_put(&out, "", 0);
    for (size_t i = 0; i < n; i++) {
        size_t first = i;
        while (next_comment < n_comments && comments[next_comment].before <= first)
            put_comment(tb, comments[next_comment++].text, &out);
        PT t = {P_ATOM, ids[i], 0};
        if (p.has_run && ids[i] == bang && i + 1 < n) {
            t.kind = P_RUN;
            t.id = ids[++i];
        }
        /* First with keyword-spelled symbols written bare; kept only when
           the statement reads back as the same atoms. */
        SB stmt = {0};
        bool done_stmt = false;
        for (int attempt = g_soft_keywords ? 0 : 1; attempt < 2 && !done_stmt; attempt++) {
            p.soft = attempt == 0;
            p.used_soft = false;
            p.n_toks = 0;
            p.n_text = 0;
            free(stmt.s);
            memset(&stmt, 0, sizeof stmt);
            if (!render(&p, t, tb->statement_nt, role_plain(GSLT_PRES_ROLE_RUN))) {
                if (attempt == 0) continue;
                char *txt = term_universe_atom_to_string(&p.arena, universe, t.id);
                set_error(err, errsz, "no view of the %s presentation prints %s%s", tb->name,
                          t.kind == P_RUN ? "!" : "", txt ? txt : "an atom");
                goto done;
            }
            if (tb->has_layout) {
                layout_blocks(&p, 0, p.n_toks, &stmt);
            } else {
                SB line = {0};
                join(&p, 0, p.n_toks, &line);
                if (line.n <= LAYOUT_WIDTH) sb_put(&stmt, line.s ? line.s : "", line.n);
                else layout(&p, 0, p.n_toks, &stmt);
                free(line.s);
            }
            sb_put(&stmt, tb->statement_end, strlen(tb->statement_end));
            if (attempt == 0 && p.used_soft) {
                AtomId *back = NULL;
                char rerr[256] = "";
                int nb = gslt_presentation_v1_read_ids(tb, grounding, stmt.s, stmt.n, universe, &back,
                                                       rerr, sizeof rerr);
                bool same = false;
                if (nb == (int)(i - first + 1)) {
                    char *a = gslt_presentation_v1_canonical_ids(universe, ids + first, i - first + 1);
                    char *b = gslt_presentation_v1_canonical_ids(universe, back, (size_t)nb);
                    same = a && b && strcmp(a, b) == 0;
                    free(a);
                    free(b);
                }
                free(back);
                if (!same) continue;
            }
            done_stmt = true;
        }
        sb_put(&out, stmt.s ? stmt.s : "", stmt.n);
        free(stmt.s);
    }
    while (next_comment < n_comments) put_comment(tb, comments[next_comment++].text, &out);
    ok = true;
done:
    free(p.toks);
    free(p.text);
    free(p.consts);
    free(p.sigs);
    arena_free(&p.arena);
    ground_close(&p.g);
    if (!ok) { free(out.s); return NULL; }
    return out.s;
}

/* ------------------------------------------------------------ the lint */

/* The role of every node of the parse tree, by the printer's own rule
   (child_role), from the statement down; a look that its position's role does
   not admit is reported.  Reading is position-free, so a wrong look never
   changes the atoms: the report says how the text misleads its reader. */
static void lint_report(SB *out, const uint8_t *src, uint32_t pos, const char *what, const char *text,
                        size_t text_len) {
    unsigned l = 1, c = 1;
    if (pos != UINT32_MAX) line_col(src, pos, &l, &c);
    char head[96];
    snprintf(head, sizeof head, "line %u, column %u: ", l, c);
    sb_put(out, head, strlen(head));
    sb_put(out, text, text_len);
    sb_put(out, what, strlen(what));
    sb_put(out, "\n", 1);
}

/* the report on node ND written in a look of production Q, in role R */
static void lint_look(Pr *p, const LNode *nd, int q, Role r, const uint8_t *src, SB *out, int *found) {
    uint8_t look = p->tb->prod_look ? p->tb->prod_look[q] : 0;
    if (!look || nd->atom == CETTA_ATOM_ID_NONE) return;
    PT t = {P_ATOM, nd->atom, 0};
    const char *what = NULL;
    bool data_look = look == GSLT_PRES_LOOK_BIT(GSLT_PRES_ROLE_DATA);
    bool call_look = (look & GSLT_PRES_LOOK_BIT(GSLT_PRES_ROLE_RUN)) &&
                     !(look & GSLT_PRES_LOOK_BIT(GSLT_PRES_ROLE_DATA));
    bool list_look = !data_look && !call_look;
    if (data_look && r.role == GSLT_PRES_ROLE_RUN)
        what = " is written as data where its position runs: it is a call";
    else if (list_look && r.role == GSLT_PRES_ROLE_RUN && guard_ok(p, GSLT_PRES_GUARD_CALLABLE_HEAD, t))
        what = " is written as a list where its position runs: it is a call of its first item";
    else if (call_look && r.role == GSLT_PRES_ROLE_DATA)
        what = " is written as a call where its position holds it as data";
    else if (call_look && r.role == GSLT_PRES_ROLE_LIST)
        what = " is written as a call where its position holds a list";
    if (!what) return;
    char *txt = term_universe_atom_to_string(&p->arena, p->u, nd->atom);
    lint_report(out, src, nd->pos, what, txt ? txt : "an expression", txt ? strlen(txt) : 13);
    (*found)++;
}

typedef struct {
    uint32_t node;
    Role r;
} LintWork;

static bool lint_push(LintWork **stack, LintWork *inline_stack, size_t *sp, size_t *cap,
                      uint32_t node, Role r) {
    if (*sp == *cap) {
        size_t nc = (*cap) * 2;
        if (nc <= *cap || nc > SIZE_MAX / sizeof **stack) return false;
        LintWork *grown = *stack == inline_stack
            ? malloc(nc * sizeof *grown)
            : realloc(*stack, nc * sizeof *grown);
        if (!grown) return false;
        if (*stack == inline_stack) memcpy(grown, inline_stack, (*sp) * sizeof *grown);
        *stack = grown;
        *cap = nc;
    }
    (*stack)[(*sp)++] = (LintWork){node, r};
    return true;
}

static void lint_walk(Pr *p, const LintTree *lt, uint32_t root_node, Role root_r,
                      const uint8_t *src, SB *out, int *found) {
    const GSLTPresentationTablesV1 *tb = p->tb;
    LintWork inline_stack[64];
    LintWork *stack = inline_stack;
    size_t sp = 0, cap = sizeof inline_stack / sizeof *inline_stack;
    stack[sp++] = (LintWork){root_node, root_r};
    while (sp) {
        LintWork cur = stack[--sp];
        uint32_t node = cur.node;
        Role r = cur.r;
        /* a list's rest is walked by this loop rather than by pushing, so a
           document of many statements needs no deep stack */
        for (;;) {
            const LNode *nd = &lt->nodes[node];
            if (nd->prod < 0) break;
            int q = nd->prod;
            uint8_t kind = tb->prod_kind[q];
            if (kind == GSLT_PRES_PROD_TOKEN) break;
            if (kind == GSLT_PRES_PROD_LIST_CONS) {
                uint32_t kids[2];
                int nk = 0;
                for (uint32_t k = 0; k < nd->n_kids && nk < 2; k++)
                    if (is_arg_item(tb, q, (int)k)) kids[nk++] = lt->kids[nd->first_kid + k];
                if (nk != 2) break;
                if (!lint_push(&stack, inline_stack, &sp, &cap, kids[1], role_shift(r))) goto done;
                node = kids[0];
                r = item_role(r, 0);
                continue;
            }
            if (kind == GSLT_PRES_PROD_COERCION) {
                /* a coercion (parentheses among them) keeps the role */
                for (uint32_t k = nd->n_kids; k-- > 0;)
                    if (!lint_push(&stack, inline_stack, &sp, &cap, lt->kids[nd->first_kid + k], r)) goto done;
                break;
            }
            lint_look(p, nd, q, r, src, out, found);
            /* the children's roles, as the printer gives them */
            PT env[32];
            uint32_t arg_nodes[32];
            int argk = 0;
            for (int k = 0; k < 32; k++) env[k].kind = P_NONE;
            for (uint32_t k = 0; k < nd->n_kids && argk < 32; k++) {
                if (!is_arg_item(tb, q, (int)k)) continue;
                uint32_t kid_idx = lt->kids[nd->first_kid + k];
                const LNode *kid = &lt->nodes[kid_idx];
                if (kid->atom != CETTA_ATOM_ID_NONE) {
                    env[argk].kind = P_ATOM;
                    env[argk].id = kid->atom;
                    env[argk].off = 0;
                }
                arg_nodes[argk++] = kid_idx;
            }
            for (int k = argk; k-- > 0;) {
                Role sub = child_role(p, q, k, env, r);
                if (!lint_push(&stack, inline_stack, &sp, &cap, arg_nodes[k], sub)) goto done;
            }
            break;
        }
    }
done:
    if (stack != inline_stack) free(stack);
}

int gslt_presentation_v1_check_looks(const GSLTPresentationTablesV1 *tb, GSLTPresentationGroundingKindV1 grounding,
                                     const char *text, size_t len, TermUniverse *universe, char **report,
                                     char *err, size_t errsz) {
    LintTree lt;
    memset(&lt, 0, sizeof lt);
    AtomId *ids = NULL;
    *report = NULL;
    int n = read_ids_internal(tb, grounding, text, len, universe, &ids, NULL, NULL, err, errsz, &lt);
    if (n < 0) {
        free(lt.nodes);
        free(lt.kids);
        return -1;
    }
    Pr p;
    memset(&p, 0, sizeof p);
    p.tb = tb;
    p.u = universe;
    p.err = err;
    p.errsz = errsz;
    arena_init(&p.arena);
    int found = 0;
    SB out = {0};
    sb_put(&out, "", 0);
    if (ground_open(&p.g, grounding, universe) && ground_begin(&p.g)) {
        AtomId bang = ground_word(&p.g, (const uint8_t *)"!", 1u);
        if (collect_doc_sigs(&p, ids, (size_t)n, bang) && lt.n)
            lint_walk(&p, &lt, lt.root, role_plain(GSLT_PRES_ROLE_RUN), (const uint8_t *)text, &out, &found);
    }
    ground_close(&p.g);
    free(p.sigs);
    arena_free(&p.arena);
    free(ids);
    free(lt.nodes);
    free(lt.kids);
    *report = out.s;
    return found;
}
