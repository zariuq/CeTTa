/* tcalc_syntax.c - reads .tcalc programs (the syntax is in tcalc_syntax.h). */

#define _POSIX_C_SOURCE 200809L   /* fmemopen */

#include "tcalc_syntax.h"
#include "tcalc_binder.h"
#include "tcalc_binder_name.h"
#include "../mam/cetta_mam_place_env.h"
#include "../mam/cetta_mam_decimal.h"
#include "tcalc_collection.h"
#include "tcalc_derivation.h"
#include "tcalc_formation.h"
#include "tcalc_closed.h"
#include "tcalc_construct.h"
#include "tcalc_digits.h"
#include "tcalc_memory.h"
#include "tcalc_names.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"
#include "tcalc_scoped.h"
#include "tcalc_solver.h"
#include "tcalc_axes_names.generated.h"
#include "tcalc_lists.generated.h"
#include "../../src/runner.h"
#include "../../src/string_literal.h"

#include <ctype.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

/* ---- Spellings (declared once, in tcalc_axes.data) ----------------------- */

const char *tc_step_name(TcStep s) { return s < TC_STEP_COUNT ? tc_step_spellings[s] : "?"; }
const char *tc_ask_name(TcAsk a) { return a < TC_ASK_COUNT ? tc_ask_spellings[a] : "?"; }
const char *tc_store_name(TcStore s) { return s < TC_STORE_COUNT ? tc_store_spellings[s] : "?"; }
const char *tc_matches_name(TcMatches m) {
    return m < TC_MATCHES_COUNT ? tc_matches_spellings[m] : "?";
}
const char *tc_backend_name(TcBackend b) {
    return b < TC_BACKEND_COUNT ? tc_backend_spellings[b] : "?";
}
const char *tc_observe_name(TcObserve o) {
    return o < TC_OBSERVE_COUNT ? tc_observe_spellings[o] : "?";
}
const char *tc_internal_name(TcInternalPolicy policy) {
    return policy < TC_INTERNAL_COUNT ? tc_internal_spellings[policy] : "?";
}

static bool spelled(const char *word, const char *name, size_t length) {
    return strlen(word) == length && memcmp(word, name, length) == 0;
}

bool tc_step_from_name(const char *name, size_t length, TcStep *out) {
    for (int i = 0; i < TC_STEP_COUNT; i++)
        if (spelled(tc_step_spellings[i], name, length)) { *out = (TcStep)i; return true; }
    return false;
}

bool tc_ask_from_name(const char *name, size_t length, TcAsk *out) {
    for (int i = 0; i < TC_ASK_COUNT; i++)
        if (spelled(tc_ask_spellings[i], name, length)) { *out = (TcAsk)i; return true; }
    return false;
}

bool tc_store_from_name(const char *name, size_t length, TcStore *out) {
    for (int i = 0; i < TC_STORE_COUNT; i++)
        if (spelled(tc_store_spellings[i], name, length)) { *out = (TcStore)i; return true; }
    return false;
}

bool tc_matches_from_name(const char *name, size_t length, TcMatches *out) {
    for (int i = 0; i < TC_MATCHES_COUNT; i++)
        if (spelled(tc_matches_spellings[i], name, length)) { *out = (TcMatches)i; return true; }
    return false;
}

bool tc_backend_from_name(const char *name, size_t length, TcBackend *out) {
    for (int i = 0; i < TC_BACKEND_COUNT; i++)
        if (spelled(tc_backend_spellings[i], name, length)) { *out = (TcBackend)i; return true; }
    return false;
}

bool tc_observe_from_name(const char *name, size_t length, TcObserve *out) {
    for (int i = 0; i < TC_OBSERVE_COUNT; i++)
        if (spelled(tc_observe_spellings[i], name, length)) { *out = (TcObserve)i; return true; }
    return false;
}

bool tc_internal_from_name(const char *name, size_t length, TcInternalPolicy *out) {
    for (int i = 0; i < TC_INTERNAL_COUNT; i++)
        if (spelled(tc_internal_spellings[i], name, length)) { *out = (TcInternalPolicy)i; return true; }
    return false;
}

/* ---- S-expressions ---------------------------------------------------------
 * The text is read once into a tree of forms; a form is a word (symbol,
 * integer, string, variable) or a list of forms. */

typedef enum { F_SYMBOL, F_INTEGER, F_BIG_INTEGER, F_STRING, F_VARIABLE, F_LIST, F_SHARED_TERM } FormKind;

typedef struct {
    FormKind kind;
    size_t line, column;
    size_t begin, end;
    const char *text; size_t length;   /* symbol, variable: its bytes in the text  */
    int64_t value;                     /* integer: the value; string: the offset of
                                          its unescaped bytes in the reader's bytes */
    uint32_t first, count;             /* list: its items in the item table        */
} Form;

/* A term of a text as it is written, and as a value: each set and bag of it in
 * canonical form. Its sort is zero where no text says it. */
typedef struct { tr_term written, value; TcTerm sort; } EntryTerm;

/* A line: its place among the inferences, SIZE_MAX for none, and the number of
 * its names. A step gives a value for each, and behind them the names `outer`
 * as they are. */
typedef struct {
    size_t place;
    uint32_t names, nouter;
    const tr_term *outer;
} OutsideLine;

/* What was read before this text: an entry of a table of terms, false where
 * there is none, the line with a label, and the line that a sequent among the
 * assumptions of a step is. The first `inferences` are declared, and only
 * those have a number in the text. */
typedef struct {
    void *data;
    const TcProgram *program;
    tr_ctx *context;    /* of the entries */
    bool (*entry)(void *data, TcTerm table, uint64_t number, EntryTerm *entry);
    OutsideLine (*line)(void *data, TcTerm label);
    OutsideLine (*hypothesis)(void *data, tr_term sequent);
    size_t inferences;
} TcOutside;

/* A list of forms that becomes a term. `next` is its next item, and its parts
 * so far are the last ones in the array of parts. */
typedef struct {
    const Form *form;
    TcBinderTag operation;          /* TC_BINDER_LAMBDA for an abstraction */
    uint32_t next;
    size_t first;
    uint32_t level, scope_binders;  /* of the scope around it */
    uint32_t receiver_binders;
    bool spelled;
} OpenTerm;

/* The distance to a name counts every abstraction, including those
 * without names. Only named heads can match a spelling. */
typedef struct { uint32_t form, depth; } BoundName;

typedef struct {
    OpenTerm *open; size_t depth, open_cap;
    TcTerm *part; TcSpelling *spelling; size_t parts, part_cap;
    BoundName *binder; uint32_t named, binders, implicit; size_t binder_cap;
    CettaMamPlaceName *name_index;
} TermReading;

static void term_reading_free(TermReading *reading) {
    free(reading->open);
    free(reading->part);
    free(reading->spelling);
    free(reading->binder);
    free(reading->name_index);
}

typedef struct {
    const char *text; size_t length, at, line, column;
    Form *form; size_t forms, form_cap;
    uint32_t *item; size_t items, item_cap;
    char *bytes; size_t bytes_len, bytes_cap;   /* unescaped string contents */
    TermReading reading;
    TcSyntaxError *error;
    TcTerms *terms;
    const Form *binder;
    bool open_collections;
    bool doubles;
    ProgramView value_laws;
    bool compare_rules;
    bool collections;   /* a value is a collection */
    const TcOutside *outside;
    uint64_t work;      /* what the walks for its entries can still cost, for such a text */
    TcTerm digit[2];    /* the declared terms for a single digit, zero and one, or nothing */
} Reader;

/* Records the first error met; later ones follow from it. */
static bool fail(Reader *r, size_t line, size_t column, const char *message) {
    if (r->error->message[0] == 0) {
        r->error->line = line;
        r->error->column = column;
        snprintf(r->error->message, sizeof r->error->message, "%s", message);
    }
    return false;
}

/* Memory ran out: no place in the text is to blame (line 0). */
static bool no_memory(Reader *r) { return fail(r, 0, 0, "out of memory"); }

static int peek(const Reader *r) { return r->at < r->length ? (unsigned char)r->text[r->at] : -1; }

static void advance(Reader *r) {
    if (r->text[r->at] == '\n') { r->line++; r->column = 1; } else r->column++;
    r->at++;
}

static void skip_space(Reader *r) {
    for (int c; (c = peek(r)) != -1;) {
        if (c == ';') { while (peek(r) != -1 && peek(r) != '\n') advance(r); }
        else if (c == ' ' || c == '\t' || c == '\n' || c == '\r') advance(r);
        else return;
    }
}

static bool is_delimiter(int c) {
    return c == -1 || c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '(' || c == ')' ||
           c == ';' || c == '"';
}

static const Form *form_at(const Reader *r, uint32_t i);
static const char *word_text(const Reader *r, const Form *f);
static bool is_word(const Reader *r, const Form *f, const char *word);

/* The rest of a string, its closing quote included. It says what it says in MeTTa: the same escapes, and one that is
 * not known keeps its backslash, so two different texts never become one. */
static bool read_text(Reader *r, size_t line, size_t column, char **bytes, size_t *length, size_t *capacity) {
    for (;;) {
        int c = peek(r);
        if (c == -1) return fail(r, line, column, "this string is never closed");
        if (c != '\\') {
            advance(r);
            if (c == '"') return true;
            if (!tc_push_char(tc_memory_bytes, bytes, length, capacity, (char)c)) return no_memory(r);
            continue;
        }
        uint8_t unit[4];
        size_t written, taken = cetta_string_literal_decode_unit((const uint8_t *)r->text + r->at, r->length - r->at,
                                                                 unit, &written);
        while (taken--) advance(r);
        for (size_t i = 0; i < written; ++i)
            if (!tc_push_char(tc_memory_bytes, bytes, length, capacity, (char)unit[i])) return no_memory(r);
    }
}

enum { SHARED_USED = 1u, SHARED_HAS_NAME = 2u, SHARED_HAS_TEXT = 4u };

typedef struct {
    TcTerm term;
    uint8_t flags;
    uint64_t loose;
} SharedCell;

static bool shared_word(Reader *r, const char **start, size_t *length) {
    skip_space(r);
    int c = peek(r);
    if (is_delimiter(c)) return false;
    size_t begin = r->at;
    while (!is_delimiter(peek(r))) advance(r);
    *start = r->text + begin;
    *length = r->at - begin;
    return true;
}

static bool shared_string(Reader *r, char **buf, size_t *cap, size_t *length) {
    size_t line = r->line, column = r->column;
    if (peek(r) != '"') return false;
    advance(r);
    *length = 0;
    return read_text(r, line, column, buf, length, cap);
}

static bool shared_skip_form(Reader *r) {
    skip_space(r);
    int c = peek(r);
    if (c == -1 || c == ')') return false;
    size_t depth = 0;
    for (;;) {
        skip_space(r);
        c = peek(r);
        if (c == -1) return false;
        if (c == '"') {
            size_t line = r->line, col = r->column;
            advance(r);
            for (;;) {
                int d = peek(r);
                if (d == -1) return fail(r, line, col, "this string is never closed");
                advance(r);
                if (d == '"') break;
                if (d == '\\') {
                    if (peek(r) == -1) return fail(r, line, col, "this string is never closed");
                    advance(r);
                }
            }
            if (!depth) return true;
        } else if (c == '(') {
            advance(r);
            ++depth;
        } else if (c == ')') {
            if (!depth) return false;
            advance(r);
            if (--depth == 0) return true;
        } else {
            while (!is_delimiter(peek(r))) advance(r);
            if (!depth) return true;
        }
    }
}

static bool peek_shared_terms(Reader *r, size_t *terms_line, size_t *terms_col) {
    size_t saved_at = r->at, saved_line = r->line, saved_col = r->column;
    const char *word = NULL;
    size_t len = 0;
    if (!shared_word(r, &word, &len) || !spelled("shared", word, len)) goto restore;
    skip_space(r);
    if (peek(r) != '(') goto restore;
    *terms_line = r->line;
    *terms_col = r->column;
    advance(r);
    if (!shared_word(r, &word, &len) || !spelled("terms", word, len)) goto restore;
    return true;
restore:
    r->at = saved_at;
    r->line = saved_line;
    r->column = saved_col;
    return false;
}

static bool shared_slot(Reader *r, size_t count, uint64_t *slot) {
    const char *tok = NULL;
    size_t len = 0;
    int64_t val = 0;
    if (!shared_word(r, &tok, &len)) return false;
    if (tc_number_kind(tok, len, &val) != TC_INTEGER || val <= 0 || (uint64_t)val > count)
        return false;
    *slot = (uint64_t)val;
    return true;
}

/* In a language with a Double carrier, alternate decimal spellings
 * denote the same finite value. Uninterpreted symbols in raw programs
 * keep their spelling. A streaming receipt and a goal use this reader. */
static TcTerm read_atom(Reader *r, const char *text, size_t length, size_t line, size_t column) {
    if (length && text[0] == '\\' && tc_name_label(text, length)) return tc_symbol(r->terms, text + 1, length - 1);
    if (!r->doubles || !tc_decimal_token(text, length)) return tc_symbol(r->terms, text, length);
    char *copy = malloc(length + 1);
    if (!copy) { no_memory(r); return 0; }
    memcpy(copy, text, length);
    copy[length] = 0;
    double number;
    bool valid = tc_parse_double(copy, length, &number);
    free(copy);
    if (!valid) {
        fail(r, line, column, "expected a finite Double literal");
        return 0;
    }
    return tc_double_literal(r->terms, number);
}

/* Stream (shared (terms ...) ROOT) directly into hash-consed TcTerms so memory
 * scales with the compact slot table rather than a full Form AST of the file. */
static bool read_shared_streaming(Reader *r, size_t form_line, size_t form_col,
                                  size_t terms_line, size_t terms_col, TcTerm *out_claim) {
    SharedCell *cells = NULL;
    size_t count = 0, cap = 0;
    char *sbuf = NULL;
    size_t scap = 0;
    TcTerm local_items[16];
    TcTerm *dyn_items = NULL;
    size_t dyn_cap = 0;
    bool ok = false;

    for (;;) {
        skip_space(r);
        int c = peek(r);
        if (c == -1) { fail(r, terms_line, terms_col, "this list is never closed"); goto done; }
        if (c == ')') { advance(r); break; }
        size_t entry_line = r->line, entry_col = r->column;
        TcTerm term = 0;
        uint64_t loose = 0;
        uint8_t flags = 0;

        if (c == '"') {
            size_t slen = 0;
            if (!shared_string(r, &sbuf, &scap, &slen)) goto done;
            term = tc_string(r->terms, sbuf ? sbuf : "", slen);
            if (!term) { no_memory(r); goto done; }
        } else if (c != '(') {
            const char *tok = NULL;
            size_t len = 0;
            int64_t ival = 0;
            if (!shared_word(r, &tok, &len)) {
                fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                goto done;
            }
            TcKind kind = tc_number_kind(tok, len, &ival);
            if (kind == TC_INTEGER) {
                term = tc_integer(r->terms, ival);
                if (!term) { no_memory(r); goto done; }
            } else if (kind == TC_BIG_INTEGER) {
                term = tc_number(r->terms, tok, len);
                if (!term) { no_memory(r); goto done; }
            } else {
                fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                goto done;
            }
        } else {
            advance(r);
            const char *head = NULL;
            size_t hlen = 0;
            if (!shared_word(r, &head, &hlen)) {
                if (peek(r) == -1) fail(r, entry_line, entry_col, "this list is never closed");
                else fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                goto done;
            }
            if (spelled("name", head, hlen) || spelled("bound", head, hlen) || spelled("lam", head, hlen)) {
                bool is_name = spelled("name", head, hlen);
                bool is_bound = spelled("bound", head, hlen);
                const char *arg = NULL;
                size_t alen = 0;
                int64_t ival = 0;
                if (!shared_word(r, &arg, &alen) || tc_number_kind(arg, alen, &ival) != TC_INTEGER || ival < 0) {
                    if (peek(r) == -1) fail(r, entry_line, entry_col, "this list is never closed");
                    else fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                    goto done;
                }
                skip_space(r);
                if (peek(r) != ')') {
                    if (peek(r) == -1) fail(r, entry_line, entry_col, "this list is never closed");
                    else fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                    goto done;
                }
                advance(r);
                uint64_t idx = (uint64_t)ival;
                if (is_name) {
                    if (idx > UINT32_MAX - 1u) {
                        fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                        goto done;
                    }
                    TcTerm num = tc_integer(r->terms, ival);
                    term = num ? tc_binding_form(r->terms, TC_BINDER_NAME, &num, 1) : 0;
                    if (!term) { no_memory(r); goto done; }
                    flags = SHARED_HAS_NAME;
                } else if (is_bound) {
                    TcTerm num = tc_integer(r->terms, ival);
                    term = num ? tc_binding_form(r->terms, TC_BINDER_INDEX, &num, 1) : 0;
                    if (!term) { no_memory(r); goto done; }
                    loose = idx + 1u;
                } else {
                    if (idx == 0 || idx > count) {
                        fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                        goto done;
                    }
                    SharedCell *body = &cells[idx - 1];
                    body->flags |= SHARED_USED;
                    term = tc_binding_form(r->terms, TC_BINDER_LAMBDA, &body->term, 1);
                    if (!term) { no_memory(r); goto done; }
                    loose = body->loose ? body->loose - 1u : 0u;
                    flags = body->flags & (SHARED_HAS_NAME | SHARED_HAS_TEXT);
                }
            } else if (spelled("app", head, hlen)) {
                skip_space(r);
                size_t slen = 0;
                if (peek(r) != '"') {
                    if (peek(r) == -1) fail(r, entry_line, entry_col, "this list is never closed");
                    else fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                    goto done;
                }
                if (!shared_string(r, &sbuf, &scap, &slen)) goto done;
                if (!slen || memchr(sbuf, 0, slen)) {
                    fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                    goto done;
                }
                bool is_apply = slen == 6 && memcmp(sbuf, "@apply", 6) == 0;
                bool is_tuple = slen == 6 && memcmp(sbuf, "@tuple", 6) == 0;
                bool is_text = slen == 5 && memcmp(sbuf, "@text", 5) == 0;
                bool named = !is_apply && !is_tuple;
                size_t width = named ? 1 : 0;
                TcTerm *items = local_items;
                for (;;) {
                    skip_space(r);
                    int ac = peek(r);
                    if (ac == -1) { fail(r, entry_line, entry_col, "this list is never closed"); goto done; }
                    if (ac == ')') { advance(r); break; }
                    uint64_t slot = 0;
                    if (!shared_slot(r, count, &slot)) {
                        fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                        goto done;
                    }
                    if (width == UINT32_MAX) { no_memory(r); goto done; }
                    if (width >= 16) {
                        if (items == local_items) {
                            size_t need = 32;
                            if (dyn_cap < need) {
                                TcTerm *g = realloc(dyn_items, need * sizeof *g);
                                if (!g) { no_memory(r); goto done; }
                                dyn_items = g;
                                dyn_cap = need;
                            }
                            memcpy(dyn_items, local_items, width * sizeof *dyn_items);
                            items = dyn_items;
                        } else if (width == dyn_cap) {
                            size_t need = dyn_cap * 2;
                            TcTerm *g = realloc(dyn_items, need * sizeof *g);
                            if (!g) { no_memory(r); goto done; }
                            dyn_items = g;
                            dyn_cap = need;
                            items = dyn_items;
                        }
                    }
                    SharedCell *child = &cells[slot - 1];
                    child->flags |= SHARED_USED;
                    items[width++] = child->term;
                    if (child->loose > loose) loose = child->loose;
                    flags |= child->flags & (SHARED_HAS_NAME | SHARED_HAS_TEXT);
                }
                if (is_text) flags |= SHARED_HAS_TEXT;
                if (named && width == 1) {
                    term = read_atom(r, sbuf, slen, entry_line, entry_col);
                } else {
                    if (named) items[0] = tc_symbol(r->terms, sbuf, slen);
                    else if (is_tuple && width) items[0] = tc_tagged_head(r->terms, items[0], (uint32_t)width, 0);
                    if (width && !items[0]) { no_memory(r); goto done; }
                    term = is_apply ? tc_binding_form(r->terms, TC_BINDER_APPLY, items, (uint32_t)width)
                                    : tc_expression(r->terms, items, (uint32_t)width);
                }
                if (!term) { no_memory(r); goto done; }
            } else {
                fail(r, entry_line, entry_col, "invalid term or forward reference in shared derivation");
                goto done;
            }
        }

        if (count == cap) {
            size_t next = cap ? cap * 2 : 1024;
            if (next < count || next > SIZE_MAX / sizeof *cells) { no_memory(r); goto done; }
            SharedCell *grown = realloc(cells, next * sizeof *cells);
            if (!grown) { no_memory(r); goto done; }
            cells = grown;
            cap = next;
        }
        cells[count++] = (SharedCell){.term = term, .loose = loose, .flags = flags};
    }

    skip_space(r);
    if (peek(r) == -1) { fail(r, form_line, form_col, "this list is never closed"); goto done; }
    if (peek(r) == ')') { fail(r, form_line, form_col, "expected (shared (terms ...) ROOT)"); goto done; }
    uint64_t root_slot = 0;
    bool root_ok = false;
    if (peek(r) == '(' || peek(r) == '"') {
        if (!shared_skip_form(r)) {
            if (!r->error->message[0]) fail(r, form_line, form_col, "this list is never closed");
            goto done;
        }
    } else {
        const char *rtok = NULL;
        size_t rlen = 0;
        int64_t rval = 0;
        if (shared_word(r, &rtok, &rlen) && tc_number_kind(rtok, rlen, &rval) == TC_INTEGER &&
            rval > 0 && (uint64_t)rval <= count) {
            root_slot = (uint64_t)rval;
            root_ok = true;
        }
    }
    skip_space(r);
    if (peek(r) == -1) { fail(r, form_line, form_col, "this list is never closed"); goto done; }
    if (peek(r) != ')') { fail(r, form_line, form_col, "expected (shared (terms ...) ROOT)"); goto done; }
    advance(r);

    if (!root_ok) {
        fail(r, form_line, form_col, "a shared proof needs one closed root");
        goto done;
    }
    SharedCell *root = &cells[root_slot - 1];
    root->flags |= SHARED_USED;
    if (root->loose != 0 || (root->flags & (SHARED_HAS_NAME | SHARED_HAS_TEXT))) {
        fail(r, form_line, form_col, "a shared proof needs one closed root");
        goto done;
    }
    for (size_t i = 0; i < count; ++i) {
        if (!(cells[i].flags & SHARED_USED)) {
            fail(r, terms_line, terms_col, "unused term in shared derivation");
            goto done;
        }
    }
    *out_claim = root->term;
    ok = true;
done:
    free(dyn_items);
    free(sbuf);
    free(cells);
    return ok;
}

static bool child_allows_shared(const Reader *r, uint32_t head_id, size_t child_index) {
    const Form *head = form_at(r, head_id);
    if (is_word(r, head, "check-proof")) return child_index == 1;
    if (is_word(r, head, "read-proof")) return child_index == 1 || child_index == 5;
    if (is_word(r, head, "prove")) return child_index == 5;
    if (is_word(r, head, "compatible")) return child_index == 1;
    if (is_word(r, head, "under")) return child_index == 2;
    return false;
}

static bool push_form(Reader *r, Form f, uint32_t *out) {
    if (r->forms == r->form_cap) {
        size_t cap = r->form_cap ? r->form_cap * 2 : 64;
        Form *grown = realloc(r->form, cap * sizeof *grown);
        if (!grown) return no_memory(r);
        r->form = grown;
        r->form_cap = cap;
    }
    f.end = r->at;
    *out = (uint32_t)r->forms;
    r->form[r->forms++] = f;
    return true;
}

/* A string, a symbol, a variable or a number. */
static bool read_word(Reader *r, Form *f) {
    if (peek(r) == '"') {
        advance(r);
        size_t start = r->bytes_len;
        if (!read_text(r, f->line, f->column, &r->bytes, &r->bytes_len, &r->bytes_cap)) return false;
        f->kind = F_STRING;
        f->value = (int64_t)start;
        f->length = r->bytes_len - start;
        return true;
    }
    size_t start = r->at;
    while (!is_delimiter(peek(r))) advance(r);
    f->text = r->text + start;
    f->length = r->at - start;
    f->kind = f->text[0] == '$' ? F_VARIABLE : F_SYMBOL;
    if (f->kind == F_SYMBOL) {
        TcKind kind = tc_number_kind(f->text, f->length, &f->value);
        if (kind == TC_INTEGER) f->kind = F_INTEGER;
        if (kind == TC_BIG_INTEGER) f->kind = F_BIG_INTEGER;
    }
    return true;
}

/* A list whose end was not read yet. Its items are those of the array of
 * items that wait from `first` on. */
typedef struct { Form form; size_t first; bool allow_shared; } OpenList;

/* Reads one form at the current position; its index in *out. */
static bool read_form(Reader *r, uint32_t *out, bool allow_shared) {
    OpenList *open = NULL;
    uint32_t *waiting = NULL;
    size_t depth = 0, open_cap = 0, count = 0, capacity = 0;
    bool ok;
    do {
        skip_space(r);
        const OpenList *list = depth ? &open[depth - 1] : NULL;
        Form f = {.line = r->line, .column = r->column, .begin = r->at};
        int c = peek(r);
        if (c == -1) {
            ok = list ? fail(r, list->form.line, list->form.column, "this list is never closed") :
                        fail(r, f.line, f.column, "a form was expected, the text ended");
        } else if (c == ')' && !list) {
            ok = fail(r, f.line, f.column, "a closing parenthesis with nothing open");
        } else if (c == ')') {
            advance(r);
            f = list->form;
            f.kind = F_LIST;
            f.first = (uint32_t)r->items;
            f.count = (uint32_t)(count - list->first);
            ok = true;
            for (size_t i = list->first; ok && i < count; ++i)
                ok = tc_push_u32(tc_memory_bytes, &r->item, &r->items, &r->item_cap, waiting[i]) || no_memory(r);
            count = list->first;
            --depth;
        } else if (c != '(') {
            ok = read_word(r, &f);
        } else {
            advance(r);
            size_t line = 0, column = 0;
            size_t before = list ? count - list->first : 0;
            bool allow = !list ? allow_shared :
                         list->allow_shared && before && child_allows_shared(r, waiting[list->first], before);
            if (allow && r->terms && peek_shared_terms(r, &line, &column)) {
                TcTerm claim = 0;
                ok = read_shared_streaming(r, f.line, f.column, line, column, &claim);
                f.kind = F_SHARED_TERM;
                f.value = (int64_t)claim;
            } else {
                if (depth == open_cap) {
                    size_t cap = open_cap ? 2 * open_cap : 16;
                    OpenList *grown = realloc(open, cap * sizeof *grown);
                    if (!grown) { ok = no_memory(r); break; }
                    open = grown;
                    open_cap = cap;
                }
                open[depth++] = (OpenList){.form = f, .first = count, .allow_shared = allow};
                ok = true;
                continue;
            }
        }
        ok = ok && push_form(r, f, out) &&
             (!depth || tc_push_u32(tc_memory_bytes, &waiting, &count, &capacity, *out) || no_memory(r));
    } while (ok && depth);
    free(open);
    free(waiting);
    return ok;
}

static const Form *form_at(const Reader *r, uint32_t i) { return &r->form[i]; }
static const Form *item_of(const Reader *r, const Form *list, uint32_t i) {
    return &r->form[r->item[list->first + i]];
}

static const char *word_text(const Reader *r, const Form *f) {
    return f->kind == F_STRING ? r->bytes + f->value : f->text;
}

static bool is_word(const Reader *r, const Form *f, const char *word) {
    return f->kind == F_SYMBOL && spelled(word, word_text(r, f), f->length);
}

/* ---- Forms to terms ------------------------------------------------------- */

typedef struct LexicalBinding {
    const struct LexicalBinding *outer;
    const Form *name;
    uint32_t slot;
    bool member;
} LexicalBinding;

typedef struct {
    const char **name; size_t *length; uint32_t count, cap;   /* variable names */
    const LexicalBinding *lexical;
    const Form *rule;
    bool names_read;
    uint32_t level, *levels, declared;
    uint32_t *parents;
    size_t parent_capacity;
    bool judgment, receipt_names, receipt_binders, parameter_sort;
    bool judgment_value, rearranged;   /* judgment terms: put in canonical form, and some collection was not */
    bool witness;
    uint32_t scope_binders;
    TcSpelling spelling;
} Scope;

/* A local shared across fresh scopes can mention only names visible
 * at their deepest common ancestor. Every parent precedes its child. */
static uint32_t shared_scope(const Scope *scope, uint32_t a, uint32_t b) {
    while (a != b) {
        if (a > b) a = scope->parents[a - 1];
        else b = scope->parents[b - 1];
    }
    return a;
}

static uint32_t scope_index(Scope *s, const char *name, size_t length) {
    bool anonymous = s->judgment && length >= 2 && name[0] == '$' && name[1] == '_';
    for (uint32_t i = 0; i < (anonymous ? s->declared : s->count); i++)
        if (s->length[i] == length && memcmp(s->name[i], name, length) == 0) {
            if (s->judgment) s->levels[i] = shared_scope(s, s->level, s->levels[i]);
            return i;
        }
    if (s->count == s->cap) {
        uint32_t cap = s->cap ? s->cap * 2 : 8;
        const char **n = realloc(s->name, cap * sizeof *n);
        if (!n) return UINT32_MAX;
        s->name = n;
        size_t *l = realloc(s->length, cap * sizeof *l);
        if (!l) return UINT32_MAX;
        s->length = l;
        if (s->judgment) {
            uint32_t *levels = realloc(s->levels, cap * sizeof(*levels));
            if (!levels) return UINT32_MAX;
            s->levels = levels;
        }
        s->cap = cap;
    }
    s->name[s->count] = name;
    s->length[s->count] = length;
    if (s->judgment) s->levels[s->count] = s->level;
    return s->count++;
}

static void scope_free(Scope *s) { free(s->name); free(s->length); free(s->levels); free(s->parents); }

static const LexicalBinding *lexical_binding(const Scope *scope, const Form *term) {
    if (term->kind != F_VARIABLE) return NULL;
    for (const LexicalBinding *f = scope->lexical; f; f = f->outer)
        if (f->name->length == term->length && !memcmp(f->name->text, term->text, term->length)) return f;
    return NULL;
}

static TcTerm bound_term(TcTerms *terms, uint64_t index) {
    TcTerm number = tc_integer(terms, (int64_t)index);
    return number ? tc_binding_form(terms, TC_BINDER_INDEX, &number, 1) : 0;
}

/* A collection of canonical members in its own canonical form. One that has
 * an unknown, a name or a bound index is put in form again where it is
 * instantiated, even in a rule with no logic variables. */
static TcTerm collection_value(Reader *r, TcTerms *t, const Form *f, TcTerm value, TcSpelling *spelling) {
    bool changes = tc_collection_has_form(t, &r->value_laws, value);
    if (changes && (!tc_ground(t, value) || tc_has_binding(t, value))) r->open_collections = true;
    if (!changes || !tc_ground(t, value)) return value;
    uint64_t remaining = UINT64_MAX;
    TcDecision status = tc_normalize_presented(t, value, false, &r->value_laws, &value, spelling, &remaining);
    if (status == TC_DECIDED_ADMITTED) return value;
    if (status == TC_DECIDED_NO_MEMORY) no_memory(r);
    else fail(r, f->line, f->column, "invalid collection value in judgment");
    return 0;
}

/* (of TABLE NUMBER) */
static bool outside_entry(Reader *r, const Form *f, EntryTerm *entry) {
    const Form *table = f->count == 3 ? item_of(r, f, 1) : NULL;
    const Form *number = table ? item_of(r, f, 2) : NULL;
    if (table && table->kind == F_SYMBOL && number->kind == F_INTEGER && number->value >= 0) {
        TcTerm name = tc_symbol(r->terms, table->text, table->length);
        if (name && r->outside->entry(r->outside->data, name, (uint64_t)number->value, entry))
            return entry->value || fail(r, f->line, f->column, "this entry was released");
    }
    return fail(r, f->line, f->column, "expected (of TABLE NUMBER) for an entry that was read before");
}

/* The entry in a term. It can stand under any binder, which must not bind an
 * index of it. */
static TcTerm outside_term(Reader *r, TcTerms *t, const Form *f, Scope *scope) {
    EntryTerm entry;
    if (!outside_entry(r, f, &entry)) return 0;
    TcTerm term = tr_term_written(r->outside->context, scope->judgment_value ? entry.value : entry.written);
    scope->rearranged |= entry.value != entry.written;
    if (term && tc_locally_closed(t, term) != TC_DECIDED_ADMITTED && !tc_indices_within(t, term, 0)) {
        fail(r, f->line, f->column, "a term here has no loose index");
        return 0;
    }
    return term;
}

static uint64_t spelling_key(const Form *word, size_t length) {
    uint64_t h = UINT64_C(14695981039346656037);
    for (size_t i = 0; i < length; ++i) h = (h ^ (unsigned char)word->text[i]) * UINT64_C(1099511628211);
    return h;
}

/* A receiver binds the complete variable token. Only a written
 * lambda has a dot to strip. A hash selects candidates, never a name. */
static size_t binding_length(const Form *head) {
    return head->length - (head->kind != F_VARIABLE);
}

static void index_spelling(const Reader *r, uint32_t row) {
    const TermReading *reading = &r->reading;
    const Form *head = form_at(r, reading->binder[row - 1].form);
    cetta_mam_place_name_push(reading->name_index, (uint32_t)reading->binder_cap, row,
                              spelling_key(head, binding_length(head)));
}

static bool bound_spelling(const Reader *r, const Form *f, uint32_t *position) {
    const TermReading *around = &r->reading;
    if (!around->named) return false;
    const CettaMamPlaceName *index = around->name_index;
    uint32_t i = index ? cetta_mam_place_name_head(index, (uint32_t)around->binder_cap,
                                                  spelling_key(f, f->length)) : around->named;
    for (; i; i = index ? index[i - 1].previous : i - 1) {
        BoundName at = around->binder[i - 1];
        const Form *b = form_at(r, at.form);
        if (b->kind == f->kind && binding_length(b) == f->length &&
            !memcmp(b->text, f->text, f->length)) {
            if (position) *position = around->binders - at.depth;
            return true;
        }
    }
    return false;
}

/* A form without parts. A lexical binder contributes one de Bruijn position.
 * Rule variables still name unknowns in the enclosing frame, even when used
 * below that binder. */
static TcTerm single_term(Reader *r, TcTerms *t, const Form *f, Scope *scope, bool in_rule) {
    const TermReading *around = &r->reading;
    switch (f->kind) {
    case F_SYMBOL: {
        uint32_t position;
        if (bound_spelling(r, f, &position)) return bound_term(t, position);
        bool nominal = scope->receipt_names && f->text[0] == '@';
        if (f->length > 1 && (f->text[0] == '^' || nominal) && isdigit((unsigned char)f->text[1])) {
            /* A binder may have redundant leading zeroes, including
             * more than one word of them. Preserve the final digit. */
            size_t start = 1;
            while (start < f->length - 1 && f->text[start] == '0') ++start;
            uint64_t number;
            if (f->length - start > 10u ||
                !cetta_mam_decimal19(f->text + start, f->length - start, &number) ||
                number > UINT32_MAX) {
                fail(r, f->line, f->column, nominal ? "invalid scoped name" : "invalid bound variable index");
                return 0;
            }
            if (nominal) {
                TcTerm value = tc_integer(t, (int64_t)number);
                return value ? tc_binding_form(t, TC_BINDER_NAME, &value, 1) : 0;
            }
            /* Numeric indices count the binders written in the text.
             * Implicit receiver binders shift them without capturing. */
            for (uint32_t i = around->named, left = around->implicit; i && left; ) {
                BoundName at = around->binder[--i];
                if (around->binders - at.depth > number) break;
                if (form_at(r, at.form)->kind == F_VARIABLE) {
                    --left;
                    ++number;
                }
            }
            if (number >= around->binders) {
                fail(r, f->line, f->column, "bound variable is outside its binder");
                return 0;
            }
            return bound_term(t, number);
        }
        return read_atom(r, f->text, f->length, f->line, f->column);
    }
    case F_INTEGER:  return tc_integer(t, f->value);
    case F_BIG_INTEGER: return tc_number(t, f->text, f->length);
    case F_STRING:   return tc_string(t, word_text(r, f), f->length);
    case F_VARIABLE: {
        if (around->depth > TC_RULE_DEPTH) {
            fail(r, f->line, f->column, "a variable stands at most 4096 lists deep in a term");
            return 0;
        }
        uint32_t bound;
        if (bound_spelling(r, f, &bound)) return bound_term(t, bound);
        if (scope->parameter_sort) {
            for (uint32_t i = 0; i < scope->declared; ++i)
                if (scope->length[i] == f->length && !memcmp(scope->name[i], f->text, f->length))
                    return bound_term(t, (uint64_t)around->binders + scope->declared - 1 - i);
            fail(r, f->line, f->column, "a parameter sort may mention only earlier parameters");
            return 0;
        }
        const LexicalBinding *binding = lexical_binding(scope, f);
        if (binding) {
            if (binding->member) return tc_local(t, binding->slot);
            TcTerm slot = tc_integer(t, binding->slot);
            return slot ? tc_binding_form(t, TC_BINDER_BUILD_FRESH, &slot, 1) : 0;
        }
        uint32_t i = scope_index(scope, f->text, f->length);
        if (i == UINT32_MAX) { t->failed = true; return 0; }
        return in_rule ? tc_local(t, i) : tc_unknown(t, i);
    }
    case F_SHARED_TERM:
        /* read_shared_streaming already checked scope and reachability.
         * A witness inside a wrapped claim lives in the same term arena. */
        if (scope->witness && !in_rule && !around->binders && t == r->terms) return (TcTerm)f->value;
        fail(r, f->line, f->column, "expected a closed shared proof or witness");
        return 0;
    case F_LIST: break;
    }
    return 0;
}

static bool push_part(Reader *r, TcTerm term, TcSpelling spelling) {
    TermReading *reading = &r->reading;
    if (reading->parts == reading->part_cap) {
        size_t cap = reading->part_cap ? 2 * reading->part_cap : 64;
        TcTerm *part = realloc(reading->part, cap * sizeof *part);
        if (part) reading->part = part;
        TcSpelling *labels = part ? realloc(reading->spelling, cap * sizeof *labels) : NULL;
        if (!labels) return no_memory(r);
        reading->spelling = labels;
        reading->part_cap = cap;
    }
    reading->part[reading->parts] = term;
    reading->spelling[reading->parts++] = spelling;
    return true;
}

/* The head of an abstraction, NULL for another list. */
static const Form *abstraction_head(const Reader *r, const Form *f, const Scope *scope, bool *named) {
    const Form *head = f->count ? item_of(r, f, 0) : NULL;
    if (!head || head->kind != F_SYMBOL) return NULL;
    *named = tr_binder_head(head->text, head->length);
    bool native = ((scope->receipt_binders || scope->scope_binders) && is_word(r, head, "lam")) ||
        (r->binder && head->length == r->binder->length && !memcmp(head->text, r->binder->text, head->length));
    return *named || native ? head : NULL;
}

/* A short receiver binds its own $-names. Scan its clauses as a
 * single lexical unit, so a name in an early make can be supplied by
 * a later take. Inner receivers introduce only names left over after
 * the surrounding scope. Ordinary state variables stay outside. */
static bool short_receiver(const Reader *r, const Form *f) {
    if (f->kind != F_LIST || f->count < 2) return false;
    const Form *head = item_of(r, f, 0);
    if (!is_word(r, head, "await") && !is_word(r, head, "whenever")) return false;
    for (uint32_t i = 1; i < f->count; ++i) {
        const Form *part = item_of(r, f, i);
        if (part->kind != F_LIST || !part->count) return false;
        const Form *op = item_of(r, part, 0);
        if (!is_word(r, op, "take") && !is_word(r, op, "read") && !is_word(r, op, "make") &&
            !is_word(r, op, "tell") && !is_word(r, op, "check") && !is_word(r, op, "absent") &&
            !is_word(r, op, "any") && !is_word(r, op, "fresh") &&
            !is_word(r, op, "query") && !is_word(r, op, "count") && !is_word(r, op, "collect")) return false;
    }
    return true;
}

static bool push_binder(Reader *r, const Form *name) {
    TermReading *reading = &r->reading;
    if (reading->binders == UINT32_MAX) return no_memory(r);
    if (name && reading->named == reading->binder_cap) {
        size_t cap = reading->binder_cap ? 2 * reading->binder_cap : 16;
        if (cap <= reading->binder_cap || cap > SIZE_MAX / sizeof *reading->binder) return no_memory(r);
        BoundName *grown = realloc(reading->binder, cap * sizeof *grown);
        if (!grown) return no_memory(r);
        reading->binder = grown;
        reading->binder_cap = cap;
        /* The first few names fit a short scan. Index deeper scopes
         * on growth, retaining the scan on allocation failure. */
        free(reading->name_index);
        reading->name_index = reading->named && cap <= UINT32_MAX ?
            calloc(cap, sizeof *reading->name_index) : NULL;
        if (reading->name_index)
            for (uint32_t i = 1; i <= reading->named; ++i) index_spelling(r, i);
    }
    ++reading->binders;
    if (name) {
        reading->binder[reading->named++] = (BoundName){(uint32_t)(name - r->form), reading->binders};
        if (reading->name_index) index_spelling(r, reading->named);
    }
    if (name && name->kind == F_VARIABLE) ++reading->implicit;
    return true;
}

/* Return the local name before opening its row for reuse. An anonymous
 * abstraction contributes to the depth without taking an index row. */
static const Form *pop_binder(Reader *r) {
    TermReading *reading = &r->reading;
    const Form *name = NULL;
    if (reading->named && reading->binder[reading->named - 1].depth == reading->binders) {
        name = form_at(r, reading->binder[reading->named - 1].form);
        if (reading->name_index)
            cetta_mam_place_name_pop(reading->name_index, (uint32_t)reading->binder_cap,
                                      reading->named, spelling_key(name, binding_length(name)));
        if (name->kind == F_VARIABLE) --reading->implicit;
        --reading->named;
    }
    --reading->binders;
    return name;
}

static bool receiver_names(Reader *r, const Form *root, Scope *scope, bool outer, bool in_rule) {
    uint32_t *todo = NULL;
    size_t items = 0, cap = 0;
    const Form *at = root;
    bool ok = true;
    for (;;) {
        if (at->kind == F_LIST && (at == root || !short_receiver(r, at))) {
            for (uint32_t i = at->count; i; --i) {
                if (!tc_push_u32(tc_memory_bytes, &todo, &items, &cap, r->item[at->first + i - 1])) {
                    ok = no_memory(r);
                    break;
                }
            }
        } else if (at->kind == F_VARIABLE) {
            if (outer) {
                if (scope_index(scope, at->text, at->length) == UINT32_MAX) ok = no_memory(r);
            } else if (!bound_spelling(r, at, NULL)) {
                bool inherited = false;
                for (uint32_t i = 0; (scope->rule || in_rule) && i < scope->count; ++i)
                    if (scope->length[i] == at->length && !memcmp(scope->name[i], at->text, at->length)) {
                        inherited = true;
                        break;
                    }
                if (!inherited) ok = push_binder(r, at);
            }
        }
        if (!ok || !items) break;
        at = form_at(r, todo[--items]);
    }
    free(todo);
    return ok;
}

static TcTerm close_receiver(Reader *r, TcTerms *t, Scope *scope, uint32_t slots,
                             TcTerm *items, const TcSpelling *labels, uint32_t n) {
    TcTerm head = items[0];
    items[0] = tc_symbol(t, "clauses", 7);
    TcTerm body = items[0] ? tc_expression(t, items, n) : 0;
    TcSpelling style = body && labels ? tc_spell(t, body, NULL, 0, labels, n) : 0;
    for (uint32_t i = 0; body && i < slots; ++i) {
        const Form *param = pop_binder(r);
        body = tc_binding_form(t, TC_BINDER_LAMBDA, &body, 1);
        if (!body) return 0;
        size_t len = param->length;
        char *label = malloc(len);
        if (!label) { no_memory(r); return 0; }
        memcpy(label, param->text + 1, len - 1);
        label[len - 1] = '.';
        TcSpelling children[] = {0, style};
        bool valid = tr_binder_head(label, len);
        style = tc_spell(t, body, valid ? label : NULL, valid ? len : 0, children, 2);
        free(label);
    }
    if (!body) return 0;
    TcTerm pair[] = {head, body};
    TcTerm result = tc_expression(t, pair, 2);
    TcSpelling children[] = {0, style};
    if (result) scope->spelling = tc_spell(t, result, NULL, 0, children, 2);
    return t->failed ? 0 : result;
}

/* An operation of a binder has its name before its parts, where their
 * spellings are counted. */
static bool open_term(Reader *r, const Form *f, Scope *scope, bool in_rule) {
    TermReading *reading = &r->reading;
    OpenTerm list = {.form = f, .operation = TC_SYNTAX, .first = reading->parts, .level = scope->level,
                     .scope_binders = scope->scope_binders};
    bool named = false;
    const Form *head = f->count ? item_of(r, f, 0) : NULL, *binder = abstraction_head(r, f, scope, &named);
    if (!named && head && head->kind == F_SYMBOL && head->length && head->text[head->length - 1] == '.')
        return fail(r, head->line, head->column, "invalid binder label before dot");
    if (binder) {
        if (f->count != 2 || reading->binders == UINT32_MAX) return fail(r, f->line, f->column, "a binder expects one body");
        if (!push_binder(r, named ? head : NULL)) return false;
        list.operation = TC_BINDER_LAMBDA;
        list.next = 1;
    } else if (!scope->judgment && !scope->receipt_names &&
               short_receiver(r, f) && !bound_spelling(r, head, NULL)) {
        if (scope->rule && !scope->names_read) {
            if (!receiver_names(r, scope->rule, scope, true, in_rule)) return false;
            scope->names_read = true;
        }
        uint32_t before = reading->binders;
        if (!receiver_names(r, f, scope, false, in_rule)) return false;
        list.receiver_binders = reading->binders - before;
    } else if (head && scope->judgment && head->kind == F_VARIABLE) {
        list.operation = TC_BINDER_APPLY;
    } else if (head && f->count == 2 && (is_word(r, head, "@") || is_word(r, head, "*")) &&
               !bound_spelling(r, head, NULL)) {
        list.operation = is_word(r, head, "@") ? TC_BINDER_QUOTE : TC_BINDER_DROP;
        list.next = 1;
    } else if (head && !scope->judgment && !scope->receipt_names &&
               is_word(r, head, "@tuple") && !bound_spelling(r, head, NULL)) {
        /* In a field store @tuple quotes an ordinary head. The judgment
         * reader keeps its tuple marker until operator interpretation,
         * so (@tuple f x) and ((f) x) both differ from (f x). */
        list.next = 1;
    } else if (head && is_word(r, head, "@apply")) {
        if (f->count < 2) return fail(r, f->line, f->column, "@apply expects a function");
        list.operation = TC_BINDER_APPLY;
        list.next = 1;
    } else if (head && is_word(r, head, "@text")) {
        if (!in_rule || !reading->binders || f->count != 2 || item_of(r, f, 1)->kind != F_VARIABLE)
            return fail(r, f->line, f->column, "@text expects a transform variable under a binder");
        list.operation = TC_BINDER_TEXT;
        list.next = 1;
    }
    if (reading->depth == reading->open_cap) {
        size_t cap = reading->open_cap ? 2 * reading->open_cap : 16;
        OpenTerm *grown = realloc(reading->open, cap * sizeof *grown);
        if (!grown) return no_memory(r);
        reading->open = grown;
        reading->open_cap = cap;
    }
    reading->open[reading->depth++] = list;
    return list.operation == TC_SYNTAX || push_part(r, 0, 0);
}

/* The next item of the innermost list, in the scope that it has there. */
static const Form *next_part(const Reader *r, OpenTerm *list, Scope *scope) {
    const Form *f = list->form;
    uint32_t i = list->next++;
    scope->scope_binders = 0;
    if (list->operation == TC_BINDER_LAMBDA) {
        if (list->scope_binders) scope->scope_binders = list->scope_binders - 1;
    } else if (list->operation == TC_BINDER_APPLY && r->reading.parts == list->first + 1 && scope->lexical) {
        for (uint32_t j = list->next; j < f->count; ++j) {
            const LexicalBinding *parameter = lexical_binding(scope, item_of(r, f, j));
            if (parameter && !parameter->member)
                scope->level = shared_scope(scope, scope->level, scope->parents[parameter->slot]);
        }
    } else if (scope->witness && i == 2 && f->count == 3 && is_word(r, item_of(r, f, 0), "scope")) {
        /* The proof printer closes private names with one lam per
         * sort. Read those exact binders even if the program uses
         * named notation. A constructor named lam remains data. */
        const Form *sorts = item_of(r, f, 1);
        if (sorts->kind == F_LIST && sorts->count && is_word(r, item_of(r, sorts, 0), "sorts"))
            scope->scope_binders = sorts->count - 1;
    }
    return item_of(r, f, i);
}

/* The term of the innermost list, whose parts are all read. */
static TcTerm close_term(Reader *r, TcTerms *t, Scope *scope) {
    TermReading *reading = &r->reading;
    const OpenTerm list = reading->open[--reading->depth];
    const Form *f = list.form;
    bool syntax = list.operation == TC_SYNTAX;
    TcTerm *items = reading->part + list.first + !syntax;
    uint32_t count = (uint32_t)(reading->parts - list.first - !syntax);
    const TcSpelling *labels = list.spelled ? reading->spelling + list.first : NULL;
    reading->parts = list.first;
    if (list.receiver_binders)
        return close_receiver(r, t, scope, list.receiver_binders, items, labels, count);
    TcTerm out;
    if (list.operation == TC_BINDER_LAMBDA) {
        const Form *head = item_of(r, f, 0);
        pop_binder(r);
        out = tc_binding_form(t, TC_BINDER_LAMBDA, items, count);
        scope->spelling = tc_spell(t, out, head->text, head->length, reading->spelling + list.first, 2);
        return t->failed ? 0 : out;
    }
    /* Decide the form in the reader, before substitution. In an
     * ordinary pair the head is a field, even when its value is
     * spelled like one of the forms. */
    if (syntax && count == 2 && f->count == 2 && tc_kind(t, items[0]) == TC_SYMBOL) {
        const Form *h = item_of(r, f, 0);
        if (h->kind == F_SYMBOL && h->length > 1 && tc_escape_form(h->text, h->length)) {
            items[0] = tc_symbol(t, h->text + 1, h->length - 1);
            if (!items[0]) return 0;
        }
    }
    if (syntax && count && tc_kind(t, items[0]) == TC_EXPRESSION && !(items[0] = tc_tagged_head(t, items[0], count, 0)))
        return 0;
    out = syntax ? tc_expression(t, items, count) : tc_binding_form(t, list.operation, items, count);
    if (tc_inverse_tag(list.operation) && tc_binder_tag(t, items[0]) == tc_inverse_tag(list.operation))
        scope->spelling = labels ? tc_spell_child(t, labels[1], 1) : 0;
    else
        scope->spelling = labels ? tc_spell(t, out, NULL, 0, labels, count + !syntax) : 0;
    if (scope->judgment_value && syntax && count && !t->failed) {
        TcTerm value = collection_value(r, t, f, out, &scope->spelling);
        scope->rearranged |= value != out;
        out = value;
    }
    return t->failed ? 0 : out;
}

/* A term that was read becomes a part of the innermost list. */
static bool add_part(Reader *r, Scope *scope, TcTerm term) {
    OpenTerm *list = &r->reading.open[r->reading.depth - 1];
    scope->level = list->level;
    scope->scope_binders = list->scope_binders;
    list->spelled |= scope->spelling != 0;
    return push_part(r, term, scope->spelling);
}

static TcTerm term_of(Reader *r, TcTerms *t, const Form *f, Scope *scope, bool in_rule) {
    TermReading *reading = &r->reading;
    const uint32_t level = scope->level, scope_binders = scope->scope_binders;
    TcTerm term = 0;
    bool ok;
    for (;;) {
        scope->spelling = 0;
        if (f->kind == F_LIST && !(r->outside && f->count && is_word(r, item_of(r, f, 0), "of"))) ok = open_term(r, f, scope, in_rule);
        else {
            term = f->kind == F_LIST ? outside_term(r, t, f, scope) : single_term(r, t, f, scope, in_rule);
            ok = term && (!reading->depth || add_part(r, scope, term));
        }
        while (ok && reading->depth && reading->open[reading->depth - 1].next == reading->open[reading->depth - 1].form->count) {
            term = close_term(r, t, scope);
            ok = term && (!reading->depth || add_part(r, scope, term));
        }
        if (!ok || !reading->depth) break;
        f = next_part(r, &reading->open[reading->depth - 1], scope);
    }
    if (reading->named && reading->name_index)
        memset(reading->name_index, 0, reading->binder_cap * sizeof *reading->name_index);
    reading->depth = reading->parts = reading->named = reading->binders = reading->implicit = 0;
    scope->level = level;
    scope->scope_binders = scope_binders;
    return ok ? term : 0;
}

/* ---- Rules ----------------------------------------------------------------- */

typedef struct {
    TcTerm *take, *read, *tell, *make;
    size_t takes, take_cap, reads, read_cap, tells, tell_cap, makes, make_cap;
    TcCheck *check; size_t checks, check_cap;
    const Form **check_form;   /* per check: the form it was read from */
} RuleParts;

static void parts_free(RuleParts *p) {
    free(p->take); free(p->read); free(p->tell); free(p->make); free(p->check);
    free(p->check_form);
}

static bool push_check(RuleParts *p, TcCheck c, const Form *form) {
    if (p->checks == p->check_cap) {
        size_t cap = p->check_cap ? p->check_cap * 2 : 4;
        TcCheck *g = realloc(p->check, cap * sizeof *g);
        if (!g) return false;
        p->check = g;
        const Form **f = realloc(p->check_form, cap * sizeof *f);
        if (!f) return false;
        p->check_form = f;
        p->check_cap = cap;
    }
    p->check_form[p->checks] = form;
    p->check[p->checks++] = c;
    return true;
}

/* The two sides of (= A B). */
static bool equation(Reader *r, const Form *f, const Form **a, const Form **b) {
    if (f->kind != F_LIST || f->count != 3 || !is_word(r, item_of(r, f, 0), "="))
        return fail(r, f->line, f->column, "an equation is written (= A B)");
    *a = item_of(r, f, 1);
    *b = item_of(r, f, 2);
    return true;
}

/* A binary check reads two values or a term and its expected sort. */
static bool relation(Reader *r, const Form *f, TcCheckKind *kind, const Form **a, const Form **b) {
    const Form *op = f->kind == F_LIST && f->count == 3 ? item_of(r, f, 0) : NULL;
    if (op && is_word(r, op, "=")) *kind = TC_CHECK_EQUAL;
    else if (op && is_word(r, op, "/=")) *kind = TC_CHECK_DIFFERENT;
    else if (op && is_word(r, op, "<")) *kind = TC_CHECK_LESS;
    else if (op && is_word(r, op, "<=")) *kind = TC_CHECK_LESS_EQUAL;
    else if (op && is_word(r, op, "formed")) *kind = TC_CHECK_FORMED;
    else return fail(r, f->line, f->column, "a check is written (= A B), (/= A B), (< A B), (<= A B) or (formed A SORT)");
    *a = item_of(r, f, 1);
    *b = item_of(r, f, 2);
    return true;
}

#define CLAUSE_FORMS \
    "expected take, read, ports, make, tell, check, fresh, absent, any, count, query or collect"

static bool new_rule_name(Reader *r, const TcProgram *p, const Form *name) {
    const char *text = word_text(r, name);
    if (memchr(text, 0, name->length))
        return fail(r, name->line, name->column, "a transform name has no embedded NUL");
    for (uint32_t k = 0; k < tc_program_rules(p); k++)   /* a region names rules */
        if (spelled(tc_program_rule_name(p, k), text, name->length))
            return fail(r, name->line, name->column, "a transform of this name is already declared");
    return true;
}

static TcTerm closed_term(Reader *r, TcTerms *terms, const Form *form, const char *message);
static bool form_head(const Reader *r, const Form *form, const char *name);

static bool read_rule(Reader *r, TcTerms *t, TcProgram *p, const Form *f, uint32_t name_index) {
    if (f->kind != F_LIST || f->count <= name_index ||
        (item_of(r, f, name_index)->kind != F_SYMBOL && item_of(r, f, name_index)->kind != F_STRING))
        return fail(r, f->line, f->column, name_index ? "a transform is written (transform NAME CLAUSE ...)" :
                    "an entry of transforms is written (NAME CLAUSE ...)");
    const Form *name = item_of(r, f, name_index);
    if (!new_rule_name(r, p, name)) return false;
    Scope scope = {.rule = f};
    RuleParts parts = {0};
    TcSpelling products = 0;
    TcTerm argument_sorts = 0;
    const Form *contract = NULL;
    bool ok = true;
    for (uint32_t i = name_index + 1; ok && i < f->count; i++) {
        const Form *clause = item_of(r, f, i);
        if (clause->kind != F_LIST || clause->count == 0 || item_of(r, clause, 0)->kind != F_SYMBOL) {
            ok = fail(r, clause->line, clause->column, CLAUSE_FORMS);
            break;
        }
        const Form *head = item_of(r, clause, 0);
        TcTerm **list = NULL; size_t *len = NULL, *cap = NULL;
        if (is_word(r, head, "take")) { list = &parts.take; len = &parts.takes; cap = &parts.take_cap; }
        else if (is_word(r, head, "read")) { list = &parts.read; len = &parts.reads; cap = &parts.read_cap; }
        else if (is_word(r, head, "make")) { list = &parts.make; len = &parts.makes; cap = &parts.make_cap; }
        if (list) {
            for (uint32_t k = 1; ok && k < clause->count; k++) {
                TcTerm term = term_of(r, t, item_of(r, clause, k), &scope, true);
                if (term && list == &parts.make && tc_has_binding(t, term))
                    products = tc_spell_cons(t, products, (uint32_t)*len, scope.spelling);
                ok = term && !t->failed && tc_push_u32(tc_memory_bytes, list, len, cap, term);
                if (!ok) no_memory(r);
            }
        } else if (is_word(r, head, "ports")) {
            if (argument_sorts || clause->count != 4 || item_of(r, clause, 1)->kind != F_LIST ||
                !item_of(r, clause, 1)->count || !form_head(r, item_of(r, clause, 2), "in") ||
                !form_head(r, item_of(r, clause, 3), "out")) {
                ok = fail(r, clause->line, clause->column, "expected one (ports (PORT CHILD ...) (in ...) (out ...))");
                break;
            }
            contract = clause;
            argument_sorts = closed_term(r, t, clause, "port positions and sorts must be closed");
            ok = argument_sorts != 0;
        } else if (is_word(r, head, "tell") || is_word(r, head, "check")) {
            bool tell = is_word(r, head, "tell");
            for (uint32_t k = 1; ok && k < clause->count; k++) {
                const Form *a = NULL, *b = NULL;
                TcCheckKind kind = TC_CHECK_EQUAL;
                if (!(ok = tell ? equation(r, item_of(r, clause, k), &a, &b)
                                : relation(r, item_of(r, clause, k), &kind, &a, &b))) break;
                TcTerm ta = term_of(r, t, a, &scope, true), tb = term_of(r, t, b, &scope, true);
                if (tell)
                    ok = ta && tb && tc_push_u32(tc_memory_bytes, &parts.tell, &parts.tells, &parts.tell_cap, ta) &&
                         tc_push_u32(tc_memory_bytes, &parts.tell, &parts.tells, &parts.tell_cap, tb);
                else
                    ok = ta && tb && push_check(&parts, (TcCheck){kind, ta, tb, 0}, item_of(r, clause, k));
                if (!ok) no_memory(r);
            }
        } else if (is_word(r, head, "fresh") || is_word(r, head, "absent") || is_word(r, head, "any") || is_word(r, head, "query") ||
                   is_word(r, head, "count") || is_word(r, head, "collect")) {
            TcTerm region = term_of(r, t, clause, &scope, true);
            if (!region) { ok = false; break; }
            TcCheck check;
            const char *why = tc_region_clause(t, region, &check);
            ok = why ? fail(r, clause->line, clause->column, why) : push_check(&parts, check, clause);
            if (!ok && !why) no_memory(r);
        } else {
            ok = fail(r, clause->line, clause->column, CLAUSE_FORMS);
        }
    }
    if (ok) {
        char *rule_name = malloc(name->length + 1);
        ok = rule_name != NULL;
        if (ok) {
            memcpy(rule_name, word_text(r, name), name->length);
            rule_name[name->length] = 0;
            TcRule rule = {
                .name = rule_name,
                .take = parts.take, .takes = (uint32_t)parts.takes,
                .read = parts.read, .reads = (uint32_t)parts.reads,
                .tell = parts.tell, .tells = (uint32_t)(parts.tells / 2),
                .check = parts.check, .checks = (uint32_t)parts.checks,
                .make = parts.make, .makes = (uint32_t)parts.makes,
                .locals = scope.count, .argument_sorts = argument_sorts,
            };
            uint32_t guard = 0, local = 0;
            const char *why = tc_rule_refusal(t, &rule, &guard, &local);
            if (why && guard != UINT32_MAX) {
                const Form *g = parts.check_form[guard];
                char message[sizeof r->error->message];
                if (local != UINT32_MAX)
                    snprintf(message, sizeof message, "%s: %.*s", why,
                             (int)scope.length[local], scope.name[local]);
                else
                    snprintf(message, sizeof message, "%s", why);
                ok = fail(r, g->line, g->column, message);
            } else if (why) {
                ok = contract && strcmp(why, "out of memory") ?
                    fail(r, contract->line, contract->column, why) : no_memory(r);
            } else {
                ok = tc_program_add_rule(p, &rule);
                if (ok && products) tc_rule_spellings(p, products);
                if (!ok) no_memory(r);
            }
            free(rule_name);
        }
    }
    parts_free(&parts);
    scope_free(&scope);
    return ok;
}

static TcTerm declaration_term(Reader *r, TcTerms *terms, const Form *form);
static TcTerm closed_sort(Reader *r, TcTerms *terms, const Form *form);
static TcCancellation cancellation(const TcTerms *terms, TcTerm expanded, TcTerm variable);

static bool endpoint_sorts(Reader *r, TcTerms *terms, const Form *form, TcTerm annotation,
                           bool step, TcTerm *source, TcTerm *target) {
    if (!tc_decode_endpoint_sorts(terms, annotation, source, target))
        return terms->failed ? no_memory(r) :
            fail(r, form->line, form->column, "endpoint sorts are written (sorts INPUT OUTPUT)");
    return step || *source == *target ||
        fail(r, form->line, form->column, "an equality has one sort for both endpoints");
}

static bool read_endpoint_sorts(Reader *r, TcTerms *terms, const Form *form,
                                bool step, TcTerm *source, TcTerm *target) {
    TcTerm annotation = closed_sort(r, terms, form);
    return annotation && endpoint_sorts(r, terms, form, annotation, step, source, target);
}

static bool read_relation_signature(Reader *r, TcTerms *terms, const Form *form) {
    if (!form_head(r, form, "sorts"))
        return fail(r, form->line, form->column, "expected (sorts SORT ...)");
    for (uint32_t i = 1; i < form->count; ++i)
        if (!closed_sort(r, terms, item_of(r, form, i))) return false;
    return true;
}

/* A relation with its sorts in form. An endpoint (from SORT ...) of a
 * declared step gives its sort first, just like a premise. */
static TcTerm relation_form(TcTerms *terms, TcTerm table) {
    uint32_t width = tc_length(terms, table);
    TcTerm *fields = malloc(width * sizeof(*fields));
    if (!fields) return 0;
    bool step = tc_form_head(terms, table, "relation-step"), ok = true;
    for (uint32_t i = 0; ok && i < width; ++i) {
        TcTerm field = tc_item(terms, table, i);
        fields[i] = i == 2 ? tc_sort_annotation(terms, field) : step && i > 2 ? tc_annotated_form(terms, field) : field;
        ok = fields[i] != 0;
    }
    TcTerm result = ok ? tc_expression(terms, fields, width) : 0;
    free(fields);
    return result;
}

static bool read_relation_definition(Reader *r, TcTerms *terms, TcProgram *program, const Form *form) {
    const Form *name = form->count >= 3 ? item_of(r, form, 1) : NULL;
    if (!name || (name->kind != F_SYMBOL && name->kind != F_STRING))
        return fail(r, form->line, form->column, "a relation interpretation needs a name and a signature");
    const Form *signature = item_of(r, form, 2);
    if (!read_relation_signature(r, terms, signature)) return false;
    Scope scope = {0};
    TcTerm table = term_of(r, terms, form, &scope, false);
    scope_free(&scope);
    if (!table) return no_memory(r);
    if (!tc_ground(terms, table)) return fail(r, form->line, form->column, "a relation interpretation is closed");
    table = relation_form(terms, table);
    if (!table) return no_memory(r);
    TcDecision status = tc_program_add_relation_table(program, table);
    if (status == TC_DECIDED_NO_MEMORY) return no_memory(r);
    return status == TC_DECIDED_ADMITTED ||
        fail(r, form->line, form->column, "conflicting interpretations for this relation and signature");
}

/* Whether a variable stands in a form. No variable is more than TC_RULE_DEPTH lists deep in a term. */
static bool form_mentions(const Reader *r, const Form *form, const char *name, size_t length, uint32_t depth) {
    if (form->kind == F_VARIABLE) return form->length == length && !memcmp(form->text, name, length);
    if (form->kind != F_LIST || depth > TC_RULE_DEPTH) return false;
    for (uint32_t i = 0; i < form->count; ++i)
        if (form_mentions(r, item_of(r, form, i), name, length, depth + 1)) return true;
    return false;
}

/* The variables that are known at a part of a law: those that stand before it, and those of the sort of the place.
 * Where a law is used, the term at the place and its sort are both given. */
typedef struct {
    uint32_t before;
    const Reader *reader;
    const Scope *law;
    const Form *place;   /* NULL without a sort */
} Known;

static bool known_variable(const Known *known, uint64_t variable) {
    return variable < known->before ||
        (known->place && form_mentions(known->reader, known->place, known->law->name[variable],
                                       known->law->length[variable], 0));
}

/* Whether the part itself has no variable that is not known. */
static bool all_known(const Known *known) {
    for (uint32_t i = known->before; i < known->law->count; ++i)
        if (!known_variable(known, i)) return false;
    return true;
}

static bool known_term(TcTerms *terms, TcTerm term, uint64_t depth, const Known *known) {
    if (tc_ground(terms, term)) return tc_indices_within(terms, term, depth);
    TcKind kind = tc_kind(terms, term);
    if (kind == TC_LOCAL) return known_variable(known, tc_index(terms, term));
    if (kind == TC_UNKNOWN) return false;
    uint32_t fields = tc_length(terms, term);
    if (tc_binder_tag(terms, term) == TC_BINDER_LAMBDA) ++depth;
    for (uint32_t i = 0; i < fields; ++i)
        if (!known_term(terms, tc_item(terms, term, i), depth, known)) return false;
    return true;
}

static bool premise_term_in_scope(TcTerms *terms, TcTerm term, uint64_t depth, uint32_t locals) {
    return known_term(terms, term, depth, &(Known){.before = locals});
}

static TcTerm closed_term(Reader *r, TcTerms *terms, const Form *form, const char *message) {
    Scope scope = {0};
    TcTerm value = term_of(r, terms, form, &scope, false);
    scope_free(&scope);
    if (!value) no_memory(r);
    else if (!tc_ground(terms, value) || !premise_term_in_scope(terms, value, 0, 0)) {
        fail(r, form->line, form->column, message);
        return 0;
    }
    return value;
}

/* A finite listing belongs to the interpretation of calls. Its cases
 * can be closed under a telescope, just like a scoped premise. */
static bool read_presentations(Reader *r, TcTerms *terms, const Form *form, TcDeclarations *d) {
    if (d->presentations || form->count < 2 ||
        (!is_word(r, item_of(r, form, 1), "same") && !is_word(r, item_of(r, form, 1), "empty")))
        return fail(r, form->line, form->column, "expected one (presentations same|empty CASE ...) declaration");
    d->presentations = closed_term(r, terms, form, "presentations must be closed over their declared scopes");
    return d->presentations != 0;
}

static bool check_presentations(Reader *r, TcTerms *terms, const ProgramView *program,
                                const Form *form, TcTerm listing) {
    uint64_t remaining = UINT64_MAX;
    for (uint32_t i = 2; i < tc_length(terms, listing); ++i) {
        TcTerm item = tc_item(terms, listing, i), fields = 0;
        size_t count = 0;
        TcSortEntry *names = NULL;
        TcDecision status = tc_fresh_proof_scope(terms, item, &names, &count);
        TcOpenScope scope = {names, count};
        if (status == TC_DECIDED_ADMITTED) status = tc_open_premise_proof(terms, item, scope, &fields);
        if (status == TC_DECIDED_ADMITTED) {
            if (!tc_form_head(terms, fields, "show") || tc_length(terms, fields) < 3)
                status = TC_DECIDED_DECLINED;
            else {
                TcTerm sort = tc_item(terms, fields, 1);
                for (uint32_t j = 2; j < tc_length(terms, fields) && status == TC_DECIDED_ADMITTED; ++j)
                    status = tc_formed_in(terms, program, tc_item(terms, fields, j), sort, scope, &remaining);
            }
        }
        free(names);
        if (status == TC_DECIDED_NO_MEMORY) return no_memory(r);
        if (status != TC_DECIDED_ADMITTED) {
            const Form *bad = item_of(r, form, i);
            return fail(r, bad->line, bad->column, "expected (show SORT SOURCE VALUE ...) formed at one sort");
        }
    }
    return true;
}

/* A declared sort, or a list of them, in form. */
static TcTerm declared_form(Reader *r, TcTerms *terms, const Form *form, TcTerm sort) {
    uint64_t steps = TC_WRITTEN_STEPS;
    TcBinder *binder = tc_binder_new(terms);
    TcDecision status = binder ? tc_binder_compute(binder, sort, &steps, &sort) : TC_DECIDED_NO_MEMORY;
    tc_binder_free(binder);
    if (status == TC_DECIDED_INTERRUPTED) {
        fail(r, form->line, form->column, "the applications in a declared sort are computed in at most 4096 steps");
        return 0;
    }
    sort = status == TC_DECIDED_ADMITTED ? tc_sort_annotation(terms, sort) : 0;
    if (!sort) no_memory(r);
    return sort;
}

static TcTerm closed_sort(Reader *r, TcTerms *terms, const Form *form) {
    TcTerm sort = closed_term(r, terms, form, "the declaration needs a closed sort");
    return sort ? declared_form(r, terms, form, sort) : 0;
}

/* The sort that a place has where a law is used: SORT, or the first one of (sorts IN OUT). */
static const Form *place_sort(const Reader *r, const Form *annotation, bool step) {
    bool pair = step && annotation && annotation->kind == F_LIST && annotation->count == 3 &&
                is_word(r, item_of(r, annotation, 0), "sorts");
    return pair ? item_of(r, annotation, 1) : annotation;
}

/* The sorts of a law. The one of the place can have variables of its own, the other one is a result. */
static bool read_rule_sorts(Reader *r, TcTerms *terms, const Form *form, Scope *scope,
                            Known known, bool step, TcTerm *source, TcTerm *target) {
    known.before = scope->count;
    TcTerm annotation = term_of(r, terms, form, scope, true);
    if (!annotation) return no_memory(r);
    if (!all_known(&known) || !premise_term_in_scope(terms, annotation, 0, scope->count))
        return fail(r, form->line, form->column, "endpoint sorts use the variables of the rewrite's terms and premises");
    return endpoint_sorts(r, terms, form, annotation, step, source, target);
}

static TcTerm prepare_premise(Reader *r, TcTerms *terms, const Form *form, TcTerm term,
                               uint64_t depth, const Known *known, uint32_t locals,
                               bool *private_bindings);

/* (when P ...) says several things about one member. A variable that one
 * premise brings in is available to the premises after it. */
static TcTerm prepare_member_premises(Reader *r, TcTerms *terms, const Form *form, TcTerm list,
                                      uint64_t depth, const Known *known, uint32_t locals,
                                      bool *private_bindings) {
    Known after = *known;
    uint32_t count = tc_length(terms, list);
    if (count < 2) {
        fail(r, form->line, form->column, "when needs a premise about the member");
        return 0;
    }
    TcTerm *fields = malloc(count * sizeof(*fields));
    if (!fields) { no_memory(r); return 0; }
    fields[0] = tc_item(terms, list, 0);
    TcTerm result = 0;
    for (uint32_t i = 1; i < count; ++i) {
        fields[i] = prepare_premise(r, terms, form, tc_item(terms, list, i), depth, &after, locals, private_bindings);
        if (!fields[i]) goto done;
        while (after.before < locals && !known_term(terms, fields[i], depth, &after)) ++after.before;
    }
    result = count == 2 ? fields[1] : tc_expression(terms, fields, count);
    if (!result) no_memory(r);
done:
    free(fields);
    return result;
}

static TcTerm prepare_premise(Reader *r, TcTerms *terms, const Form *form, TcTerm term,
                               uint64_t depth, const Known *known, uint32_t locals,
                               bool *private_bindings) {
    if (depth > TC_PREMISE_DEPTH) {
        fail(r, form->line, form->column, "premises nest at most 1024 deep");
        return 0;
    }
    uint32_t length = tc_length(terms, term);
    TcTerm annotation = length > 1 ? tc_item(terms, term, 1) : 0;
    if (tc_transition_premise(terms, term, NULL)) {
        TcTerm source, target;
        TcTerm input = tc_item(terms, term, 2), output = tc_item(terms, term, 3);
        if (!tc_decode_endpoint_sorts(terms, annotation, &source, &target) ||
            !premise_term_in_scope(terms, annotation, depth, locals)) {
            fail(r, form->line, form->column, "expected scoped endpoint sorts in the premise");
            return 0;
        }
        if (!premise_term_in_scope(terms, input, depth, locals) ||
            !premise_term_in_scope(terms, output, depth, locals)) {
            fail(r, form->line, form->column, "a transition premise needs scoped rewrite variables on both sides");
            return 0;
        }
        TcTerm step[] = {tc_item(terms, term, 0), tc_encode_endpoint_sorts(terms, source, target), input, output};
        term = tc_expression(terms, step, 4);
        if (!term) no_memory(r);
        return term;
    }
    if (tc_form_head(terms, term, "relation") && length >= 3) {
        TcKind name = tc_kind(terms, annotation);
        TcTerm sorts = tc_item(terms, term, 2);
        if ((name == TC_SYMBOL || name == TC_STRING) && tc_form_head(terms, sorts, "sorts") &&
            tc_length(terms, sorts) == length - 2 && known_term(terms, sorts, depth, known) &&
            premise_term_in_scope(terms, term, depth, locals)) return term;
        fail(r, form->line, form->column, "a relation premise needs a name and a declared sort for each argument");
        return 0;
    }
    bool fresh = length == 4 && tc_form_head(terms, term, "fresh");
    if (fresh || ((length == 2 || length == 3) && tc_form_head(terms, term, "inhabited"))) {
        /* (inhabited SORT TERM) offers the values of the sort. Its term
         * can introduce variables of the rule. */
        if (!known_term(terms, fresh ? term : annotation, depth, known) ||
            !premise_term_in_scope(terms, term, depth, locals)) {
            fail(r, form->line, form->column, fresh ?
                "freshness reads an available name and subject at a declared sort" :
                "an inhabitant requires a sort in the current scope");
            return 0;
        }
        TcTerm head = tc_item(terms, term, 0), name = length > 2 ? tc_item(terms, term, 2) : 0;
        if (fresh && tc_form_head(terms, name, "literal-name") && tc_length(terms, name) == 2) {
            name = tc_item(terms, name, 1);
            TcKind kind = tc_kind(terms, name);
            if (kind != TC_SYMBOL && kind != TC_STRING) {
                fail(r, form->line, form->column, "a literal freshness name is fixed in the rewrite");
                return 0;
            }
            head = tc_symbol(terms, "fresh-literal", 13);
        }
        TcTerm fields[] = {head, annotation, name, fresh ? tc_item(terms, term, 3) : 0};
        term = head ? tc_expression(terms, fields, length) : 0;
        if (!term) no_memory(r);
        return term;
    }
    bool each = tc_form_head(terms, term, "each") && length == 4;
    bool scope = tc_form_head(terms, term, "scope") && length == 3;
    /* A parameter in the enclosing telescope can determine both the
     * element sort of a collection and the domain of a scoped call.
     * The call's own private binders are introduced after this check. */
    if ((!each && !scope) || !known_term(terms, annotation, depth, known)) {
        fail(r, form->line, form->column, "expected a step, path, scope, each, freshness, inhabitance, or relation premise");
        return 0;
    }
    TcTerm value = tc_item(terms, term, 2);
    uint32_t binders = 1;
    if (each) {
        if (tc_length(terms, annotation) != 2 || !tc_builtin_collection_kind(terms, annotation) ||
            !known_term(terms, value, depth, known)) {
            fail(r, form->line, form->column, "each reads an already captured collection at a declared collection sort");
            return 0;
        }
        *private_bindings = true;
    } else if (tc_form_head(terms, annotation, "sorts") && tc_length(terms, annotation) > 1) {
        binders = tc_length(terms, annotation) - 1;
    } else {
        fail(r, form->line, form->column, "a scope needs at least one local binder sort");
        return 0;
    }
    TcTerm body = each ? tc_item(terms, term, 3) : value;
    for (uint32_t i = 0; i < binders; ++i) {
        if (tc_binder_tag(terms, body) != TC_BINDER_LAMBDA || tc_length(terms, body) != 2) {
            fail(r, form->line, form->column, "expected one abstraction for each local sort");
            return 0;
        }
        body = tc_item(terms, body, 1);
    }
    if (scope && tc_form_head(terms, body, "scope")) {
        fail(r, form->line, form->column, "write consecutive local binders in a single scope");
        return 0;
    }
    body = (each && tc_form_head(terms, body, "when") ? prepare_member_premises : prepare_premise)
        (r, terms, form, body, depth + binders, known, locals, private_bindings);
    if (!body) return 0;
    for (uint32_t i = 0; i < binders && body; ++i)
        body = tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1);
    TcTerm fields[] = {tc_item(terms, term, 0), annotation, each ? value : body, body};
    term = tc_expression(terms, fields, length);
    if (!term) no_memory(r);
    return term;
}

static TcTerm read_contextual_premise(Reader *r, TcTerms *terms, Scope *scope, Known known, const Form *goal) {
    known.before = scope->count;
    TcTerm term = term_of(r, terms, goal, scope, true);
    if (!term) { no_memory(r); return 0; }
    bool private_bindings = false;
    term = prepare_premise(r, terms, goal, term, 0, &known, scope->count, &private_bindings);
    if (private_bindings)
        for (uint32_t i = known.before; i < scope->count; ++i)
            if (!known_variable(&known, i)) scope->length[i] = 0;
    return term;
}

static bool read_contextual_case(Reader *r, TcTerms *terms, TcProgram *program, const Form *name,
                                 const Form *before, const Form *after, const Form *annotation,
                                 const Form *when, bool equational, TcCancellation *candidate) {
    Scope scope = {0};
    Known known = {.reader = r, .law = &scope, .place = place_sort(r, annotation, !equational)};
    TcTerm left = term_of(r, terms, before, &scope, true);
    TcSpelling left_names = scope.spelling;
    TcTerm right = equational ? term_of(r, terms, after, &scope, true) : 0;
    TcSpelling right_names = scope.spelling;
    uint32_t count = when ? when->count - 1 : 0;
    TcTerm *premises = count ? calloc(count, sizeof(*premises)) : NULL;
    if (!left || (equational && !right) || (count && !premises)) {
        free(premises);
        scope_free(&scope);
        return no_memory(r);
    }
    for (uint32_t i = 0; i < count; ++i) {
        premises[i] = read_contextual_premise(r, terms, &scope, known, item_of(r, when, i + 1));
        if (!premises[i]) {
            free(premises);
            scope_free(&scope);
            return false;
        }
    }
    known.before = scope.count;
    if (!equational) {
        right = term_of(r, terms, after, &scope, true);
        right_names = scope.spelling;
    }
    TcTerm sort = 0, target_sort = 0;
    bool ok = false;
    if (!right) no_memory(r);
    else if (!equational && !all_known(&known))
        fail(r, after->line, after->column, when ?
             "a rewrite output uses only variables bound by its left side and premises" :
             "a rewrite uses only the variables bound by its left side");
    else if (!annotation || read_rule_sorts(r, terms, annotation, &scope, known, !equational, &sort, &target_sort)) {
        char *label = malloc(name->length + 1);
        if (label) {
            memcpy(label, word_text(r, name), name->length);
            label[name->length] = 0;
            TcRule rule = {.name = label, .take = &left, .takes = 1, .read = premises, .reads = count,
                           .make = &right, .makes = 1,
                           .locals = (uint32_t)scope.count, .contextual = true, .sort = sort, .target_sort = target_sort,
                           .direction = equational ? TC_FORWARD : TC_REWRITE};
            bool (*add_rule)(TcProgram *, const TcRule *) = r->compare_rules ?
                tc_program_add_rule : tc_program_add_ordered_rule;
            ok = add_rule(program, &rule);
            if (ok && tc_has_binding(terms, right))
                tc_rule_spellings(program, tc_spell_cons(terms, 0, 0, right_names));
            if (ok && equational) {
                rule.take = &right;
                rule.make = &left;
                rule.direction = TC_REVERSE;
                ok = add_rule(program, &rule);
                if (ok && tc_has_binding(terms, left))
                    tc_rule_spellings(program, tc_spell_cons(terms, 0, 0, left_names));
            }
            if (ok && candidate) {
                *candidate = cancellation(terms, left, right);
                if (!candidate->outer) *candidate = cancellation(terms, right, left);
            }
            free(label);
        }
        if (!ok) no_memory(r);
    }
    free(premises);
    scope_free(&scope);
    return ok;
}

static bool read_contextual_rule(Reader *r, TcTerms *terms, TcProgram *program, const Form *form,
                                 bool equational, TcCancellation *candidate) {
    const Form *name = form->count > 2 ? item_of(r, form, 1) : NULL;
    if (!name || (name->kind != F_SYMBOL && name->kind != F_STRING))
        return fail(r, form->line, form->column, "a rewrite or equation needs a declaration name and its instances");
    if (!new_rule_name(r, program, name)) return false;
    const char *separator = equational ? "=" : "~>";
    if (form->count == 5 && is_word(r, item_of(r, form, 3), separator))
        return read_contextual_case(r, terms, program, name, item_of(r, form, 2), item_of(r, form, 4),
                                    NULL, NULL, equational, candidate);
    for (uint32_t i = 2; i < form->count; ++i) {
        const Form *instance = item_of(r, form, i);
        bool typed = instance->kind == F_LIST && instance->count && is_word(r, item_of(r, instance, 0), "at");
        uint32_t first = typed ? 2 : 0;
        const Form *when = typed && instance->count == first + 4 ?
            item_of(r, instance, first + 3) : NULL;
        if (instance->kind != F_LIST || instance->count != first + 3 + (when ? 1u : 0u) ||
            (when && (when->kind != F_LIST || when->count < 2 || !is_word(r, item_of(r, when, 0), "when"))) ||
            !is_word(r, item_of(r, instance, first + 1), separator))
            return fail(r, instance->line, instance->column,
                        "a typed instance is written (at SORT LEFT ~> RIGHT) or (at SORT LEFT = RIGHT), with optional (when PREMISE ...)");
        if (!read_contextual_case(r, terms, program, name, item_of(r, instance, first),
                                  item_of(r, instance, first + 2), typed ? item_of(r, instance, 1) : NULL,
                                  when, equational, NULL))
            return false;
    }
    return true;
}

static TcTerm unary_head(const TcTerms *terms, TcTerm form) {
    if (!form || tc_kind(terms, form) != TC_EXPRESSION || tc_length(terms, form) != 2) return 0;
    TcTerm head = tc_item(terms, form, 0);
    TcKind kind = tc_kind(terms, head);
    return kind == TC_STRING || kind == TC_SYMBOL ? head : 0;
}

static TcCancellation cancellation(const TcTerms *terms, TcTerm expanded, TcTerm variable) {
    TcTerm outer = unary_head(terms, expanded);
    if (!outer || tc_kind(terms, variable) != TC_LOCAL || tc_builtin_collection_kind(terms, outer))
        return (TcCancellation){0};
    TcTerm middle = tc_item(terms, expanded, 1);
    TcTerm inner = unary_head(terms, middle);
    if (!inner || inner == outer || tc_builtin_collection_kind(terms, inner) || tc_item(terms, middle, 1) != variable)
        return (TcCancellation){0};
    return (TcCancellation){outer, inner};
}

static TcTerm declaration_term(Reader *r, TcTerms *terms, const Form *form) {
    const char *message = "the declaration needs a closed constructor term";
    TcTerm value = closed_term(r, terms, form, message);
    if (value && tc_has_binding(terms, value)) {
        fail(r, form->line, form->column, message);
        return 0;
    }
    return value;
}

/* The parts of a judgment, of a sequent and of its hypotheses have their places. A law of the program would give them
 * others, and the judgment would say something else. */
static bool writes_judgments(const TcTerms *terms, TcTerm head) {
    static const char *const words[] = {"arguments", "sequent", "given"};
    if (tc_kind(terms, head) != TC_SYMBOL) return false;
    size_t length;
    const char *text = tc_bytes(terms, head, &length);
    for (size_t i = 0; i < sizeof words / sizeof *words; ++i)
        if (spelled(words[i], text, length)) return true;
    return false;
}

static bool read_collection_law(Reader *r, TcTerms *terms, TcProgram *program, const Form *form) {
    if (form->count < 2)
        return fail(r, form->line, form->column, "a collection declares a carrier head and its kind");
    const Form *head = item_of(r, form, 1);
    TcTerm carrier = closed_sort(r, terms, head);
    if (!carrier) return false;
    if (writes_judgments(terms, carrier))
        return fail(r, head->line, head->column,
                    "judgments are written with this word: a constructor of the same name is written as a text");
    TcCollectionKind builtin = tc_builtin_collection_kind(terms, carrier), kind = builtin;
    uint32_t first = 2;
    if (form->count > first) {
        const Form *option = item_of(r, form, first);
        if (is_word(r, option, "vec")) kind = TC_VECTOR;
        else if (is_word(r, option, "bag")) kind = TC_BAG;
        else if (is_word(r, option, "set")) kind = TC_SET;
        if (is_word(r, option, "vec") || is_word(r, option, "bag") || is_word(r, option, "set")) ++first;
    }
    if (!kind || (builtin && builtin != kind))
        return fail(r, head->line, head->column, "a carrier kind is vec, bag or set");
    TcCollectionLaw law = {.head = carrier, .kind = kind};
    for (uint32_t i = first; i < form->count; ++i) {
        const Form *option = item_of(r, form, i);
        if (is_word(r, option, "flatten") && !law.flatten) { law.flatten = true; continue; }
        if (option->kind != F_LIST || option->count != 2)
            return fail(r, option->line, option->column, "a collection option is flatten, (unit TERM), (rest CARRIER) or (sort TYPE)");
        const Form *tag = item_of(r, option, 0), *parameter = item_of(r, option, 1);
        TcTerm *field = is_word(r, tag, "unit") ? &law.unit : is_word(r, tag, "rest") ? &law.rest :
                        is_word(r, tag, "sort") ? &law.sort : NULL;
        if (!field || *field)
            return fail(r, option->line, option->column, "an option must name unit, rest or sort once");
        *field = field == &law.unit ? declaration_term(r, terms, parameter) : closed_sort(r, terms, parameter);
        if (!*field) return false;
    }
    if (builtin && tc_kind(terms, carrier) == TC_EXPRESSION && law.sort && law.sort != carrier)
        return fail(r, head->line, head->column, "a structural collection has its declared collection type");
    if (law.unit) {
        TcTerm unit = law.unit;
        if (tc_kind(terms, unit) == TC_EXPRESSION && tc_length(terms, unit) == 1)
            unit = tc_item(terms, unit, 0);
        if (tc_kind(terms, unit) != TC_SYMBOL && tc_kind(terms, unit) != TC_STRING)
            return fail(r, form->line, form->column, "the unit must be a nullary constructor");
    }
    if (!law.rest) law.rest = carrier;
    TcDecision status = tc_program_add_collection_law(program, law);
    if (status == TC_DECIDED_NO_MEMORY) return no_memory(r);
    return status == TC_DECIDED_ADMITTED || fail(r, head->line, head->column, "the carrier has conflicting laws");
}

static bool reserved_normal_head(const Reader *r, const TcTerms *terms, TcTerm head) {
    if (!head) return true;
    TcKind k = tc_kind(terms, head);
    if (k != TC_SYMBOL && k != TC_STRING) return true;
    if (tc_builtin_collection_kind(terms, head) || writes_judgments(terms, head)) return true;
    if (terms->digits && tc_digits_name(terms, head)) return true;
    if (k == TC_SYMBOL) {
        size_t len = 0;
        const char *text = tc_bytes(terms, head, &len);
        if (spelled("@apply", text, len) || spelled("@text", text, len) || spelled("lam", text, len))
            return true;
        if (r->binder && r->binder->length == len && memcmp(word_text(r, r->binder), text, len) == 0)
            return true;
    }
    return false;
}

static bool read_normal_cancel(Reader *r, TcTerms *terms, TcProgram *program, const Form *form) {
    /* The two built-in laws already act during term construction. Read
     * an explicit declaration before its left side collapses to the right. */
    if (form->count == 3) {
        const Form *l = item_of(r, form, 1), *v = item_of(r, form, 2);
        if (l->kind == F_LIST && l->count == 2 && v->kind == F_VARIABLE) {
            const Form *op = item_of(r, l, 0), *arg = item_of(r, l, 1);
            if (arg->kind == F_LIST && arg->count == 2) {
                const Form *h = item_of(r, arg, 0), *x = item_of(r, arg, 1);
                if (((is_word(r, op, "@") && is_word(r, h, "*")) ||
                     (is_word(r, op, "*") && is_word(r, h, "@"))) &&
                    x->kind == F_VARIABLE && x->length == v->length && !memcmp(x->text, v->text, v->length))
                    return true;
            }
        }
    }
    if (terms->digits)
        return fail(r, form->line, form->column, "normalization laws cannot be combined with binary-digits");
    if (form->count != 3)
        return fail(r, form->line, form->column, "a normal cancellation is written (normal-cancel (OUTER (INNER $x)) $x)");
    Scope scope = {0};
    TcTerm lhs = term_of(r, terms, item_of(r, form, 1), &scope, true);
    TcTerm rhs = lhs ? term_of(r, terms, item_of(r, form, 2), &scope, true) : 0;
    scope_free(&scope);
    if (!lhs || !rhs) return false;
    if (tc_has_binding(terms, lhs) || tc_has_binding(terms, rhs))
        return fail(r, form->line, form->column, "a normal cancellation must not contain binders");
    if (tc_kind(terms, rhs) != TC_LOCAL)
        return fail(r, form->line, form->column,
                    "a normal cancellation right side must be strictly smaller ($x), cancelling outer and inner constructors");
    if (tc_kind(terms, lhs) != TC_EXPRESSION || tc_length(terms, lhs) != 2)
        return fail(r, form->line, form->column,
                    "a normal cancellation must have the strictly smaller form (normal-cancel (OUTER (INNER $x)) $x)");
    TcTerm outer = tc_item(terms, lhs, 0);
    TcTerm middle = tc_item(terms, lhs, 1);
    if (reserved_normal_head(r, terms, outer))
        return fail(r, form->line, form->column, "a normal cancellation outer head must be a non-reserved constructor");
    if (tc_kind(terms, middle) != TC_EXPRESSION || tc_length(terms, middle) != 2)
        return fail(r, form->line, form->column,
                    "a normal cancellation must cancel outer and inner unary constructors: (normal-cancel (OUTER (INNER $x)) $x)");
    TcTerm inner = tc_item(terms, middle, 0);
    TcTerm arg = tc_item(terms, middle, 1);
    if (reserved_normal_head(r, terms, inner))
        return fail(r, form->line, form->column, "a normal cancellation inner head must be a non-reserved constructor");
    if (outer == inner)
        return fail(r, form->line, form->column, "a normal cancellation needs distinct outer and inner constructors");
    if (arg != rhs)
        return fail(r, form->line, form->column,
                    "a normal cancellation right side must be the inner variable $x: (normal-cancel (OUTER (INNER $x)) $x)");
    TcDecision status = tc_program_add_norm_cancel(program, (TcNormCancel){.outer = outer, .inner = inner});
    if (status == TC_DECIDED_NO_MEMORY) return no_memory(r);
    return status == TC_DECIDED_ADMITTED ||
           fail(r, form->line, form->column, "duplicate or conflicting normalization law on this constructor");
}

static bool read_normal_carrier(Reader *r, TcTerms *terms, TcProgram *program, const Form *form) {
    if (terms->digits)
        return fail(r, form->line, form->column, "normalization laws cannot be combined with binary-digits");
    if (form->count < 3)
        return fail(r, form->line, form->column,
                    "a normal-carrier is written (normal-carrier HEAD bag|set|vec [flatten] [(unit U)] [open])");
    const Form *head_form = item_of(r, form, 1);
    TcTerm carrier = closed_term(r, terms, head_form, "a normal-carrier head must be a constructor symbol or string");
    if (!carrier) return false;
    if (reserved_normal_head(r, terms, carrier))
        return fail(r, head_form->line, head_form->column, "a normal-carrier head must be a non-reserved constructor");
    const Form *kind_form = item_of(r, form, 2);
    TcCollectionKind kind = TC_NOT_COLLECTION;
    if (is_word(r, kind_form, "bag")) kind = TC_BAG;
    else if (is_word(r, kind_form, "set")) kind = TC_SET;
    else if (is_word(r, kind_form, "vec")) kind = TC_VECTOR;
    else return fail(r, kind_form->line, kind_form->column, "a normal-carrier kind is bag, set or vec");
    TcNormCarrier law = {.head = carrier, .kind = kind};
    for (uint32_t i = 3; i < form->count; ++i) {
        const Form *opt = item_of(r, form, i);
        if (is_word(r, opt, "flatten")) {
            if (law.flatten) return fail(r, opt->line, opt->column, "duplicate flatten option in normal-carrier");
            law.flatten = true;
            continue;
        }
        if (is_word(r, opt, "open")) {
            if (law.open) return fail(r, opt->line, opt->column, "duplicate open option in normal-carrier");
            law.open = true;
            continue;
        }
        if (opt->kind == F_LIST && opt->count == 2 && is_word(r, item_of(r, opt, 0), "unit")) {
            if (law.unit) return fail(r, opt->line, opt->column, "duplicate unit option in normal-carrier");
            law.unit = declaration_term(r, terms, item_of(r, opt, 1));
            if (!law.unit) return false;
            continue;
        }
        return fail(r, opt->line, opt->column, "a normal-carrier option is flatten, (unit TERM) or open");
    }
    if (law.open && !law.flatten)
        return fail(r, form->line, form->column, "an open normal-carrier requires flatten");
    if (law.open && law.kind == TC_VECTOR)
        return fail(r, form->line, form->column, "an open normal-carrier must be bag or set, not vec");
    TcDecision status = tc_program_add_norm_carrier(program, law);
    if (status == TC_DECIDED_NO_MEMORY) return no_memory(r);
    return status == TC_DECIDED_ADMITTED ||
           fail(r, head_form->line, head_form->column,
                "duplicate or conflicting normal-carrier declaration (one law per constructor and at most one open carrier)");
}

static bool read_context_port(Reader *r, TcTerms *terms, TcProgram *program, const Form *form, bool equational) {
    uint32_t base = equational ? 4 : 3;
    const Form *entry = form->count == base + 1 ? item_of(r, form, base) : NULL;
    bool typed_body = entry && entry->kind == F_LIST && entry->count == 2 &&
                      is_word(r, item_of(r, entry, 0), "body");
    bool body = typed_body || (entry && is_word(r, entry, "body"));
    bool once = !equational && entry && is_word(r, entry, "once") && is_word(r, item_of(r, form, 2), "each");
    const Form *head = form->count == base || body || once ? item_of(r, form, 1) : NULL;
    if (!head)
        return fail(r, form->line, form->column, "a frame is declared by (context HEAD PORT [body]), (context HEAD each once) or (congruence HEAD PORT SORT [body])");
    const Form *port = item_of(r, form, 2);
    bool any = is_word(r, port, "each");
    if (!any && (port->kind != F_INTEGER || port->value < 0 || port->value >= UINT32_MAX))
        return fail(r, port->line, port->column, "a frame port is zero-based or each");
    bool abstraction = head->kind == F_SYMBOL && r->binder && head->length == r->binder->length &&
        !memcmp(head->text, r->binder->text, head->length);
    if (abstraction && (any || port->value != 0))
        return fail(r, port->line, port->column, "the body of an abstraction is port zero");
    TcTerm binder_sort = typed_body ? closed_sort(r, terms, item_of(r, entry, 1)) : 0;
    if (typed_body && !binder_sort) return false;
    TcTerm sort = equational ? closed_sort(r, terms, item_of(r, form, 3)) : 0;
    if (equational && !sort) return false;
    TcTerm symbol = abstraction ? tc_binding(terms, TC_BINDER_LAMBDA) : declaration_term(r, terms, head);
    if (symbol && tc_sort_tag(terms, symbol, 0) && !(symbol = tc_sort_form(terms, symbol))) return no_memory(r);
    TcContextPort frame = {.head = symbol, .port = any ? UINT32_MAX : (uint32_t)port->value, .body = body,
                           .binder_sort = binder_sort, .equational = equational, .once = once, .sort = sort};
    if (!symbol) return false;
    TcDecision status = tc_program_add_context_port(program, frame);
    if (status == TC_DECIDED_NO_MEMORY) return no_memory(r);
    return status == TC_DECIDED_ADMITTED || fail(r, head->line, head->column, "conflicting frame formations");
}

static bool read_shared_claim(Reader *r, TcTerms *terms, const Form *form, TcTerm *claim);

static bool listing_form(Reader *r, const Form *goal) {
    return form_head(r, goal, "successors") || form_head(r, goal, "outgoing") ||
           form_head(r, goal, "derivations") || form_head(r, goal, "reachable") ||
           form_head(r, goal, "representatives");
}

static bool proof_form(Reader *r, const Form *goal) {
    return form_head(r, goal, "prove") || form_head(r, goal, "read-proof") ||
           form_head(r, goal, "check-proof") || form_head(r, goal, "compatible") || listing_form(r, goal);
}

/* Read identifiers as data even when the object language has a binder
 * with the same spelling as the profile head. */
static TcTerm read_identifiers(Reader *r, TcTerms *terms, const Form *form, const char *tag) {
    TcTerm *names = calloc(form->count, sizeof(*names));
    if (!names) { no_memory(r); return 0; }
    names[0] = tc_symbol(terms, tag, strlen(tag));
    for (uint32_t i = 1; i < form->count; ++i) {
        const Form *name = item_of(r, form, i);
        if (name->kind != F_STRING && name->kind != F_SYMBOL) {
            fail(r, name->line, name->column, "expected an identifier");
            free(names);
            return 0;
        }
        names[i] = name->kind == F_STRING ? tc_string(terms, word_text(r, name), name->length)
                                          : tc_symbol(terms, name->text, name->length);
    }
    TcTerm profile = tc_expression(terms, names, form->count);
    free(names);
    if (!profile) no_memory(r);
    return profile;
}

/* Both readers can request the declaration occurrence and the member
 * selections independently. Return the next field after the projection. */
static uint32_t citation_fields(Reader *r, const Form *form, uint32_t next,
                                bool *occurrences, bool *selections, TcTerm *constructors) {
    *occurrences = next < form->count && is_word(r, item_of(r, form, next), "occurrences");
    if (*occurrences) ++next;
    *constructors = 0;
    const Form *field = next < form->count ? item_of(r, form, next) : NULL;
    if (field && field->count > 1 && form_head(r, field, "selections")) {
        *constructors = read_identifiers(r, r->terms, field, "selections");
        *selections = *constructors != 0;
    } else {
        *selections = field && is_word(r, field, "selections");
    }
    return next + (uint32_t)*selections;
}

static bool read_proof_rank(Reader *r, const Form *option, size_t *rank) {
    const Form *limit = option->count == 2 ? item_of(r, option, 1) : NULL;
    if (!limit || limit->kind != F_INTEGER || limit->value <= 0 || (uint64_t)limit->value >= SIZE_MAX)
        return fail(r, option->line, option->column, "expected (proofs POSITIVE-RANK)");
    *rank = (size_t)limit->value;
    return true;
}

static bool read_goal(Reader *r, TcTerms *terms, const Form *form, TcDeclarations *declarations) {
    TcGoal *goal = &declarations->goal;
    /* Compatible closure is an observation of this goal alone. Unwrap
     * it here so it can never be interpreted as a premise of a rule. */
    bool reread = form_head(r, form, "read-proof");
    bool receipt = (reread || form_head(r, form, "check-proof")) && form->count == 2 &&
                   form_head(r, item_of(r, form, 1), "compatible");
    if (receipt) form = item_of(r, form, 1);
    bool compatible = form_head(r, form, "compatible");
    if (compatible) {
        if (form->count != 2)
            return fail(r, form->line, form->column, "compatible takes one reduction observation");
        form = item_of(r, form, 1);
        if (receipt ? !form_head(r, form, "prove") || form->count != 6 :
            !(form_head(r, form, "prove") || (form_head(r, form, "read-proof") && form->count == 6) ||
              listing_form(r, form)))
            return fail(r, form->line, form->column, "compatible expects a step or reachability observation");
    }
    bool derivations = form_head(r, form, "derivations");
    Form request;
    if (derivations && (form->count == 4 || form->count == 6 ||
        ((form->count == 5 || form->count == 7) && form_head(r, item_of(r, form, form->count - 2), "suggest")))) {
        const Form *option = item_of(r, form, form->count - 1);
        if (form_head(r, option, "proofs")) {
            if (!read_proof_rank(r, option, &declarations->proof_rank)) return false;
            request = *form;
            --request.count;
            form = &request;
        }
    }
    bool between = derivations && form->count >= 5;
    bool outgoing = (derivations && !between) || form_head(r, form, "outgoing");
    bool successors = outgoing || form_head(r, form, "successors");
    bool reachable = form_head(r, form, "reachable");
    bool representatives = form_head(r, form, "representatives");
    bool unary = reachable || successors || representatives || form_head(r, form, "canonical");
    bool readback = reread || form_head(r, form, "read-proof");
    bool check = form_head(r, form, "check-proof");
    if (goal->sort || declarations->proof_claim)
        return fail(r, form->line, form->column, "a program can declare one proof goal");
    if (check && form->count != 2)
        return fail(r, form->line, form->column, "check-proof needs one claim with its witness");
    bool shared = false;
    if (readback && form->count == 3) {
        const Form *option = item_of(r, form, 2);
        shared = form_head(r, option, "citations") &&
                 citation_fields(r, option, 1, &declarations->proof_occurrences,
                                 &declarations->proof_selections, &declarations->proof_constructors) == option->count;
        if (!shared)
            return fail(r, option->line, option->column,
                        "expected citations with optional occurrences and selections, in that order");
    }
    if (((readback || check) && form->count == 2) || shared) {
        const Form *claim = item_of(r, form, 1);
        declarations->check_proof = check;
        declarations->shared_proof_reading = shared;
        if (claim->kind == F_SHARED_TERM) {
            declarations->proof_claim = (TcTerm)claim->value;
            return true;
        }
        if (form_head(r, claim, "shared"))
            return read_shared_claim(r, terms, claim, &declarations->proof_claim);
        Scope scope = {.witness = true};
        declarations->proof_claim = term_of(r, terms, claim, &scope, false);
        scope_free(&scope);
        return declarations->proof_claim || no_memory(r);
    }
    bool listed_inputs = (reachable || successors) && form->count == 4 &&
                         form_head(r, item_of(r, form, 3), "suggest");
    if (unary ? form->count != 3 && !listed_inputs : form->count != 5 && form->count != 6)
        return fail(r, form->line, form->column, "expected a prove, read-proof, canonical, successors, outgoing, derivations, representatives, or reachable goal");
    if (readback && form->count != 6)
        return fail(r, form->line, form->column, "read-proof needs a witness");
    if (between && form->count == 6 && !form_head(r, item_of(r, form, 5), "suggest"))
        return fail(r, form->line, form->column, "a derivation listing accepts only a suggestion after the target");
    bool step = successors || reachable, path = reachable;
    if (!unary) {
        const Form *separator = item_of(r, form, 3);
        path = is_word(r, separator, "~>*");
        step = path || is_word(r, separator, "~>");
        if (!step && !is_word(r, separator, "="))
            return fail(r, separator->line, separator->column, "a goal uses =, ~>, or ~>*");
    }
    TcTerm sort, target_sort;
    if (compatible && !step)
        return fail(r, form->line, form->column, "compatible observes reduction, not equality");
    if ((reachable || outgoing) && form_head(r, item_of(r, form, 1), "sorts"))
        return fail(r, form->line, form->column, "the observation takes the starting sort only");
    if (!read_endpoint_sorts(r, terms, item_of(r, form, 1), step, &sort, &target_sort)) return false;
    Scope scope = {0};
    TcTerm source = term_of(r, terms, item_of(r, form, 2), &scope, false);
    TcSpelling source_names = scope.spelling;
    TcTerm target = unary ? 0 : term_of(r, terms, item_of(r, form, 4), &scope, false);
    TcSpelling target_names = unary ? 0 : scope.spelling;
    const Form *last = listed_inputs || form->count == 6 ? item_of(r, form, form->count - 1) : NULL;
    bool suggest = last && !receipt && !readback && form_head(r, last, "suggest");
    bool avoid = last && !receipt && !readback && form_head(r, form, "prove") &&
                 form_head(r, last, "avoiding");
    scope.witness = !suggest;
    TcTerm extra = 0;
    if (avoid) {
        extra = closed_term(r, terms, last, "avoiding requires closed states");
        if (!extra) { scope_free(&scope); return false; }
        for (uint32_t i = 1; i < tc_length(terms, extra); ++i) {
            TcTerm entry = tc_item(terms, extra, i);
            if (!tc_form_head(terms, entry, "at") || tc_length(terms, entry) != 3) {
                scope_free(&scope);
                return fail(r, last->line, last->column, "expected (avoiding (at SORT TERM) ...)");
            }
        }
    } else if (last && !unary && last->kind == F_SHARED_TERM) {
        extra = (TcTerm)last->value;
    } else if (last && !unary && form_head(r, last, "shared")) {
        if (!read_shared_claim(r, terms, last, &extra)) {
            scope_free(&scope);
            return false;
        }
    } else if (last) extra = term_of(r, terms, last, &scope, false);
    scope_free(&scope);
    if (!source || (!unary && !target) || (last && !extra)) return no_memory(r);
    if (suggest) {
        if (last->count < 2 || !tc_ground(terms, extra))
            return fail(r, last->line, last->column, "suggest needs one or more closed terms");
        declarations->proof_suggestions = extra;
    }
    *goal = (TcGoal){.sort = sort, .source = source, .target = target, .step = step, .readback = readback,
                     .source_names = source_names, .target_names = target_names,
                     .path = path, .witness = suggest || avoid ? 0 : extra, .target_sort = target_sort,
                     .avoiding = avoid ? extra : 0,
                     .places = compatible ? TC_COMPATIBLE_PLACES : TC_DECLARED_PLACES,
                     .observation = representatives ? TC_PROOF_REPRESENTATIVES :
                                    between ? TC_PROOF_WITNESSES : derivations ? TC_PROOF_DERIVATIONS :
                                    outgoing ? TC_PROOF_OUTGOING : TC_PROOF_ENDPOINTS};
    return true;
}

static bool read_open_goal(Reader *r, TcTerms *terms, const Form *form, TcDeclarations *declarations) {
    const Form *premises = form->count == 3 ? item_of(r, form, 1) : NULL;
    const Form *goal = premises ? item_of(r, form, 2) : NULL;
    const Form *parameters = NULL;
    if (premises && form_head(r, premises, "schematic")) {
        if (premises->count != 3 || !form_head(r, item_of(r, premises, 1), "parameters"))
            return fail(r, premises->line, premises->column,
                        "expected (schematic (parameters NAME ...) (premises ...))");
        parameters = item_of(r, premises, 1);
        premises = item_of(r, premises, 2);
    }
    if (!goal || !form_head(r, premises, "premises") || !proof_form(r, goal))
        return fail(r, form->line, form->column, "an open proof is written (under (premises ...) GOAL)");
    if (!read_goal(r, terms, goal, declarations)) return false;
    TcTerm *fields = calloc(premises->count, sizeof(*fields));
    if (!fields) return no_memory(r);
    Scope scope = {0};
    /* A support profile occupies the head, keeping hypothesis positions
     * one-based and independent of the number of schematic parameters. */
    fields[0] = parameters ? read_identifiers(r, terms, parameters, "parameters") : tc_symbol(terms, "premises", 8);
    bool ok = fields[0] != 0;
    for (uint32_t i = 1; ok && i < premises->count; ++i) {
        const Form *premise = item_of(r, premises, i);
        TcTerm written = term_of(r, terms, premise, &scope, false);
        bool private_bindings = false;
        fields[i] = written ? prepare_premise(r, terms, premise, written, 0, &(Known){0}, 0, &private_bindings) : 0;
        ok = fields[i] != 0;
    }
    scope_free(&scope);
    if (ok) declarations->proof_assumptions = tc_expression(terms, fields, premises->count);
    free(fields);
    return declarations->proof_assumptions || (ok && no_memory(r));
}

static TcTerm closed_telescope(Reader *r, TcTerms *terms, const Form *written, uint32_t *fields) {
    TcTerm type = closed_term(r, terms, written, "a telescope is closed over its own fields");
    if (!type) return 0;
    *fields = 0;
    TcTerm tail = type, domain, abstraction;
    while (tc_telescope_field(terms, tail, &domain, &abstraction)) {
        if (*fields == UINT32_MAX - 1) {
            fail(r, written->line, written->column, "the telescope has too many fields");
            return 0;
        }
        ++*fields;
        tail = tc_item(terms, abstraction, 1);
    }
    if (!tc_telescope_result(terms, tail)) {
        fail(r, written->line, written->column, "a telescope has (Pi SORT (x. REST)) fields and ends in (result SORT)");
        return 0;
    }
    return declared_form(r, terms, written, type);
}

/* (telescope HEAD TYPE), or (result-sort CONSTRUCTOR SORT) for one whose fields
 * are not declared. */
static bool constructor_of(Reader *r, TcTerms *terms, const Form *form, TcConstructor *constructor) {
    bool telescope = form_head(r, form, "telescope");
    if (form->count != 3)
        return fail(r, form->line, form->column, telescope ? "a constructor telescope is written (telescope HEAD TYPE)" :
                    "a result sort is written (result-sort CONSTRUCTOR SORT)");
    TcTerm head = declaration_term(r, terms, item_of(r, form, 1));
    if (!head) return false;
    if (telescope && tc_kind(terms, head) != TC_SYMBOL && tc_kind(terms, head) != TC_STRING)
        return fail(r, form->line, form->column, "a telescope declaration needs a constructor name");
    *constructor = (TcConstructor){.head = head, .dependent = telescope};
    constructor->type = telescope ? closed_telescope(r, terms, item_of(r, form, 2), &constructor->fields) :
                        closed_sort(r, terms, item_of(r, form, 2));
    return constructor->type != 0;
}

static bool read_constructor(Reader *r, TcTerms *terms, TcProgram *program, const Form *form) {
    TcConstructor constructor;
    if (!constructor_of(r, terms, form, &constructor)) return false;
    TcDecision status = tc_program_add_constructor(program, constructor);
    if (status == TC_DECIDED_NO_MEMORY) return no_memory(r);
    return status == TC_DECIDED_ADMITTED || fail(r, form->line, form->column, constructor.dependent ?
        "conflicting constructor telescopes" : "conflicting constructor result sorts");
}

/* ---- Programs -------------------------------------------------------------- */

/* A declaration is made once. */
static bool once(Reader *r, const Form *f, bool *made) {
    if (*made) return fail(r, f->line, f->column, "this declaration is made twice");
    *made = true;
    return true;
}

/* The word of a declaration (WHAT WORD), made once; NULL after an error. */
static const Form *word_arg(Reader *r, const Form *f, const char *what, bool *made) {
    if (!once(r, f, made)) return NULL;
    if (f->count == 2 && item_of(r, f, 1)->kind == F_SYMBOL) return item_of(r, f, 1);
    char message[120];
    snprintf(message, sizeof message, "this declaration is written (%s WORD)", what);
    fail(r, f->line, f->column, message);
    return NULL;
}

void tc_print_goal_status(FILE *out, TcGoal goal, bool conditional, bool canonical,
                          const char *answer, uint64_t used) {
    const char *name = goal.observation == TC_PROOF_REPRESENTATIVES ? "representatives" :
        canonical ? "canonical" : tc_observe_proofs(goal.observation) ? "derivations" :
        !tc_goal_listing(goal) ? "proof" : goal.path ? "reachable" :
        goal.observation == TC_PROOF_OUTGOING ? "outgoing" : "successors";
    fprintf(out, "(%s%s%s %s (work %" PRIu64 "))\n",
            goal.places == TC_COMPATIBLE_PLACES ? "compatible-" : "",
            conditional ? "conditional-" : "", name, answer, used);
}

/* (binary-digits ZERO EVEN ODD): with these constructors the program writes natural numbers. Behind them can stand the
 * terms for a single digit, zero and one. */
static bool read_digits(Reader *r, TcTerms *terms, const Form *form, bool *made) {
    TcTerm part[5] = {0};
    if (!once(r, form, made)) return false;
    if (form->count != 4 && form->count != 6)
        return fail(r, form->line, form->column, "the digits of numbers are written (binary-digits ZERO EVEN ODD) or "
                                                 "(binary-digits ZERO EVEN ODD OFF ON)");
    for (uint32_t i = 0; i < form->count - 1; ++i)
        if (!(part[i] = declaration_term(r, terms, item_of(r, form, i + 1)))) return false;
    if (part[3] && part[3] == part[4]) return fail(r, form->line, form->column, "two digits have two different terms");
    r->digit[0] = part[3];
    r->digit[1] = part[4];
    if (tc_digits_declare(terms, part[0], part[1], part[2])) return true;
    return terms->failed ? no_memory(r) :
        fail(r, form->line, form->column, "digits are three different names, and zero can be a list of its name in quotes");
}

#include "tcalc_judgments.inc"
#include "tcalc_sessions.inc"
#include "tcalc_typed.inc"
#include "tcalc_certificates.inc"

bool tc_policy_option_name(const char *text, size_t length) {
    static const char *const names[] = {
        "step", "ask", "matches", "backend", "observe", "schedule", "budget", "region", "halt"
    };
    for (size_t i = 0; i < sizeof names / sizeof *names; ++i)
        if (spelled(names[i], text, length)) return true;
    return false;
}

/* A sectioned program is a single form. Keep the two name spaces opaque to
 * every declaration pass: neither an atom nor a transform called "mode"
 * declares a judgment. For the other sections reuse the original form
 * indices so diagnostics and declaration order survive intact. */
static bool program_sections(Reader *r, uint32_t root, uint32_t **top, size_t *n, size_t *cap) {
    const Form *program = form_at(r, root);
    enum { SPACE, TRANSFORMS, THEORY, POLICY, QUERIES, SECTIONS };
    static const char *const names[SECTIONS] = {
        [SPACE] = "space", [TRANSFORMS] = "transforms", [THEORY] = "theory", [POLICY] = "policy", [QUERIES] = "queries"
    };
    bool seen[SECTIONS] = {false};
    for (uint32_t i = 1; i < program->count; ++i) {
        uint32_t index = r->item[program->first + i];
        const Form *section = form_at(r, index);
        size_t role = 0;
        while (role < SECTIONS && !form_head(r, section, names[role])) ++role;
        if (role == SECTIONS)
            return fail(r, section->line, section->column, "expected a theory, transforms, space, policy or queries section");
        if (!once(r, section, &seen[role])) return false;
        if (role == SPACE || role == TRANSFORMS) {
            if (!tc_push_u32(tc_memory_bytes, top, n, cap, index)) return no_memory(r);
            continue;
        }
        for (uint32_t j = 1; j < section->count; ++j) {
            uint32_t child = r->item[section->first + j];
            const Form *entry = form_at(r, child);
            if (form_head(r, entry, "put") || form_head(r, entry, "space") ||
                form_head(r, entry, "transforms") || form_head(r, entry, "transform") ||
                form_head(r, entry, "tcalc"))
                return fail(r, entry->line, entry->column, "use space for atoms and transforms for (NAME CLAUSE ...) entries");
            const Form *head = entry->kind == F_LIST && entry->count ? item_of(r, entry, 0) : NULL;
            bool option = head && head->kind == F_SYMBOL && tc_policy_option_name(head->text, head->length);
            bool query = proof_form(r, entry) || command_form(r, entry) ||
                         form_head(r, entry, "under") || form_head(r, entry, "canonical");
            if (option != (role == POLICY) || query != (role == QUERIES))
                return fail(r, entry->line, entry->column, option ? "an execution option belongs in policy" :
                            query ? "a question or command belongs in queries" :
                            role == POLICY ? "expected an execution option" : "expected a question or command");
            if (!tc_push_u32(tc_memory_bytes, top, n, cap, child)) return no_memory(r);
        }
    }
    return true;
}

static bool initial_atom(Reader *r, TcTerms *t, TcProgram *p, Scope *atoms, const Form *form) {
    TcTerm atom = term_of(r, t, form, atoms, false);
    return atom && (tc_add_occurrence(p, atom, atoms->spelling) || no_memory(r));
}

static TcProgram *read_program(TcTerms *t, const char *text, size_t length,
                               TcDeclarations *d, TcSyntaxError *error, bool compare_rules, bool metadata,
                               TcTerm *projection) {
    memset(d, 0, sizeof *d);
    memset(error, 0, sizeof *error);
    tc_memory_reserve();
    Reader r = {.text = text, .length = length, .line = 1, .column = 1, .error = error, .terms = t, .compare_rules = compare_rules};
    TcProgram *p = tc_program_new(t);
    uint32_t *top = NULL; size_t tops = 0, top_cap = 0;
    bool ok = p != NULL, sectioned = false;
    for (;;) {
        skip_space(&r);
        if (!ok || peek(&r) == -1) break;
        uint32_t f;
        size_t first = tops;
        ok = read_form(&r, &f, true) && tc_push_u32(tc_memory_bytes, &top, &tops, &top_cap, f);
        if (ok && metadata) ok = typed_declaration(&r, form_at(&r, f));
        if (ok && form_head(&r, form_at(&r, f), "tcalc")) {
            skip_space(&r);
            if (first || peek(&r) != -1) {
                ok = fail(&r, first ? form_at(&r, f)->line : r.line, first ? form_at(&r, f)->column : r.column,
                          "a sectioned tcalc program must be the only top-level form");
                break;
            }
            tops = 0; /* The wrapper is not a declaration. */
            sectioned = true;
            ok = program_sections(&r, f, &top, &tops, &top_cap);
        }
        for (size_t k = first; ok && k < tops; ++k) {
            const Form *signature = form_at(&r, top[k]);
            if (!form_head(&r, signature, "object-signature")) continue;
            for (uint32_t j = 1; j < signature->count; ++j)
                if (form_head(&r, item_of(&r, signature, j), "Double")) r.doubles = true;
        }
    }
    bool binder_declared = false, digits_declared = false;
    for (size_t k = 0; ok && k < tops; ++k) {
        const Form *form = form_at(&r, top[k]);
        if (form_head(&r, form, "native-binder")) {
            r.binder = word_arg(&r, form, "native-binder", &binder_declared);
            ok = r.binder != NULL;
        }
        bool proof_query = (form_head(&r, form, "derive") || form_head(&r, form, "query") ||
                            form_head(&r, form, "form-judgment")) && form->count > 1 &&
                           form_head(&r, item_of(&r, form, 1), "prove");
        if (!d->judgments && (metadata || proof_query || (sectioned && command_form(&r, form)) || form_head(&r, form, "read-judgment") ||
                              form_head(&r, form, "mode") || form_head(&r, form, "infer") ||
                              form_head(&r, form, "admit") || form_head(&r, form, "read-sequent") ||
                              form_head(&r, form, "host-rel") || form_head(&r, form, "lemma") ||
                              form_head(&r, form, "parameter") || form_head(&r, form, "form-term"))) {
            d->judgments = calloc(1, sizeof(*d->judgments));
            if (!d->judgments) ok = no_memory(&r);
            else {
                d->judgments->signature_only = metadata;
                d->judgments->context = tr_ctx_on_heads(t);
                d->judgments->contexts = tc_contexts_new(d->judgments->context);
            }
        }
        if (ok && form_head(&r, form, "binary-digits")) ok = read_digits(&r, t, form, &digits_declared);
        if (ok && form_head(&r, form, metadata ? "ports" : "mode"))
            ok = judgment_mode_decl(&r, t, d->judgments, form, false);
        if (ok && form_head(&r, form, "host-rel")) ok = judgment_mode_decl(&r, t, d->judgments, form, true);
    }
    /* A judgment can precede its collection declaration. Its operands
     * use the same carrier laws as a rewrite, independently of order. */
    const Form *collection = NULL, *normal_decl = NULL;
    for (size_t k = 0; ok && k < tops; ++k) {
        const Form *form = form_at(&r, top[k]);
        if (form_head(&r, form, "collection")) {
            ok = read_collection_law(&r, t, p, form);
            collection = form;
        } else if (form_head(&r, form, "normal-cancel")) {
            ok = read_normal_cancel(&r, t, p, form);
            if (!normal_decl) normal_decl = form;
        } else if (form_head(&r, form, "normal-carrier")) {
            ok = read_normal_carrier(&r, t, p, form);
            if (!normal_decl) normal_decl = form;
        }
    }
    if (ok) {
        ProgramView signature = tc_program_view(p);
        r.value_laws.collection = signature.collection;
        r.value_laws.collections = signature.collections;
    }
    for (size_t k = 0; ok && d->judgments && k < tops; ++k) {
        const Form *form = form_at(&r, top[k]);
        if (form_head(&r, form, "admit")) ok = judgment_admission_decl(&r, d->judgments, form);
        if (form_head(&r, form, "signature")) ok = judgment_signature_decl(&r, d->judgments, form);
    }
    for (size_t k = 0; ok && d->judgments && k < tops; ++k) {
        const Form *form = form_at(&r, top[k]);
        if (form_head(&r, form, "family")) ok = judgment_family_decl(&r, d->judgments, form);
        else if (metadata && form_head(&r, form, "clause")) ok = typed_proof_port(&r, d->judgments, form);
        else if (form_head(&r, form, "lemma") || form_head(&r, form, "parameter"))
            ok = judgment_read_lemma(&r, t, d->judgments, form, form_head(&r, form, "parameter"));
    }
    /* atoms share their unknowns across the whole program */
    Scope atoms = {0};
    size_t equations = 0;
    TcCancellation candidate = {0};
    /* region names refer to rules, so they are resolved after the rules */
    const Form *region = NULL, *equation = NULL, *relation = NULL, *presentations = NULL;
    const Form *goal_form = NULL;
    for (size_t k = 0; ok && k < tops; k++) {
        const Form *f = form_at(&r, top[k]);
        const Form *head = f->kind == F_LIST && f->count > 0 ? item_of(&r, f, 0) : NULL;
        if (sectioned && form_head(&r, f, "transforms")) {
            for (uint32_t j = 1; ok && j < f->count; ++j) ok = read_rule(&r, t, p, item_of(&r, f, j), 0);
        }
        else if (head && is_word(&r, head, "transform")) ok = read_rule(&r, t, p, f, 1);
        else if (head && is_word(&r, head, "rewrite")) ok = read_contextual_rule(&r, t, p, f, false, NULL);
        else if (head && is_word(&r, head, "equation")) {
            ++equations;
            ok = read_contextual_rule(&r, t, p, f, true, equations == 1 ? &candidate : NULL);
            equation = f;
        }
        else if (head && is_word(&r, head, "object-signature")) {
            TcTerm signature = closed_term(&r, t, f, "the object signature must be closed");
            ok = signature != 0;
            for (uint32_t j = 1; ok && j < f->count; ++j) {
                TcTerm row = tc_item(t, signature, j);
                if (!tc_literal_kind(t, row) || tc_kind(t, tc_item(t, row, 1)) != TC_STRING) {
                    ok = fail(&r, f->line, f->column, "expected a literal carrier and a quoted sort name");
                    break;
                }
                if (tc_literal_kind(t, row) == TC_LITERAL_TOKEN && !tc_token_table(t, tc_item(t, row, 2))) {
                    ok = fail(&r, f->line, f->column, "invalid token automaton");
                    break;
                }
                for (uint32_t prior = 1; prior < j; ++prior)
                    if (tc_item(t, tc_item(t, signature, prior), 1) == tc_item(t, row, 1)) {
                        ok = fail(&r, f->line, f->column, "a sort declares a single literal carrier");
                        break;
                    }
            }
            if (ok && !tc_program_declare_objects(p, signature))
                ok = fail(&r, f->line, f->column, "duplicate object signature");
        }
        else if (head && is_word(&r, head, "context")) ok = read_context_port(&r, t, p, f, false);
        else if (head && is_word(&r, head, "congruence")) ok = read_context_port(&r, t, p, f, true);
        else if (head && (proof_form(&r, f) || is_word(&r, head, "canonical"))) {
            goal_form = f;
            ok = read_goal(&r, t, f, d);
        }
        else if (head && is_word(&r, head, "under")) {
            ok = read_open_goal(&r, t, f, d);
            if (ok) goal_form = item_of(&r, f, 2);
        }
        else if (head && is_word(&r, head, "presentations")) {
            presentations = f;
            ok = read_presentations(&r, t, f, d);
        }
        else if (head && (is_word(&r, head, "result-sort") || is_word(&r, head, "telescope"))) ok = read_constructor(&r, t, p, f);
        else if (head && (is_word(&r, head, "relation-table") || is_word(&r, head, "relation-facts") ||
                          is_word(&r, head, "collection-members") ||
                          is_word(&r, head, "relation-step"))) {
            ok = read_relation_definition(&r, t, p, f);
            relation = f;
        }
        else if (head && (is_word(&r, head, "native-binder") || is_word(&r, head, "collection") ||
                          is_word(&r, head, "normal-cancel") || is_word(&r, head, "normal-carrier") ||
                          is_word(&r, head, "binary-digits"))) continue;
        else if (metadata && head && is_word(&r, head, "confirmation"))
            ok = once(&r, f, &d->judgments->confirmation);
        else if (metadata && head && (is_word(&r, head, "ports") || is_word(&r, head, "clause"))) continue;
        else if (d->judgments && head &&
                 (is_word(&r, head, "mode") || is_word(&r, head, "compute") || is_word(&r, head, "family") ||
                  is_word(&r, head, "host-rel") || is_word(&r, head, "signature") ||
                  is_word(&r, head, "lemma") || is_word(&r, head, "parameter"))) continue;
        else if (d->judgments && head && (is_word(&r, head, "infer") || is_word(&r, head, "admit")))
            ok = judgment_rule(&r, t, d->judgments, f, is_word(&r, head, "admit"));
        else if (d->judgments && command_form(&r, f)) ok = read_command(&r, t, d->judgments, f);
        else if (head && is_word(&r, head, "step")) {
            const Form *w = word_arg(&r, f, "step", &d->has_step);
            ok = w && (tc_step_from_name(w->text, w->length, &d->step) ||
                       fail(&r, w->line, w->column, "a step is one, round, synchronous, bag, every, maximal or unique"));
        } else if (head && is_word(&r, head, "ask")) {
            const Form *w = word_arg(&r, f, "ask", &d->has_ask);
            ok = w && (tc_ask_from_name(w->text, w->length, &d->ask) ||
                       fail(&r, w->line, w->column, "ask is after-tells or before-tells"));
        } else if (head && is_word(&r, head, "space")) {
            Form header = *f;
            if (sectioned && header.count > 2) header.count = 2;
            const Form *w = word_arg(&r, &header, "space", &d->has_store);
            ok = w && (tc_store_from_name(w->text, w->length, &d->store) ||
                       fail(&r, w->line, w->column, "a space is multiset or set"));
            for (uint32_t j = 2; ok && j < f->count; ++j) ok = initial_atom(&r, t, p, &atoms, item_of(&r, f, j));
        } else if (head && is_word(&r, head, "matches")) {
            const Form *w = word_arg(&r, f, "matches", &d->has_matches);
            ok = w && (tc_matches_from_name(w->text, w->length, &d->matches) ||
                       fail(&r, w->line, w->column, "matches are symmetric or keys"));
        } else if (head && is_word(&r, head, "backend")) {
            const Form *w = word_arg(&r, f, "backend", &d->has_backend);
            ok = w && (tc_backend_from_name(w->text, w->length, &d->backend) ||
                       fail(&r, w->line, w->column, "a backend is c or x86-flat"));
        } else if (projection && !sectioned && tops == 1 && f->count == 3 && head && is_word(&r, head, "observe")) {
            const Form *name = item_of(&r, f, 1), *inputs = item_of(&r, f, 2);
            ok = (name->kind == F_SYMBOL && inputs->kind == F_LIST) ||
                 fail(&r, f->line, f->column, "expected (observe HEAD (ATOM ...))");
            if (ok) {
                *projection = tc_symbol(t, word_text(&r, name), name->length);
                ok = *projection || no_memory(&r);
            }
            for (uint32_t j = 0; ok && j < inputs->count; ++j)
                ok = initial_atom(&r, t, p, &atoms, item_of(&r, inputs, j));
        } else if (head && is_word(&r, head, "observe")) {
            const Form *w = word_arg(&r, f, "observe", &d->has_observe);
            ok = w && (tc_observe_from_name(w->text, w->length, &d->observe) ||
                       fail(&r, w->line, w->column, "observe outcomes, run or final"));
        } else if (head && is_word(&r, head, "schedule")) {
            const Form *w = word_arg(&r, f, "schedule", &d->has_schedule);
            ok = w && (run_schedule_from_name(w->text, w->length, &d->schedule) ||
                       fail(&r, w->line, w->column, "a schedule is canonical or rotating"));
        } else if (head && is_word(&r, head, "budget")) {
            const Form *w = f->count > 1 ? item_of(&r, f, 1) : NULL, *a = f->count == 3 ? item_of(&r, f, 2) : NULL;
            const Form *m = a && form_head(&r, a, "again") && a->count == 2 ? item_of(&r, a, 1) : NULL;
            ok = once(&r, f, &d->has_budget) &&
                 ((w && w->kind == F_INTEGER && w->value > 0 &&
                   (f->count == 2 || (m && m->kind == F_INTEGER && m->value >= 0))) ||
                  fail(&r, f->line, f->column, "a budget is written (budget N) or (budget N (again M)), N positive"));
            if (ok) d->budget = (uint64_t)w->value;
            if (ok && m) d->again = (uint64_t)m->value;
        } else if (head && is_word(&r, head, "region")) {
            ok = once(&r, f, &d->has_region);
            region = f;
        } else if (head && is_word(&r, head, "halt")) {
            ok = f->count == 2 || fail(&r, f->line, f->column, "a halt is written (halt T)");
            if (ok) {
                TcTerm atom = term_of(&r, t, item_of(&r, f, 1), &atoms, false);
                ok = atom && (tc_ground(t, atom) || fail(&r, f->line, f->column, "a halt atom is a fixed term"));
                if (ok && !tc_program_add_halt(p, atom)) ok = no_memory(&r);
            }
        } else if (head && is_word(&r, head, "put")) {
            ok = f->count == 2 || fail(&r, f->line, f->column, "an atom is put as (put T)");
            if (ok) ok = initial_atom(&r, t, p, &atoms, item_of(&r, f, 1));
        } else if (sectioned) {
            ok = fail(&r, f->line, f->column, "unknown declaration in theory");
        } else {
            ok = initial_atom(&r, t, p, &atoms, f);
        }
    }
    for (size_t k = 0; ok && d->judgments && k < tops; ++k) {
        const Form *form = form_at(&r, top[k]);
        if (form_head(&r, form, "mode")) ok = judgment_allowances(&r, d->judgments, form);
        if (form_head(&r, form, "compute")) {
            ProgramView view = tc_program_view(p);
            ok = judgment_compute_decl(&r, t, &view, d->judgments, form);
        }
    }
    if (ok && (d->goal.sort || d->proof_claim) && d->judgments && (d->judgments->nqueries || d->judgments->nreceipt))
        ok = fail(&r, 1, 1, "a program observes a proof goal or judgment queries");
    if (ok && d->judgments && d->judgments->nqueries && d->judgments->nreceipt)
        ok = fail(&r, 1, 1, "a program observes judgment queries or replays a derivation");
    if (ok && d->judgments) {
        d->judgments->value_laws = r.value_laws;
        d->judgments->value_terms = t;
        d->judgments->open_collections = r.open_collections;
    }
    /* Select value normalization only after reading the whole program.
     * A premise can observe the expanded representative, for example
     * via a relation table containing F(G(x)) but not x. Such steps
     * need the ordinary witnessed equation search in either source order. */
    if (ok && equations == 1 && candidate.outer) {
        ProgramView view = tc_program_view(p);
        bool unconditional = true;
        for (size_t i = 0; unconditional && i < view.rules; ++i)
            unconditional = view.rule[i].reads == 0;
        if (unconditional && !tc_program_set_cancellation(p, candidate)) ok = no_memory(&r);
    }
    if (ok && (collection || equation)) {
        TcDecision status = tc_program_check_value_laws(p);
        if (status == TC_DECIDED_NO_MEMORY) ok = no_memory(&r);
        else if (status != TC_DECIDED_ADMITTED) {
            /* Only cancellation erases an operator. An ordinary equation
             * can coexist with a malformed collection declaration. */
            if (collection && (!equation || !tc_program_view(p).cancellation.outer))
                ok = fail(&r, collection->line, collection->column,
                          "collection laws need compatible result sorts, scoped rewrites and a plain remainder carrier of the same kind");
            else
                ok = fail(&r, equation->line, equation->column,
                          "an equation needs witnessed search when a rewrite or frame inspects its erased constructor");
        }
    }
    if (ok && normal_decl) {
        char norm_why[sizeof error->message];
        TcStore store = d->has_store ? d->store : TC_STORE_MULTISET;
        TcDecision nst = tc_program_check_normals(p, store, norm_why, sizeof norm_why);
        if (nst == TC_DECIDED_NO_MEMORY) ok = no_memory(&r);
        else if (nst != TC_DECIDED_ADMITTED)
            ok = fail(&r, normal_decl->line, normal_decl->column,
                      norm_why[0] ? norm_why : "invalid normalization laws");
    }
    if (ok && presentations) {
        ProgramView program = tc_program_view(p);
        ok = check_presentations(&r, t, &program, presentations, d->presentations);
    }
    if (ok && relation) {
        TcDecision status = tc_program_check_relation_tables(p);
        if (status == TC_DECIDED_NO_MEMORY) ok = no_memory(&r);
        else if (status != TC_DECIDED_ADMITTED)
            ok = fail(&r, relation->line, relation->column,
                      "a relation tuple must be formed at its declared sorts and a projection must use each port at its declared sort");
    }
    if (ok) {
        ProgramView program = tc_program_view(p);
        uint32_t bad_rule;
        TcDecision status = tc_check_contextual_templates(t, &program, &bad_rule);
        if (status == TC_DECIDED_NO_MEMORY) ok = no_memory(&r);
        else if (status != TC_DECIDED_ADMITTED) {
            char message[sizeof error->message];
            snprintf(message, sizeof message, status == TC_DECIDED_INTERRUPTED ?
                         "the contextual template for %s nests at most 4096 deep" :
                         "incompatible sorts in the contextual template for %s",
                     tc_program_rule_name(p, bad_rule));
            ok = fail(&r, 1, 1, message);
        }
    }
    if (ok && goal_form && d->judgments) {
        ProgramView program = tc_program_view(p);
        ok = judgment_question(&r, t, &program, d, goal_form);
    }
    if (ok && region && region->count < 2)
        ok = fail(&r, region->line, region->column, "a region is written (region NAME ...), naming a transform at least");
    if (ok && region) {
        for (uint32_t i = 1; ok && i < region->count; i++) {
            const Form *w = item_of(&r, region, i);
            uint32_t found = UINT32_MAX;
            for (uint32_t k = 0; (w->kind == F_SYMBOL || w->kind == F_STRING) && k < tc_program_rules(p); k++)
                if (spelled(tc_program_rule_name(p, k), word_text(&r, w), w->length)) found = k;
            if (found == UINT32_MAX) { ok = fail(&r, w->line, w->column, "no transform has this name"); break; }
            uint32_t *g = realloc(d->region, (d->regions + 1) * sizeof *g);
            if (!g) { ok = no_memory(&r); break; }
            d->region = g;
            d->region[d->regions++] = found;
        }
    }
    if (ok && d->judgments) {
        d->judgments->doubles = r.doubles;
        d->judgments->collections = r.collections;
        ProgramView formation = tc_program_view(p);
        judgment_find_first_order(d->judgments, t, &formation);
        if (r.binder && !(d->judgments->binder = judgment_word(r.binder))) ok = no_memory(&r);
    }
    if (t->failed) {   /* whatever seems wrong in the text, a term could not be made */
        error->message[0] = 0;
        ok = no_memory(&r);
    }
    scope_free(&atoms);
    free(top); free(r.form); free(r.item); free(r.bytes); term_reading_free(&r.reading);
    if (!ok) {
        tc_program_free(p);
        free(d->region);
        d->region = NULL;
        tc_judgments_free(d->judgments);
        d->judgments = NULL;
        return NULL;
    }
    return p;
}

TcProgram *tc_read_program(TcTerms *t, const char *text, size_t length,
                           TcDeclarations *d, TcSyntaxError *error) {
    return read_program(t, text, length, d, error, false, false, NULL);
}

TcProgram *tc_read_session_state(TcTerms *t, const char *text, size_t length,
                                 TcDeclarations *d, TcSyntaxError *error, TcTerm *projection) {
    *projection = 0;
    return read_program(t, text, length, d, error, false, false, projection);
}

TcProgram *tc_read_program_for_rule_comparison(TcTerms *t, const char *text, size_t length,
                                               TcDeclarations *d, TcSyntaxError *error) {
    return read_program(t, text, length, d, error, true, false, NULL);
}

TcJudgmentSession *tc_transform_tables(TcProgram *executor, const TcInterpretation *how,
                                        const char *text, size_t length, TcSyntaxError *error) {
    TcDeclarations d;
    TcProgram *catalog = read_program(tc_program_terms(executor), text, length, &d, error, false, true, NULL);
    if (!catalog) return NULL;
    TcJudgmentSession *tables = NULL;
    int status = 0;
    if (d.judgments && d.judgments->nmodes && d.judgments->check_formation) {
        tables = calloc(1, sizeof *tables);
        if (tables) {
            tables->program = d.judgments;
            tables->declared = d.judgments->contexts;
            tables->store = catalog;
            tables->executor = executor;
            tables->how = *how;
            tables->display.initial = catalog;
            tables->checks = true;
            tables->proofs = d.judgments->proofs;
            session_look(tables);
            tables = session_attach(tables, &status);
        }
    } else {
        error->line = error->column = 1;
        snprintf(error->message, sizeof error->message, "a typed session needs judgment ports");
    }
    if (!tables) {
        tc_program_free(catalog);
        tc_judgments_free(d.judgments);
    }
    return tables;
}

void tc_transform_tables_free(TcJudgmentSession *tables) {
    if (!tables) return;
    TcProgram *catalog = tables->store;
    TcJudgments *ports = tables->program;
    tc_judgment_session_close(tables);
    tc_judgments_free(ports);
    tc_program_free(catalog);
}
