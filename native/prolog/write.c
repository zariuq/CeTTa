#include "foreign.h"
#include "internal.h"

typedef struct {
    Pl *p;
    const PlStyle *style;
    PlText *out;
    Stream *stream; /* takes a long text piece by piece */
    Vars vars;
    PlMap names, attributed;
    int last; /* the character before the next token, 0 after a delimiter */
    bool prefix, minus, spaced, finite, partial, truncated;
    Term **path;
    size_t depth, cap;
} Writer;

char *pl_extend_text(PlText *out, size_t n) {
    while (out->cap - out->len < n)
        out->bytes = pl_grow(out->bytes, &out->cap, 1, true);
    out->len += n;
    return out->bytes + (out->len - n);
}
void pl_put(PlText *out, const char *bytes, size_t n) {
    if (n)
        memcpy(pl_extend_text(out, n), bytes, n);
}
/* A name keeps the character 0 as two bytes. */
void pl_put_text(PlText *out, const char *text, size_t n) {
    const char *zero;
    while ((zero = memchr(text, 0xc0, n))) {
        pl_put(out, text, (size_t)(zero - text));
        pl_put(out, "", 1);
        n -= (size_t)(zero + 2 - text);
        text = zero + 2;
    }
    pl_put(out, text, n);
}
const PlStyle pl_canonical_style = {.quoted = true,
                                    .ignore_ops = true,
                                    .plain_braces = true,
                                    .ascii = true,
                                    .letters = true,
                                    .priority = 1200};
/* The fewest digits that denote the number, in a notation with an exponent
 * if more than ZEROS zeros would separate them from the point. */
void pl_float_string(double value, int zeros, char *out) {
    if (!isfinite(value)) {
        strcpy(out, isnan(value) ? "1.5NaN" : signbit(value) ? "-1.0Inf" : "1.0Inf");
        return;
    }
    char buf[60], digits[24];
    int n = 0;
    do
        snprintf(buf, sizeof(buf), "%.*e", n, fabs(value));
    while (strtod(buf, NULL) != fabs(value) && ++n < 17);
    n = 0;
    for (const char *s = buf; *s != 'e'; s++)
        if (*s != '.')
            digits[n++] = *s;
    digits[n] = 0;
    int point = atoi(strchr(buf, 'e') + 1) + 1;
    if (signbit(value))
        *out++ = '-';
    if (point > n + zeros || point < -zeros) {
        sprintf(out, "%c.%se%+03d", *digits, n > 1 ? digits + 1 : "0", point - 1);
        return;
    }
    for (int i = point > 0 ? 0 : point - 1; i < n || i <= point; i++) {
        if (i == point)
            *out++ = '.';
        *out++ = i >= 0 && i < n ? digits[i] : '0';
    }
    *out = 0;
}
void pl_number_string(Term *t, char *out) {
    if (pl_tag(t) == INTEGER)
        snprintf(out, 80, "%" PRId64, pl_i64(t));
    else
        pl_float_string(pl_f64(t), 3, out);
}
/* Canonical text has no attributes, and only the other variables get letters. */
bool pl_wants_attributes(const Pl *p, const PlStyle *style) {
    return (style->attributes || (style->letters && pl_swi(p))) && !style->attributed &&
           p->run.delays.service;
}
PlStyle pl_flagged(Pl *p, PlStyle style) {
    if (!style.letters)
        style.attributes = p->write_attributes;
    style.literal = pl_module_syntax(p, pl_syntax_module(p))->no_escapes;
    style.unicode &= !p->short_escapes;
    return style;
}
/* The second one if NAME is a pair of brackets around a single argument. */
static Name closing_bracket(Pl *p, Name name) {
    if (!strcmp(name, "{}"))
        return name + 1;
    if ((unsigned char)*name < 128 || !pl_swi(p))
        return NULL;
    bool quotes;
    int mark = pl_closing(pl_code(&name), &quotes);
    Name second = name;
    return mark >= 0 && !quotes && pl_code(&name) == mark && !*name ? second : NULL;
}
/* Does the atom need no quotes? */
bool pl_plain_name(Pl *p, Name name) {
    if (!strcmp(name, "!") || !strcmp(name, "[]") || !strcmp(name, ";") || closing_bracket(p, name))
        return true;
    if (!*name || !strcmp(name, ".") || !strncmp(name, "/*", 2))
        return false;
    const char *s = name;
    CharClass first = pl_char_class(p, pl_code(&s));
    if (first == CHAR_SOLO || first == CHAR_CONNECTOR)
        return !*s;
    if (first != CHAR_LETTER && first != CHAR_GRAPHIC)
        return false;
    while (*s) {
        int c = pl_code(&s);
        if (c >= 128 && pl_swi(p) && !pl_character_width(c))
            return false;
        CharClass next = pl_char_class(p, c);
        if (first == CHAR_LETTER ? !pl_word_class(next) : next != CHAR_GRAPHIC)
            return false;
    }
    return true;
}
static void put_char(Writer *w, char c) {
    pl_put(w->out, &c, 1);
}
/* The reader would join the next token, which starts with C, to the last
 * one: a word to a word, a symbol to a symbol, a quote to the digits of 0'c
 * or to another quoted text. After a prefix operator a bracket would open
 * its arguments, a symbol make it an operand, and a digit follow a sign. */
static bool joined(const Writer *w, int c) {
    if (!w->last)
        return false;
    if (c == '\'' || c == '"' || c == '`')
        return w->last == c || (w->last >= '0' && w->last <= '9');
    if (c == '(' && w->partial)
        return !strchr(" \t\n\r(){}[],|", w->last);
    if (c == '(' || c == '{')
        return w->prefix && (c == '(' || pl_swi(w->p));
    CharClass last = pl_char_class(w->p, w->last), next = pl_char_class(w->p, c);
    if (pl_word_class(next))
        return pl_word_class(last) || (w->minus && c >= '0' && c <= '9');
    return next == CHAR_GRAPHIC &&
           (last == CHAR_GRAPHIC || (w->prefix && pl_word_class(last)));
}
static void begin(Writer *w, int c) {
    w->spaced = joined(w, c);
    if (w->spaced)
        put_char(w, ' ');
    w->prefix = w->minus = w->partial = false;
    w->last = c;
}
static void bracket(Writer *w, Name text, size_t n) {
    Name first = text;
    begin(w, pl_code(&first));
    pl_put(w->out, text, n);
    w->last = 0;
}
static void delimiter(Writer *w, char c) {
    bracket(w, (char[]){c, 0}, 1);
    if (c == ',' && w->style->spaced)
        put_char(w, ' ');
}
static void put_text(Writer *w, Name text) {
    pl_put_text(w->out, text, strlen(text));
}
static void end(Writer *w, Name text) {
    if (!*text)
        return;
    const char *last = text + strlen(text) - 1;
    while (last > text && (*last & 0xc0) == 0x80)
        last--;
    w->last = pl_code(&last);
}
static void token(Writer *w, Name text) {
    if (!*text)
        return;
    const char *first = text;
    begin(w, pl_code(&first));
    put_text(w, text);
    end(w, text);
}
static void hexadecimal(Writer *w, char code[16], unsigned c) {
    snprintf(code, 16, !w->style->unicode ? "\\x%X\\" : c > 0xffff ? "\\U%08X" : "\\u%04X", c);
}
static void quoted(Writer *w, Name text, char quote) {
    static const char escapes[] = "\a\b\f\n\r\t\v\\";
    begin(w, quote);
    put_char(w, quote);
    for (const unsigned char *s = (const unsigned char *)text; *s; s++) {
        const char *escape = strchr(escapes, *s);
        int control = *s < 32 || *s == 127           ? *s
                      : *s == 0xc0 && s[1] == 0x80   ? 0
                      : *s == 0xc2 && s[1] < 0xa0    ? s[1]
                                                     : -1;
        if (w->style->literal) {
            if (*s == quote)
                put_char(w, quote);
            put_char(w, control ? (char)*s : 0);
            s += !control;
        } else if (*s == quote || (*s == '\'' && !pl_swi(w->p))) {
            put_char(w, '\\');
            put_char(w, (char)*s);
        } else if (escape) {
            put_char(w, '\\');
            put_char(w, "abfnrtv\\"[escape - escapes]);
        } else if (*s >= 0xc2 && w->stream && !pl_writable(w->stream, 0x10ffff)) {
            const char *at = (const char *)s;
            uint32_t c = (uint32_t)pl_code(&at);
            char code[16];
            if (pl_writable(w->stream, c)) {
                pl_utf8(code, c);
                pl_put(w->out, code, strlen(code));
            } else {
                hexadecimal(w, code, c);
                pl_put(w->out, code, strlen(code));
            }
            s = (const unsigned char *)at - 1;
        } else if (control >= 0) {
            char code[16];
            if (!control && pl_swi(w->p))
                strcpy(code, "\\0\\");
            else
                hexadecimal(w, code, (unsigned)control);
            pl_put(w->out, code, strlen(code));
            s += *s >= 0xc0;
        } else
            put_char(w, (char)*s);
    }
    put_char(w, quote);
}
/* A name with characters that the stream cannot take, or beyond ASCII where
 * only ASCII is wanted. That does not concern the symbols that Unicode
 * reserves for the syntax of formal languages, nor a pair of brackets. */
static bool foreign(Writer *w, Name name) {
    bool ascii = w->style->ascii && !closing_bracket(w->p, name);
    while (*name) {
        int c = pl_code(&name);
        if (c > 127 && ((ascii && !pl_has_property(c, "Pattern_Syntax")) ||
                        (w->stream && !pl_writable(w->stream, (uint32_t)c))))
            return true;
    }
    return false;
}
/* The first and the last characters of a text that is too long. */
static Name shortened(Writer *w, Name text) {
    if (!w->style->longest)
        return text;
    size_t most = w->style->longest - 1, n = 0;
    for (Name s = text; *s; n++)
        pl_code(&s);
    if (n <= most)
        return text;
    w->truncated = true;
    Name head = text, tail = text;
    for (size_t i = 0; i < most - most / 2; i++)
        pl_code(&head);
    for (size_t i = 0; i < n - most / 2; i++)
        pl_code(&tail);
    size_t before = (size_t)(head - text), after = strlen(tail);
    char *out = pl_raw(&w->p->scratch, before + sizeof("…") + after);
    memcpy(out, text, before);
    memcpy(out + before, "…", sizeof("…") - 1);
    memcpy(out + before + sizeof("…") - 1, tail, after + 1);
    return out;
}
static void spelling(Writer *w, Name name) {
    if (pl_swi(w->p) && !strcmp(name, PL_DICT)) {
        token(w, w->style->quoted ? name : "dict");
        return;
    }
    name = shortened(w, name);
    /* SWI's empty list is another constant than the atom '[]'. */
    if (w->style->quoted &&
        ((pl_swi(w->p) && !strcmp(name, "[]")) || !pl_plain_name(w->p, name) || foreign(w, name)))
        quoted(w, name, '\'');
    else
        token(w, name);
}
/* Pending output is a stack of tokens and terms. List spines, arbitrary
 * arity and canonical notation use the same stack. Only a back edge of a
 * rational term may be elided. Repeated finite subterms are printed fully. */
typedef enum { TERM, TOKEN, COLON, PREFIX, INFIX, POSTFIX, BEFORE_BLOCK, TAIL, POP, CLOSE } PrintOp;
typedef struct {
    PrintOp op;
    Term *term;
    Name text;
    int priority;
    size_t depth;
} Print;
/* Keep the leftmost supplied name for each free variable, including
 * aliases created while solving a query. The index lasts one rendering. */
static bool named(const Variable *v) {
    return v->uses == 0 || strcmp(v->name, "_");
}
static void index_names(Writer *w) {
    if (w->vars.len < 16)
        return;
    for (size_t i = 0; i < w->vars.len; i++) {
        Variable *v = &w->vars.items[i];
        Term *t = deref(v->var);
        if (pl_tag(t) == VARIABLE && named(v) && !pl_lookup(&w->names, t))
            pl_remember(w->p, &w->names, t, v);
    }
}
static Variable *name_of(Writer *w, Term *t) {
    if (w->names.cap)
        return pl_lookup(&w->names, t);
    for (size_t i = 0; i < w->vars.len; i++) {
        Variable *v = &w->vars.items[i];
        if (named(v) && deref(v->var) == t)
            return v;
    }
    return NULL;
}
/* What stands behind a variable between braces. Inside of it the variable is
 * written without. */
typedef struct {
    Term *items; /* a list, or dots, or none if they are not written */
    bool open;
} Attributes;
static Attributes *attributes_of(Writer *w, Term *x) {
    if (!w->attributed.cap || pl_tag(x) != VARIABLE || name_of(w, x))
        return NULL;
    Attributes *a = pl_lookup(&w->attributed, x);
    return a && !a->open && !has(a->items, "none", 0) ? a : NULL;
}
static void index_attributes(Writer *w) {
    for (Term *l = w->style->attributed; l && pl_is_cell(w->p, l); l = arg(l, 1)) {
        Term *x = arg(arg(l, 0), 0);
        if (pl_tag(x) != VARIABLE)
            continue;
        Attributes *a = pl_raw(&w->p->scratch, sizeof(*a));
        *a = (Attributes){.items = arg(arg(l, 0), 1)};
        pl_remember(w->p, &w->attributed, x, a);
    }
}
static bool leaf(Writer *w, Term *x) {
    Pl *p = w->p;
    char buf[80];
    switch (pl_tag(x)) {
    case VARIABLE: {
        Variable *v = name_of(w, x);
        if (v) {
            token(w, v->name);
            return true;
        }
        uint64_t id = pl_variable_id(x), index = id - p->labels.first;
        if (index < p->labels.count && p->labels.items[index])
            id = p->labels.items[index];
        snprintf(buf, sizeof(buf), id & PL_NUMBERED ? "_%" PRIu64 : "_G%" PRIu64, id & ~PL_NUMBERED);
        token(w, buf);
        return true;
    }
    case PL_NIL:
        delimiter(w, '[');
        put_char(w, ']');
        return true;
    case PL_OPAQUE: {
        const Atom *leaf = pl_leaf_atom(x);
        char text[40];
        if (atom_is_structural(leaf))
            atom_structural_display(leaf, text, sizeof(text));
        else
            snprintf(text, sizeof(text), "<py>(%p)", cetta_foreign_python_value(leaf));
        token(w, text);
        return true;
    }
    case PL_TEXT_STRING: {
        Name text = shortened(w, pl_string_spelling(p, x));
        if (w->style->quoted)
            quoted(w, text, '"');
        else
            token(w, text);
        return true;
    }
    case FUNCTOR: spelling(w, pl_name(x)); return true;
    case PL_NULLARY:
        spelling(w, pl_name(x));
        delimiter(w, '(');
        put_char(w, ')');
        return true;
    case REAL:
        if (w->style->float_format) {
            PlText text = {0};
            bool ok = pl_format_number(p, &text, w->style->float_format, x);
            pl_put(&text, "", 1);
            token(w, text.bytes);
            pl_drop(text.bytes);
            return ok;
        }
        /* fallthrough */
    case INTEGER:
        pl_number_string(x, buf);
        token(w, buf);
        return true;
    default: token(w, pl_exact_text(p, pl_leaf_atom(x), p->heap)); return true;
    }
}
static const Operator *writer_op(Writer *w, Term *x) {
    unsigned arity = pl_arity(x);
    if (w->style->ignore_ops || !arity || arity > 3)
        return NULL;
    Name module = w->style->module, name = pl_name(x);
    if (pl_swi(w->p) && !strcmp(name, "{}") && arity >= 2 && has(arg(x, 0), "{}", 1)) {
        if (arity == 3)
            return pl_operator(w->p, module, name, PL_INFIX);
        const Operator *post = pl_operator(w->p, module, name, PL_POSTFIX);
        return post ? post : pl_operator(w->p, module, name, PL_PREFIX);
    }
    if (arity > 2)
        return NULL;
    /* A name can be a prefix and a postfix operator. The prefix form is written. */
    const Operator *op = pl_operator(w->p, module, name, arity == 2 ? PL_INFIX : PL_PREFIX);
    return op || arity == 2 ? op : pl_operator(w->p, module, name, PL_POSTFIX);
}
static bool operator_atom(Writer *w, Term *x) {
    return is_atom(x) && !pl_is_nil(w->p, x) && pl_is_operator(w->p, w->style->module, pl_name(x));
}
static int operand_priority(Writer *w, Term *x, const Operator *op, unsigned side) {
    if (operator_atom(w, x))
        return -1;
    const Operator *child = writer_op(w, x);
    if (child && !side && op->spec[0] == 'y' && child->priority == op->priority &&
        child->spec[pl_arity(x)] == 'y')
        return op->priority - 1;
    if (!pl_swi(w->p) && !strcmp(op->name, "-") && op->spec[0] == 'f' &&
        ((pl_tag(x) == INTEGER && pl_i64(x) >= 0) ||
         (pl_tag(x) == PL_BIGINT && *pl_big_text(x) != '-') ||
         (pl_tag(x) == REAL && !signbit(pl_f64(x))) || (child && child->spec[0] != 'f')))
        return -1;
    return op->priority - (op->spec[side] == 'x');
}
bool pl_variable_name(Pl *p, Name name) {
    if (!*name || pl_char_class(p, pl_code(&name)) != CHAR_CAPITAL)
        return false;
    while (*name)
        if (!pl_word_class(pl_char_class(p, pl_code(&name))))
            return false;
    return true;
}
/* A term '$VAR'(X) that stands for a variable. SWI also takes a name for X,
 * and a negative number for a subterm that the term contains again. */
static bool numbered_variable(Writer *w, Term *x) {
    if (!w->style->numbervars || !has(x, "$VAR", 1))
        return false;
    Term *t = arg(x, 0);
    if (pl_tag(t) == INTEGER && (pl_i64(t) >= 0 || pl_swi(w->p))) {
        char name[40];
        uint64_t n = (uint64_t)pl_i64(t);
        if (pl_i64(t) < 0)
            snprintf(name, sizeof(name), "S_%" PRIu64, -n);
        else {
            int len = snprintf(name, sizeof(name), "%c", (int)('A' + n % 26));
            if (n >= 26)
                snprintf(name + len, sizeof(name) - (size_t)len, "%" PRIu64, n / 26);
        }
        token(w, name);
        return true;
    }
    if (!pl_swi(w->p) || !is_atom(t))
        return false;
    if (!pl_variable_name(w->p, pl_name(t)))
        return false;
    token(w, pl_name(t));
    return true;
}
bool pl_dict_key(Term *t) {
    int64_t most = INT64_C(1) << 55;
    return is_atom(t) || pl_tag(t) == PL_NIL ||
           (pl_tag(t) == INTEGER && pl_i64(t) >= -most && pl_i64(t) < most);
}
static bool is_dict(Writer *w, Term *t) {
    if (!pl_swi(w->p) || strcmp(pl_name(t), PL_DICT) || pl_arity(t) % 2 == 0)
        return false;
    for (unsigned i = 2; i < pl_arity(t); i += 2)
        if (!pl_dict_key(arg(t, i)) ||
            (i > 2 && pl_compare(w->p, arg(t, i - 2), arg(t, i)) >= 0))
            return false;
    return true;
}
static bool write_value(Writer *w, Term *root, int max) {
    const PlStyle *style = w->style;
    bool lists = !style->no_lists && (!style->ignore_ops || pl_swi(w->p));
    size_t deepest = !style->depth ? SIZE_MAX : style->depth < 0 ? 0 : (size_t)style->depth;
    bool ok = true;
    Print *todo = NULL;
    size_t n = 0, cap = 0;
    if (!pl_arity(root) && deepest && max >= 0 && !attributes_of(w, root))
        return leaf(w, root);
    bool cyclic = !w->finite && !pl_acyclic(w->p, root);
#define TOKEN_PUSH(s) PUSH_TEMP(todo, n, cap, ((Print){.op = TOKEN, .text = (s)}))
#define TERM_PUSH(t, k, d)                                                                         \
    PUSH_TEMP(todo, n, cap, ((Print){.op = TERM, .term = (t), .priority = (k), .depth = (d)}))
    TERM_PUSH(root, max, 1);
    while (n && ok) {
        Print item = todo[--n];
        if (w->stream && w->out->len >= 1u << 16)
            pl_send(w->stream, w->out);
        switch (item.op) {
        case TOKEN:
            if (*item.text == ',')
                delimiter(w, ',');
            else
                bracket(w, item.text, strlen(item.text));
            continue;
        case COLON:
            token(w, ":");
            w->partial = true;
            continue;
        case POP: w->depth--; continue;
        case CLOSE:
            bracket(w, "}", 1);
            ((Attributes *)pl_lookup(&w->attributed, item.term))->open = false;
            continue;
        case PREFIX:
            spelling(w, item.text);
            w->prefix = true;
            w->minus = !strcmp(item.text, "-");
            continue;
        case INFIX:
            if (!strcmp(item.text, "|") && !pl_swi(w->p)) {
                put_text(w, " | ");
                w->last = 0;
            } else if (!strcmp(item.text, ",") || !strcmp(item.text, "|")) {
                delimiter(w, *item.text);
                if (*item.text == '|' && w->style->spaced)
                    put_char(w, ' ');
            } else {
                if (!strcmp(item.text, ".") && pl_swi(w->p))
                    token(w, item.text);
                else
                    spelling(w, item.text);
                /* As much space after the operator as before it. */
                if (w->spaced) {
                    put_char(w, ' ');
                    w->last = 0;
                }
            }
            continue;
        case POSTFIX: spelling(w, item.text); continue;
        case BEFORE_BLOCK:
            /* A brace touching a tag would start a dictionary. */
            put_char(w, ' ');
            w->last = 0;
            continue;
        case TERM:
        case TAIL: break;
        }
        Term *x = deref(item.term);
        if (item.op == TAIL) {
            if (pl_is_nil(w->p, x))
                continue;
            if (item.depth >= deepest) {
                put_text(w, "|…");
                w->truncated = true;
                continue;
            }
            if (!pl_is_cell(w->p, x)) {
                delimiter(w, '|');
                TERM_PUSH(x, 999, item.depth + 1);
                continue;
            }
        } else if (item.depth > deepest) {
            begin(w, '.');
            put_text(w, "…");
            w->last = 0;
            w->truncated = true;
            continue;
        }
        /* Text that a hook has written for a term, or before it declined it. */
        if (style->portrayed && (has(x, "$portrayed", 1) || has(x, "$portrayed", 2))) {
            Name text = pl_string_spelling(w->p, arg(x, 0));
            put_text(w, text);
            if (*text)
                w->prefix = w->minus = false;
            end(w, text);
            if (pl_arity(x) == 1)
                continue;
            x = arg(x, 1);
        }
        if (!pl_arity(x)) {
            if (item.priority < 0)
                delimiter(w, '(');
            ok = leaf(w, x);
            if (item.priority < 0)
                delimiter(w, ')');
            Attributes *a = attributes_of(w, x);
            if (a && !pl_is_cell(w->p, a->items))
                bracket(w, "{…}", strlen("{…}"));
            else if (a) {
                a->open = true;
                bracket(w, "{", 1);
                PUSH_TEMP(todo, n, cap, ((Print){.op = CLOSE, .term = x}));
                size_t first = n;
                for (Term *l = a->items; pl_is_cell(w->p, l); l = arg(l, 1)) {
                    if (n > first)
                        TOKEN_PUSH(",");
                    TERM_PUSH(raw_arg(l, 0), 999, item.depth + 1);
                }
                for (size_t last = n; last > first + 1; ++first) {
                    Print swapped = todo[--last];
                    todo[last] = todo[first];
                    todo[first] = swapped;
                }
            }
            continue;
        }
        if (cyclic) {
            bool back = false;
            for (size_t i = 0; i < w->depth; i++)
                if (w->path[i] == x) {
                    back = true;
                    break;
                }
            if (back) {
                put_text(w, item.op == TAIL ? "|..." : "...");
                continue;
            }
            PUSH_TEMP(w->path, w->depth, w->cap, x);
            PUSH_TEMP(todo, n, cap, ((Print){.op = POP}));
        }
        if (numbered_variable(w, x))
            continue;
        bool pair = pl_is_cell(w->p, x);
        if (pair && lists && !style->dotlists) {
            if (item.op == TAIL)
                delimiter(w, ',');
            else {
                delimiter(w, '[');
                TOKEN_PUSH("]");
            }
            PUSH_TEMP(todo, n, cap,
                      ((Print){.op = TAIL, .term = raw_arg(x, 1), .depth = item.depth + 1}));
            TERM_PUSH(raw_arg(x, 0), 999, item.depth + 1);
            continue;
        }
        Name name = pl_name(x);
        Name closing = style->plain_braces || pl_arity(x) != 1 ? NULL : closing_bracket(w->p, name);
        if (closing) {
            bracket(w, name, (size_t)(closing - name));
            TOKEN_PUSH(closing);
            TERM_PUSH(raw_arg(x, 0), 1200, item.depth + 1);
            continue;
        }
        if (is_dict(w, x)) {
            TOKEN_PUSH("}");
            for (unsigned i = pl_arity(x) - 1; i; i -= 2) {
                TERM_PUSH(raw_arg(x, i - 1), 999, item.depth + 1);
                PUSH_TEMP(todo, n, cap, ((Print){.op = COLON}));
                TERM_PUSH(raw_arg(x, i), 999, item.depth + 1);
                if (i > 2)
                    TOKEN_PUSH(",");
            }
            TOKEN_PUSH("{");
            TERM_PUSH(raw_arg(x, 0), 1200, item.depth + 1);
            continue;
        }
        const Operator *op = writer_op(w, x);
        if (op) {
            if (op->priority > item.priority) {
                delimiter(w, '(');
                TOKEN_PUSH(")");
            }
            bool block = pl_swi(w->p) && !strcmp(name, "{}") && pl_arity(x) >= 2 &&
                         has(arg(x, 0), "{}", 1);
            unsigned arity = pl_arity(x) - block;
            bool left = op->spec[0] != 'f', right = op->spec[arity] != 'f';
            if (right) {
                Term *operand = arg(x, pl_arity(x) - 1);
                TERM_PUSH(operand, operand_priority(w, operand, op, arity), item.depth + 1);
            }
            if (block)
                TERM_PUSH(arg(x, 0), 1200, item.depth + 1);
            else
                PUSH_TEMP(todo, n, cap,
                          ((Print){.op = !left ? PREFIX : right ? INFIX : POSTFIX, .text = op->name}));
            if (left) {
                Term *operand = arg(x, block ? 1 : 0);
                if (pl_swi(w->p) && !strcmp(name, "{}") &&
                    (is_atom(operand) || pl_tag(operand) == VARIABLE))
                    PUSH_TEMP(todo, n, cap, ((Print){.op = BEFORE_BLOCK}));
                TERM_PUSH(operand, operand_priority(w, operand, op, 0), item.depth + 1);
            }
            continue;
        }
        if (pair && style->dotlists)
            token(w, ".");
        else
            spelling(w, name);
        delimiter(w, '(');
        TOKEN_PUSH(")");
        for (unsigned i = pl_arity(x); i; i--) {
            TERM_PUSH(raw_arg(x, i - 1), 999, item.depth + 1);
            if (i > 1)
                TOKEN_PUSH(",");
        }
    }
#undef TERM_PUSH
#undef TOKEN_PUSH
    pl_drop(todo);
    pl_drop(w->path);
    return ok;
}
/* A term that contains itself is written as @(Template, Equations), in finite
 * terms with a variable for each subterm that must be named. The candidates
 * are the subterms met more than once, in the order in which they are met
 * again. One of them stays in its place unless it would then contain itself. */
typedef struct {
    Term *term, *copy, *name;
    enum { ONCE, UNDECIDED, IN_PLACE, NAMED } use;
    size_t reached;
} Node;
typedef struct {
    size_t node;
    unsigned next;
} Visit;
static size_t node_of(PlMap *places, Term *t) {
    return (size_t)(uintptr_t)pl_lookup(places, t) - 1;
}
static bool contains_itself(PlMap *places, Node *nodes, size_t start, size_t round) {
    size_t *todo = NULL, n = 0, cap = 0;
    bool found = false;
    PUSH_TEMP(todo, n, cap, start);
    while (n && !found) {
        Term *t = nodes[todo[--n]].term;
        for (unsigned i = 0; i < pl_arity(t) && !found; i++) {
            Term *x = arg(t, i);
            size_t k = pl_arity(x) ? node_of(places, x) : start;
            if (!pl_arity(x) || nodes[k].reached == round)
                continue;
            nodes[k].reached = round;
            if (k == start)
                found = true;
            else if (nodes[k].use == ONCE || nodes[k].use == IN_PLACE)
                PUSH_TEMP(todo, n, cap, k);
        }
    }
    pl_drop(todo);
    return found;
}
static Term *finite_terms(Writer *w, Term *root) {
    Pl *p = w->p;
    PlMap places = {0};
    Node *nodes = NULL;
    Visit *path = NULL;
    size_t count = 0, node_cap = 0, depth = 0, path_cap = 0;
    size_t *again = NULL, repeated = 0, again_cap = 0;
    PUSH_TEMP(nodes, count, node_cap, ((Node){.term = root}));
    pl_remember(p, &places, root, (void *)(uintptr_t)count);
    PUSH_TEMP(path, depth, path_cap, ((Visit){0, 0}));
    while (depth) {
        Visit *v = &path[depth - 1];
        Term *t = nodes[v->node].term;
        if (v->next == pl_arity(t)) {
            depth--;
            continue;
        }
        Term *x = arg(t, v->next++);
        if (!pl_arity(x))
            continue;
        size_t k = node_of(&places, x);
        if (k != SIZE_MAX) {
            if (nodes[k].use == ONCE) {
                nodes[k].use = UNDECIDED;
                PUSH_TEMP(again, repeated, again_cap, k);
            }
            continue;
        }
        PUSH_TEMP(path, depth, path_cap, ((Visit){count, 0}));
        PUSH_TEMP(nodes, count, node_cap, ((Node){.term = x}));
        pl_remember(p, &places, x, (void *)(uintptr_t)count);
    }
    pl_drop(path);
    unsigned names = 0;
    for (size_t i = 0; i < repeated; i++) {
        Node *k = &nodes[again[i]];
        k->use = contains_itself(&places, nodes, again[i], i + 1) ? NAMED : IN_PLACE;
        if (k->use != NAMED)
            continue;
        k->name = variable(p);
        if (w->style->numbervars) {
            char name[24];
            snprintf(name, sizeof(name), "S_%u", ++names);
            PUSH_TEMP(w->vars.items, w->vars.len, w->vars.cap,
                      ((Variable){intern(p, name), k->name, 0}));
        }
    }
    for (size_t i = 0; i < count; i++)
        nodes[i].copy = pl_named(p, pl_name(nodes[i].term), pl_arity(nodes[i].term));
    for (size_t i = 0; i < count; i++)
        for (unsigned j = 0; j < pl_arity(nodes[i].term); j++) {
            Term *x = arg(nodes[i].term, j);
            Node *k = pl_arity(x) ? &nodes[node_of(&places, x)] : NULL;
            *pl_arg_slot(nodes[i].copy, j) = !k ? x : k->use == NAMED ? k->name : k->copy;
        }
    Term *equations = nil(p);
    for (size_t i = repeated; i; i--) {
        Node *k = &nodes[again[i - 1]];
        if (k->use == NAMED)
            equations = cons(p, binary(p, "=", k->name, k->copy), equations);
    }
    Term *result = binary(p, "@", nodes->use == NAMED ? nodes->name : nodes->copy, equations);
    pl_drop(nodes);
    pl_drop(again);
    return result;
}
/* A letter for each variable that occurs more than once, _ for the others. */
static void letter_names(Writer *w, Term *root) {
    PlMap places = {0};
    Term **todo = NULL;
    size_t n = 0, cap = 0;
    PUSH_TEMP(todo, n, cap, root);
    while (n) {
        Term *x = deref(todo[--n]);
        for (unsigned i = pl_arity(x); i; i--)
            PUSH_TEMP(todo, n, cap, raw_arg(x, i - 1));
        if (pl_tag(x) != VARIABLE || (w->attributed.cap && pl_lookup(&w->attributed, x)))
            continue;
        size_t k = node_of(&places, x);
        if (k != SIZE_MAX)
            w->vars.items[k].uses++;
        else {
            PUSH_TEMP(w->vars.items, w->vars.len, w->vars.cap, ((Variable){"_", x, 1}));
            pl_remember(w->p, &places, x, (void *)(uintptr_t)w->vars.len);
        }
    }
    pl_drop(todo);
    unsigned letters = 0;
    for (size_t i = 0; i < w->vars.len; i++) {
        if (w->vars.items[i].uses > 1) {
            char name[24];
            snprintf(name, sizeof(name), letters < 26 ? "%c" : "%c%u", 'A' + letters % 26,
                     letters / 26);
            w->vars.items[i].name = intern(w->p, name);
            letters++;
        }
        w->vars.items[i].uses = 0;
    }
}
static bool write_all(Writer *w, Term *t, int max) {
    Pl *p = w->p;
    ArenaMark saved = arena_mark(&p->scratch);
    t = deref(t);
    w->finite = pl_swi(p);
    if (pl_swi(p) && pl_arity(t) && (!w->style->depth || w->style->no_cycles) &&
        !pl_acyclic(p, t)) {
        if (w->style->no_cycles)
            return pl_domain(p, "cyclic_term", t);
        t = finite_terms(w, t);
    }
    index_attributes(w);
    if (w->style->letters)
        letter_names(w, t);
    index_names(w);
    bool ok = write_value(w, t, max);
    pl_drop(w->vars.items);
    arena_reset(&p->scratch, saved);
    return ok;
}
bool pl_write(Pl *p, PlText *out, Stream *stream, Term *t, const PlStyle *style) {
    Writer w = {.p = p, .style = style, .out = out, .stream = stream};
    for (size_t i = 0; style->names && i < style->names->len; i++)
        PUSH_TEMP(w.vars.items, w.vars.len, w.vars.cap, style->names->items[i]);
    int max = style->priority;
    if (style->partial && stream) {
        w.last = stream->last;
        w.partial = true;
        /* An operator by itself, as an operand. */
        if (max != 999 && max != 1200 && operator_atom(&w, deref(t)))
            max = -1;
    }
    if (!write_all(&w, t, max))
        return false;
    if (style->full_stop) {
        begin(&w, '.');
        put_text(&w, style->new_line ? "." : ". ");
    }
    if (style->new_line)
        put_char(&w, '\n');
    return !style->truncated ||
           unify(p, style->truncated, atom(p, w.truncated ? "true" : "false"));
}
void pl_bindings(Pl *p, FILE *out) {
    static const PlStyle style = {.quoted = true, .priority = 699};
    PlText text = {0};
    PlMap names = {0};
    ArenaMark saved = arena_mark(&p->scratch);
    Term *parts = pl_open_answer(p, true);
    Writer w = {.p = p, .style = &style, .out = &text, .vars = p->run.vars};
    index_names(&w);
    names = w.names;
    for (size_t i = 0; i < p->run.vars.len; i++) {
        Variable *v = &p->run.vars.items[i];
        if (!strcmp(v->name, "_"))
            continue;
        w = (Writer){.p = p, .style = &style, .out = &text, .vars = p->run.vars, .names = names};
        Term *t = deref(v->var);
        if (pl_tag(t) == VARIABLE && name_of(&w, t) == v)
            continue;
        if (text.len)
            put_text(&w, ", ");
        put_text(&w, v->name);
        put_text(&w, " = ");
        write_value(&w, t, 699);
    }
    if (parts) {
        Term *goals = arg(parts, 1), *condition = arg(parts, 2);
        while (pl_is_cell(p, goals)) {
            w = (Writer){.p = p, .style = &style, .out = &text, .vars = p->run.vars, .names = names};
            if (text.len)
                put_text(&w, ", ");
            write_value(&w, arg(goals, 0), 999);
            goals = arg(goals, 1);
        }
        if (!has(condition, "true", 0)) {
            w = (Writer){.p = p, .style = &style, .out = &text, .vars = p->run.vars, .names = names};
            if (text.len)
                put_text(&w, ", ");
            write_value(&w, condition, 999);
        }
    }
    if (!text.len)
        pl_put(&text, "true", 4);
    fwrite(text.bytes, 1, text.len, out);
    pl_drop(text.bytes);
    arena_reset(&p->scratch, saved);
}
