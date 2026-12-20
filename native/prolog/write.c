#include "internal.h"

typedef enum { SEPARATOR, WORD, GRAPHIC, QUOTED } TokenClass;
typedef struct {
    Pl *p;
    TokenClass last;
    bool prefix;
    PlMap *names;
    FILE *out;
    size_t written;
    bool quoted, canonical, numbervars;
    Term **path;
    size_t depth, cap;
} Writer;
void pl_number_string(Term *t, char *out) {
    if (pl_tag(t) == INTEGER) {
        snprintf(out, 80, "%" PRId64, pl_i64(t));
        return;
    }
    if (!isfinite(pl_f64(t))) {
        strcpy(out, isnan(pl_f64(t)) ? "1.5NaN" : signbit(pl_f64(t)) ? "-1.0Inf" : "1.0Inf");
        return;
    }
    char buf[60];
    for (int precision = 1; precision <= 17; precision++) {
        snprintf(buf, sizeof(buf), "%.*g", precision, pl_f64(t));
        if (strtod(buf, NULL) == pl_f64(t))
            break;
    }
    char *e = strchr(buf, 'e');
    if (strchr(buf, '.'))
        strcpy(out, buf);
    else if (e) {
        *e = 0;
        snprintf(out, 80, "%s.0e%s", buf, e + 1);
    } else
        snprintf(out, 80, "%s.0", buf);
}
static bool bare(Name name) {
    if (!strcmp(name, "!") || !strcmp(name, "[]") || !strcmp(name, "{}") || !strcmp(name, ";"))
        return true;
    if (!*name || !strcmp(name, ".") || !strncmp(name, "/*", 2))
        return false;
    const unsigned char *s = (const unsigned char *)name;
    if (pl_small_letter(*s)) {
        while (pl_word_byte(*s))
            s++;
    } else {
        while (pl_graphic(*s))
            s++;
    }
    return !*s;
}
static void emit_char(Writer *w, int c) {
    if (fputc(c, w->out) != EOF)
        w->written++;
}
static void emit_text(Writer *w, Name text) {
    w->written += fwrite(text, 1, strlen(text), w->out);
}
static void count_output(Writer *w, int bytes) {
    if (bytes > 0)
        w->written += (size_t)bytes;
}
/* Separate only tokens that the reader could otherwise join. An opening
 * parenthesis immediately following a prefix would turn it into a functor. */
static void begin_token(Writer *w, TokenClass kind) {
    if ((kind != SEPARATOR && w->last == kind) || (kind == QUOTED && w->last == WORD))
        emit_char(w, ' ');
    w->last = kind;
    w->prefix = false;
}
static void delimiter(Writer *w, int c) {
    if (c == '(' && w->prefix)
        emit_char(w, ' ');
    begin_token(w, SEPARATOR);
    emit_char(w, c);
}
static void emit_name(Writer *w, Name name) {
    const char *zero;
    while ((zero = strstr(name, "\xc0\x80"))) {
        w->written += fwrite(name, 1, (size_t)(zero - name), w->out);
        emit_char(w, 0);
        name = zero + 2;
    }
    emit_text(w, name);
}
static void quoted_name(Writer *w, Name name, char delimiter) {
    begin_token(w, QUOTED);
    emit_char(w, delimiter);
    for (const unsigned char *s = (const unsigned char *)name; *s; s++) {
        const char *escapes = "\a\b\f\n\r\t\v\\'";
        const char *escape = strchr(escapes, *s);
        if (*s == '"' && delimiter == '"') {
            emit_char(w, '\\');
            emit_char(w, '"');
        } else if (escape) {
            emit_char(w, '\\');
            emit_char(w, "abfnrtv\\'"[escape - escapes]);
        } else if (*s < 32 || *s == 127)
            count_output(w, fprintf(w->out, "\\x%x\\", *s));
        else if (*s == 0xc0 && s[1] == 0x80) {
            emit_text(w, "\\x0\\");
            s++;
        } else
            emit_char(w, *s);
    }
    emit_char(w, delimiter);
}
static void spelling(Writer *w, Name name) {
    /* Another reader may classify a Unicode bracket or symbol as an
     * operator even if our reader accepts it as part of a word. */
    bool protect = pl_swi(w->p) && !strcmp(name, "[]");
    if (pl_swi(w->p) && w->quoted)
        for (const unsigned char *s = (const unsigned char *)name; *s && !protect; ++s)
            protect = *s >= 128;
    if (!w->quoted || (!protect && bare(name))) {
        if (!*name)
            return;
        unsigned char first = *name;
        begin_token(w, pl_graphic(first) ? GRAPHIC : pl_word_byte(first) ? WORD : SEPARATOR);
        emit_name(w, name);
        return;
    }
    quoted_name(w, name, '\'');
}
/* Pending output is a stack of tokens and terms. List spines, arbitrary
 * arity and canonical notation use the same stack. Only a back edge of a
 * rational term may be elided. Repeated finite subterms are printed fully. */
typedef enum { TERM, TOKEN, OPERATOR, TAIL, POP } PrintOp;
typedef struct {
    PrintOp op;
    Term *term;
    Name text;
    int priority;
} Print;
/* Keep the leftmost supplied name for each free variable, including
 * aliases created while solving a query. The index lasts one rendering. */
static bool named(Variable *v) {
    return v->uses == 0 || strcmp(v->name, "_");
}
static ArenaMark index_names(Pl *p, PlMap *names) {
    if (p->run.vars.len < 16)
        return (ArenaMark){0};
    ArenaMark saved = arena_mark(&p->scratch);
    for (size_t i = 0; i < p->run.vars.len; i++) {
        Variable *v = &p->run.vars.items[i];
        Term *t = deref(v->var);
        if (pl_tag(t) == VARIABLE && named(v) && !pl_lookup(names, t))
            pl_remember(p, names, t, v);
    }
    return saved;
}
static Variable *name_of(Writer *w, Term *t) {
    if (w->names->cap)
        return pl_lookup(w->names, t);
    for (size_t i = 0; i < w->p->run.vars.len; i++) {
        Variable *v = &w->p->run.vars.items[i];
        if (named(v) && deref(v->var) == t)
            return v;
    }
    return NULL;
}
static void leaf(Writer *w, Term *x) {
    if (pl_tag(x) == VARIABLE) {
        begin_token(w, WORD);
        Variable *v = name_of(w, x);
        if (v) {
            emit_name(w, v->name);
            return;
        }
        uint64_t id = pl_variable_id(x), index = id - w->p->labels.first;
        if (index < w->p->labels.count && w->p->labels.items[index])
            id = w->p->labels.items[index];
        count_output(w, fprintf(w->out, "_G%" PRIu64, id));
    } else if (pl_tag(x) == PL_NIL) {
        emit_text(w, "[]");
        w->last = SEPARATOR;
    } else if (pl_tag(x) == PL_BIGINT) {
        Name digits = pl_big_text(x);
        begin_token(w, *digits == '-' ? GRAPHIC : WORD);
        emit_text(w, digits);
        w->last = WORD;
    } else if (pl_tag(x) == PL_OPAQUE) {
        begin_token(w, GRAPHIC);
        emit_text(w, pl_is_reference(pl_leaf_atom(x)) ? "<clause>" : "<py_object>");
    } else if (pl_tag(x) == PL_TEXT_STRING) {
        Name name = pl_string_spelling(w->p, x);
        if (w->quoted)
            quoted_name(w, name, '"');
        else
            emit_name(w, name);
    } else if (pl_tag(x) == PL_NULLARY) {
        spelling(w, pl_name(x));
        emit_text(w, "()");
        w->last = SEPARATOR;
    } else if (pl_tag(x) == FUNCTOR)
        spelling(w, pl_name(x));
    else {
        char buf[80];
        pl_number_string(x, buf);
        begin_token(w, buf[0] == '-' ? GRAPHIC : WORD);
        emit_text(w, buf);
        w->last = WORD;
    }
}
static Operator *writer_op(Writer *w, Term *x) {
    if (w->canonical || pl_arity(x) > 2)
        return NULL;
    for (Operator *o = w->p->ops; o; o = o->next)
        if (o->name == pl_name(x) && o->priority && strlen(o->spec) == pl_arity(x) + 1)
            return o;
    return NULL;
}
static int operand_priority(Writer *w, Term *x, Operator *op, unsigned side) {
    if (is_atom(x))
        for (Operator *o = w->p->ops; o; o = o->next)
            if (o->priority && o->name == pl_name(x))
                return -1;
    Operator *child = pl_arity(x) ? writer_op(w, x) : NULL;
    if (child && !side && op->spec[0] == 'y' && child->priority == op->priority &&
        child->spec[pl_arity(x)] == 'y')
        return op->priority - 1;
    if (!strcmp(op->name, "-") && op->spec[0] == 'f' &&
        ((pl_tag(x) == INTEGER && pl_i64(x) >= 0) ||
         (pl_tag(x) == PL_BIGINT && *pl_big_text(x) != '-') ||
         (pl_tag(x) == REAL && !signbit(pl_f64(x))) || (child && child->spec[0] != 'f')))
        return -1;
    return op->priority - (op->spec[side] == 'x');
}
static void write_value(Writer *w, Term *root, int max) {
    Print *todo = NULL;
    size_t n = 0, cap = 0;
    if (!pl_arity(root)) {
        leaf(w, root);
        return;
    }
    bool cyclic = !pl_acyclic(w->p, root);
#define TOKEN_PUSH(s) PUSH_TEMP(todo, n, cap, ((Print){.op = TOKEN, .text = (s)}))
#define TERM_PUSH(t, k) PUSH_TEMP(todo, n, cap, ((Print){.op = TERM, .term = (t), .priority = (k)}))
    TERM_PUSH(root, max);
    while (n) {
        Print item = todo[--n];
        if (item.op == TOKEN) {
            delimiter(w, *item.text);
            continue;
        }
        if (item.op == OPERATOR) {
            if (!strcmp(item.text, "|")) {
                emit_text(w, " | ");
                w->last = SEPARATOR;
            } else if (!strcmp(item.text, ","))
                delimiter(w, *item.text);
            else
                spelling(w, item.text);
            w->prefix = item.priority != 0;
            continue;
        }
        if (item.op == POP) {
            w->depth--;
            continue;
        }
        Term *x = deref(item.term);
        if (item.op == TAIL) {
            if (pl_is_nil(w->p, x))
                continue;
            if (!pl_is_cell(w->p, x)) {
                delimiter(w, '|');
                TERM_PUSH(x, 999);
                continue;
            }
        }
        if (!pl_arity(x)) {
            if (item.priority < 0)
                delimiter(w, '(');
            leaf(w, x);
            if (item.priority < 0)
                delimiter(w, ')');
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
                emit_text(w, item.op == TAIL ? "|..." : "...");
                continue;
            }
            PUSH_TEMP(w->path, w->depth, w->cap, x);
            PUSH_TEMP(todo, n, cap, ((Print){.op = POP}));
        }
        if (w->numbervars && has(x, "$VAR", 1) && pl_tag(arg(x, 0)) == INTEGER &&
            pl_i64(arg(x, 0)) >= 0) {
            begin_token(w, WORD);
            int64_t number = pl_i64(arg(x, 0));
            emit_char(w, 'A' + number % 26);
            if (number >= 26)
                count_output(w, fprintf(w->out, "%" PRId64, number / 26));
            continue;
        }
        if (!w->canonical && pl_is_cell(w->p, x)) {
            if (item.op == TAIL)
                delimiter(w, ',');
            else {
                delimiter(w, '[');
                TOKEN_PUSH("]");
            }
            PUSH_TEMP(todo, n, cap, ((Print){.op = TAIL, .term = raw_arg(x, 1)}));
            TERM_PUSH(raw_arg(x, 0), 999);
            continue;
        }
        if (!w->canonical && has(x, "{}", 1)) {
            delimiter(w, '{');
            TOKEN_PUSH("}");
            TERM_PUSH(raw_arg(x, 0), 1200);
            continue;
        }
        Operator *op = writer_op(w, x);
        if (op) {
            int k = op->priority;
            if (k > item.priority) {
                delimiter(w, '(');
                TOKEN_PUSH(")");
            }
            if (op->spec[pl_arity(x)] != 'f') {
                Term *right = arg(x, pl_arity(x) - 1);
                TERM_PUSH(right, operand_priority(w, right, op, pl_arity(x)));
            }
            PUSH_TEMP(todo, n, cap, ((Print){OPERATOR, NULL, op->name, op->spec[0] == 'f'}));
            if (op->spec[0] != 'f') {
                Term *left = arg(x, 0);
                TERM_PUSH(left, operand_priority(w, left, op, 0));
            }
            continue;
        }
        spelling(w, pl_name(x));
        delimiter(w, '(');
        TOKEN_PUSH(")");
        for (unsigned i = pl_arity(x); i; i--) {
            TERM_PUSH(raw_arg(x, i - 1), 999);
            if (i > 1)
                TOKEN_PUSH(",");
        }
    }
#undef TERM_PUSH
#undef TOKEN_PUSH
    pl_drop(todo);
    pl_drop(w->path);
}
size_t pl_write(Pl *p, FILE *out, Term *term, bool quoted, bool canonical, bool numbervars) {
    PlMap names = {0};
    ArenaMark saved = index_names(p, &names);
    Writer w = {.p = p,
                .out = out,
                .names = &names,
                .quoted = quoted,
                .canonical = canonical,
                .numbervars = numbervars};
    write_value(&w, deref(term), 1200);
    if (names.cap)
        arena_reset(&p->scratch, saved);
    return w.written;
}
void pl_bindings(Pl *p, FILE *out) {
    PlMap names = {0};
    ArenaMark saved = index_names(p, &names);
    bool first = true;
    for (size_t i = 0; i < p->run.vars.len; i++) {
        Variable *v = &p->run.vars.items[i];
        if (!strcmp(v->name, "_"))
            continue;
        Writer w = {.p = p, .out = out, .names = &names, .quoted = true};
        Term *t = deref(v->var);
        if (pl_tag(t) == VARIABLE && name_of(&w, t) == v)
            continue;
        if (!first)
            fputs(", ", out);
        first = false;
        fprintf(out, "%s = ", v->name);
        write_value(&w, t, 699);
    }
    if (first)
        fputs("true", out);
    if (names.cap)
        arena_reset(&p->scratch, saved);
}
