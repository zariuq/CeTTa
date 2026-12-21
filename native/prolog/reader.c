#include "internal.h"
#include "u64_index.h"
#include "utf8.h"
#include <ctype.h>
#include <errno.h>

int pl_peek(Input *in, unsigned k) {
    while (in->buffered <= k) {
        int c = in->text ? (*in->text ? (unsigned char)*in->text++ : EOF) : fgetc(in->file);
        in->look[in->buffered++] = c;
    }
    return in->look[k];
}
int pl_get(Input *in) {
    int c = pl_peek(in, 0);
    if (c != EOF)
        in->consumed++;
    if (--in->buffered)
        memmove(in->look, in->look + 1, in->buffered * sizeof(int));
    if (c == '\n') {
        in->line++;
        in->column = 0;
    } else if (c != EOF)
        in->column++;
    return c;
}

/* Interned spellings are UTF-8. Encode U+0000 as C0 80 inside the
 * language to keep length-delimited Prolog characters distinct from C EOF. */
bool pl_utf8(char *buf, uint32_t c) {
    if (!cetta_utf8_scalar_valid(c))
        return false;
    if (!c) {
        memcpy(buf, "\xc0\x80", 3);
        return true;
    }
    buf[cetta_utf8_encode(c, (uint8_t *)buf)] = 0;
    return true;
}
int pl_code(const char **s) {
    const uint8_t *bytes = (const uint8_t *)*s;
    if (!*bytes)
        return -1;
    (*s)++;
    if (*bytes < 128)
        return *bytes;
    if (*bytes == 0xc0 && bytes[1] == 0x80) {
        (*s)++;
        return 0;
    }
    size_t n = 1;
    while (n < 4 && (bytes[n] & 0xc0) == 0x80)
        n++;
    uint32_t value, width;
    if (!cetta_utf8_decode_one(bytes, n, 0, &value, &width))
        return -1;
    *s += width - 1;
    return (int)value;
}
/* Look ahead one UTF-8 scalar without consuming it. An empty prefix
 * means EOF. An invalid prefix stops before the next possible character. */
int pl_input_code(Input *in, unsigned offset, unsigned *width) {
    int first = pl_peek(in, offset);
    *width = first == EOF ? 0 : 1;
    if (first < 128)
        return first;
    if (first < 0xc2 || first > 0xf4)
        return -1;
    unsigned n = first < 0xe0 ? 2 : first < 0xf0 ? 3 : 4;
    char bytes[5] = {(char)first};
    while (*width < n) {
        int c = pl_peek(in, offset + *width);
        if (c < 0x80 || c > 0xbf)
            return -1;
        bytes[(*width)++] = (char)c;
    }
    uint32_t value, length;
    return cetta_utf8_decode_one((const uint8_t *)bytes, n, 0, &value, &length) ? (int)value : -1;
}

Term *pl_chars(Pl *p, const char *s, bool codes) {
    Term *result, **next = &result;
    while (*s) {
        int c = pl_code(&s);
        char buf[5];
        if (c < 0 || !pl_utf8(buf, c)) {
            pl_error(p, "representation_error", "character", NULL);
            return nil(p);
        }
        *next = cons(p, codes ? integer(p, c) : atom(p, buf), NULL);
        next = pl_arg_slot(*next, 1);
    }
    *next = nil(p);
    return result;
}

bool pl_spec(Name s) {
    return !strcmp(s, "fx") || !strcmp(s, "fy") || !strcmp(s, "xf") || !strcmp(s, "yf") ||
           !strcmp(s, "xfx") || !strcmp(s, "xfy") || !strcmp(s, "yfx");
}
static int category(Name spec) {
    return spec[0] == 'f' ? 0 : spec[2] ? 1 : 2;
}
static Operator *lookup(Pl *p, Name name, int cat) {
    for (Operator *o = p->ops; o; o = o->next)
        if (o->priority && o->name == name && category(o->spec) == cat)
            return o;
    return NULL;
}
bool pl_op(Pl *p, int priority, Name spec, Name name) {
    name = intern(p, name);
    spec = intern(p, spec);
    int cat = category(spec);
    Operator *op = p->ops;
    while (op && (op->name != name || category(op->spec) != cat))
        op = op->next;
    if (!op) {
        if (!priority)
            return true;
        op = pl_alloc(&p->db, sizeof(*op));
        op->next = p->ops;
        p->ops = op;
        op->name = name;
    }
    op->priority = priority;
    op->spec = spec;
    return true;
}
void pl_operators(Pl *p) {
    static const struct {
        int prec;
        Name spec, names;
    } rows[] = {{1200, "xfx", ":- -->"},
                {1200, "fx", ":- ?-"},
                {1100, "xfy", ";"},
                {1050, "xfy", "->"},
                {1000, "xfy", ","},
                {900, "fy", "\\+"},
                {700, "xfx", "= \\= == \\== @< @=< @> @>= =.. is =:= =\\= < =< > >="},
                {500, "yfx", "+ - /\\ \\/"},
                {400, "yfx", "* / // div rem mod << >>"},
                {200, "xfx", "**"},
                {200, "xfy", "^"},
                {200, "fy", "+ - \\"}};
    if (p->profile == CETTA_PROFILE_PROLOG_SWI) {
        pl_op(p, 1105, "xfy", "|");
        pl_op(p, 1050, "xfy", "*->");
        pl_op(p, 1150, "fx", "meta_predicate");
        pl_op(p, 1150, "fx", "thread_local");
        pl_op(p, 1150, "fx", "table");
        pl_op(p, 700, "xfx", "as");
        pl_op(p, 600, "xfy", ":");
        pl_op(p, 400, "yfx", "xor");
        pl_op(p, 700, "xfx", "=@=");
        pl_op(p, 700, "xfx", "\\=@=");
    }
    if (!p->strict) {
        pl_op(p, 1150, "fx", "dynamic");
        pl_op(p, 1150, "fx", "discontiguous");
        pl_op(p, 1150, "fx", "multifile");
        pl_op(p, 1150, "fx", "initialization");
    }
    for (size_t i = 0; i < sizeof(rows) / sizeof(rows[0]); i++) {
        const char *s = rows[i].names;
        while (*s) {
            char name[16];
            size_t k = strcspn(s, " ");
            memcpy(name, s, k);
            name[k] = '\0';
            pl_op(p, rows[i].prec, rows[i].spec, name);
            s += k;
            if (*s)
                s++;
        }
    }
}

enum { END = 256, STOP, NAME, VAR_NAME, NUM, DOUBLE_QUOTE, MIN_MAG, LARGE_MAG };
typedef struct {
    Pl *p;
    Input *in;
    Vars *vars;
    const Conversion *conversions;
    bool indexed;
    int kind;
    Name text;
    Term *number;
    bool gap, quoted, stopped, recovering;
    unsigned pending, base;
    unsigned char bytes[4];
    char *buf;
    char word[32];
    size_t len, cap;
    unsigned depth, line, column;
} Reader;

static void syntax(Reader *r, Name reason) {
    pl_error(r->p, "syntax_error", reason, NULL);
    r->kind = END;
}
/* Lookahead never consumes the following sentence. Quoted tokens read the
 * raw input and directives can change the conversion for the next term. */
static int map_character(Reader *r, int c) {
    for (const Conversion *row = r->conversions; row; row = row->next)
        if (row->from == c)
            return row->to;
    return c;
}
static int converted(Reader *r, unsigned offset, unsigned *width, char bytes[5]) {
    int c = pl_input_code(r->in, offset, width);
    if (c < 0) {
        if (*width)
            syntax(r, "character");
        return EOF;
    }
    pl_utf8(bytes, map_character(r, c));
    return (unsigned char)bytes[0];
}
static int peek(Reader *r, unsigned k) {
    if (!r->conversions)
        return pl_peek(r->in, k);
    if (k < r->pending)
        return r->bytes[k];
    k -= r->pending;
    unsigned width = 0, offset = 0;
    for (;;) {
        char bytes[5];
        if (converted(r, offset, &width, bytes) == EOF)
            return EOF;
        unsigned length = strlen(bytes);
        if (k < length)
            return (unsigned char)bytes[k];
        k -= length;
        offset += width;
    }
}
static int take(Reader *r) {
    if (!r->conversions)
        return pl_get(r->in);
    if (r->pending) {
        int c = r->bytes[0];
        memmove(r->bytes, r->bytes + 1, --r->pending);
        return c;
    }
    char bytes[5];
    unsigned width = 0;
    int c = converted(r, 0, &width, bytes);
    if (c == EOF)
        return EOF;
    for (unsigned i = 0; i < width; i++)
        pl_get(r->in);
    r->pending = strlen(bytes) - 1;
    memcpy(r->bytes, bytes + 1, r->pending);
    return c;
}
static void put(Reader *r, int c) {
    if (r->len == r->cap) {
        if (!r->buf) {
            r->buf = r->word;
            r->cap = sizeof(r->word);
        } else
            r->buf = pl_spill(r->buf, r->word, &r->cap, 1);
    }
    r->buf[r->len++] = (char)c;
}
static bool layout(int c) {
    return c == ' ' || (c >= '\t' && c <= '\r');
}
static int digit(int c) {
    if (c >= '0' && c <= '9')
        return c - '0';
    if (c >= 'a' && c <= 'f')
        return 10 + c - 'a';
    if (c >= 'A' && c <= 'F')
        return 10 + c - 'A';
    return 99;
}
static int literal_peek(Reader *r, bool mapped) {
    return mapped ? peek(r, 0) : pl_peek(r->in, 0);
}
static int literal_take(Reader *r, bool mapped) {
    return mapped ? take(r) : pl_get(r->in);
}
/* Consume only characters that belong to the escape. On a missing digit
 * or terminator the next byte can close the quote or end the sentence. */
static bool escape(Reader *r, bool mapped) {
    int c = literal_peek(r, mapped);
    const char *keys = "abfnrtv\\'\"";
    const char *found = c > 0 ? strchr(keys, c) : NULL;
    if (found || c == 96 || c == '\n') {
        literal_take(r, mapped);
        if (c != '\n')
            put(r, found ? "\a\b\f\n\r\t\v\\'\""[found - keys] : c);
        return true;
    }
    if (!r->p->strict && (c == 's' || c == 'd' || c == 'e')) {
        literal_take(r, mapped);
        put(r, c == 's' ? 32 : c == 'd' ? 127 : 27);
        return true;
    }

    unsigned fixed = !r->p->strict ? (c == 'u' ? 4 : c == 'U' ? 8 : 0) : 0;
    int base = fixed || c == 'x' ? 16 : 8;
    if (base == 16)
        literal_take(r, mapped);
    else if (digit(c) >= 10)
        return false;
    uint32_t value = 0;
    unsigned digits = 0;
    while (!fixed || digits < fixed) {
        int d = digit(literal_peek(r, mapped));
        if (d >= base)
            break;
        literal_take(r, mapped);
        if (value <= 0x10ffff)
            value = value * base + d;
        digits++;
    }
    if (fixed) {
        if (digits != fixed)
            return false;
    } else {
        /* Even a malformed digit sequence can have a closing backslash.
         * Leaving it behind would join it to the following period. */
        while (pl_word_byte(literal_peek(r, mapped))) {
            digits = 0;
            literal_take(r, mapped);
        }
        if (literal_peek(r, mapped) != '\\')
            return false;
        literal_take(r, mapped);
    }
    char bytes[5];
    if (!digits || !pl_utf8(bytes, value))
        return false;
    for (char *s = bytes; *s; s++)
        put(r, *s);
    return true;
}
/* Only literal quote delimiters in the input protect the intervening
 * text from conversion. A delimiter created by a mapping is itself part
 * of the converted stream. */
static void quoted(Reader *r, int q, bool mapped) {
    for (;;) {
        int c = literal_take(r, mapped);
        if (c == q) {
            if (literal_peek(r, mapped) != q)
                return;
            literal_take(r, mapped);
        } else if (c == EOF || (c == '\n' && !pl_swi(r->p))) {
            syntax(r, "unterminated_quote");
            return;
        } else if (c == 0xc0 || c == 127 || (c < 32 &&
                   !(pl_swi(r->p) && (c == '\n' || c == '\t' || c == '\r')))) {
            /* The internal spelling of zero is never a source byte sequence. */
            syntax(r, "character");
            continue;
        } else if (c == '\\') {
            if (!escape(r, mapped)) {
                /* Finish the token even after an invalid escape. A dot
                 * in the rest of the quoted text is still data. */
                syntax(r, "escape");
            }
            continue;
        }
        put(r, c);
    }
}
/* A literal apostrophe protects the single quoted character in 0'c.
 * A converted apostrophe instead delimits converted input, as for atoms.
 * Lookahead must respect that rule when checking for a doubled quote. */
static bool character_constant(Reader *r, bool *mapped) {
    unsigned width;
    pl_input_code(r->in, 0, &width);
    *mapped = pl_peek(r->in, width) != '\'';
    int c = *mapped ? peek(r, 2) : pl_peek(r->in, width + 1);
    if (c != '\'' && c != '\\')
        return true;
    int next = *mapped ? peek(r, 3) : pl_peek(r->in, width + 2);
    return c == '\'' ? next == '\'' : next != '\n';
}
static void number(Reader *r) {
    int base = 10;
    bool fp = false;
    if (peek(r, 0) == '0') {
        int next = peek(r, 1);
        /* Only take the introducer when a character constant follows.
         * Otherwise the next token can be a quoted atom, including ''. */
        bool mapped;
        if (next == '\'' && character_constant(r, &mapped)) {
            take(r);
            take(r);
            unsigned width;
            int value = pl_input_code(r->in, 0, &width);
            for (unsigned i = 0; i < width; i++)
                pl_get(r->in);
            if (mapped && value >= 0)
                value = map_character(r, value);
            if (value == '\\') {
                if (!escape(r, mapped) || !r->len) {
                    syntax(r, "character");
                    return;
                }
                put(r, 0);
                const char *ptr = r->buf;
                value = pl_code(&ptr);
            } else if (value < 32 || value == 127)
                value = -1;
            else if (value == '\'')
                literal_take(r, mapped);
            if (value < 0)
                syntax(r, "character");
            else
                r->number = integer(r->p, value);
            return;
        }
        int radix = next == 'b' ? 2 : next == 'o' ? 8 : next == 'x' ? 16 : 0;
        if (radix && digit(peek(r, 2)) < radix) {
            base = radix;
            take(r);
            take(r);
        }
    }
    while (digit(peek(r, 0)) < base)
        put(r, take(r));
    if (!r->len) {
        syntax(r, "number");
        return;
    }
    if (base == 10 && peek(r, 0) == '.' && isdigit(peek(r, 1))) {
        fp = true;
        put(r, take(r));
        while (isdigit(peek(r, 0)))
            put(r, take(r));
    }
    if (fp || (!r->p->strict && base == 10)) {
        if (peek(r, 0) == 'e' || peek(r, 0) == 'E') {
            unsigned start = (peek(r, 1) == '-' || peek(r, 1) == '+') ? 2 : 1;
            if (isdigit(peek(r, start))) {
                fp = true;
                for (unsigned i = 0; i < start; i++)
                    put(r, take(r));
                while (isdigit(peek(r, 0)))
                    put(r, take(r));
            }
        }
    }
    put(r, 0);
    errno = 0;
    if (fp) {
        double f = strtod(r->buf, NULL);
        if (pl_swi(r->p) && peek(r, 0) == 'I' && peek(r, 1) == 'n' && peek(r, 2) == 'f') {
            take(r);
            take(r);
            take(r);
            r->number = real(r->p, INFINITY);
            return;
        }
        if (pl_swi(r->p) && f > 1 && f < 2 && peek(r, 0) == 'N' && peek(r, 1) == 'a' &&
            peek(r, 2) == 'N') {
            take(r);
            take(r);
            take(r);
            r->number = real(r->p, NAN);
            return;
        }
        if (!isfinite(f) || (errno == ERANGE && f == 0))
            syntax(r, "float");
        else
            r->number = real(r->p, f);
    } else {
        r->base = base;
        uint64_t n = strtoull(r->buf, NULL, base);
        /* Only the parser knows whether the preceding minus denotes
         * a negative literal or an infix operator. */
        if (errno || n > UINT64_C(1) << 63)
            r->kind = LARGE_MAG;
        else if (n == UINT64_C(1) << 63)
            r->kind = MIN_MAG;
        else
            r->number = integer(r->p, (int64_t)n);
    }
}
static void advance(Reader *r) {
    r->kind = END;
    r->gap = false;
    r->quoted = false;
    r->text = NULL;
    r->len = 0;
    if (r->p->error)
        return;
    for (;;) {
        r->line = r->in->line;
        r->column = r->in->column + 1;
        int c = peek(r, 0);
        if (layout(c)) {
            take(r);
            r->gap = true;
            continue;
        }
        if (c == '%') {
            while (peek(r, 0) != EOF && take(r) != '\n') {
            }
            r->gap = true;
            continue;
        }
        if (c == '/' && peek(r, 1) == '*') {
            take(r);
            take(r);
            while (peek(r, 0) != EOF && !(peek(r, 0) == '*' && peek(r, 1) == '/'))
                take(r);
            if (peek(r, 0) == EOF) {
                syntax(r, "unterminated_comment");
                return;
            }
            take(r);
            take(r);
            r->gap = true;
            continue;
        }
        break;
    }
    int c = peek(r, 0);
    if (c == EOF)
        return;
    if (isdigit(c)) {
        r->kind = NUM;
        number(r);
        if (r->p->error)
            r->kind = END;
        return;
    }
    bool mapped_quote = (c == 39 || c == '"') && pl_peek(r->in, 0) != c;
    take(r);
    if (c == '.' && (layout(peek(r, 0)) || peek(r, 0) == EOF || peek(r, 0) == '%')) {
        r->kind = STOP;
        r->stopped = true;
        return;
    }
    if (c > 0 && strchr("()[]{}|", c)) {
        r->kind = c;
        return;
    }
    r->kind = NAME;
    if (pl_small_letter(c) || pl_variable_start(c)) {
        if (pl_variable_start(c))
            r->kind = VAR_NAME;
        put(r, c);
        while (pl_word_byte(peek(r, 0)))
            put(r, take(r));
    } else if (c == '\'' || c == '"') {
        /* In atom mode double quotes have the same syntactic roles as
         * single quotes, including operator and functor positions. */
        if (c == '"' && strcmp(r->p->double_quotes, "atom"))
            r->kind = DOUBLE_QUOTE;
        r->quoted = true;
        quoted(r, c, mapped_quote);
    } else if (pl_graphic(c)) {
        put(r, c);
        while (pl_graphic(peek(r, 0)))
            put(r, take(r));
    } else if (c == ',' || c == ';' || c == '!')
        put(r, c);
    else {
        syntax(r, "invalid_character");
        return;
    }
    put(r, 0);
    for (const char *ptr = r->buf; *ptr;) {
        int scalar = pl_code(&ptr);
        if (scalar < 0 || (!scalar && !r->quoted)) {
            syntax(r, "character");
            return;
        }
    }
    if (!r->recovering)
        r->text = intern(r->p, r->buf);
}
/* Most clauses need just a few slots. Index larger sets by the
 * interned name, keeping the vector in first-occurrence order for read_term.
 * The anonymous variable is always fresh and never indexed. */
static bool note_name(Reader *r, Name name, size_t index) {
    if (index >= UINT32_MAX ||
        cetta_u64_index_insert(&r->p->reader_names, (uintptr_t)name, (uint32_t)index) !=
            CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return pl_error(r->p, "resource_error", "variable_table", NULL);
    return true;
}
static Term *read_var(Reader *r, Name name) {
    Vars *vars = r->vars;
    if (strcmp(name, "_")) {
        if (!r->indexed && vars->len >= 16) {
            r->indexed = true;
            for (size_t i = 0; i < vars->len; i++) {
                Name prior = vars->items[i].name;
                if (strcmp(prior, "_") && !note_name(r, prior, i))
                    return NULL;
            }
        }
        if (r->indexed) {
            uint32_t i;
            if (cetta_u64_index_find(&r->p->reader_names, (uintptr_t)name, &i)) {
                vars->items[i].uses++;
                return vars->items[i].var;
            }
            if (!note_name(r, name, vars->len))
                return NULL;
        } else {
            for (size_t i = 0; i < vars->len; i++) {
                if (vars->items[i].name == name) {
                    vars->items[i].uses++;
                    return vars->items[i].var;
                }
            }
        }
    }
    Term *v = variable(r->p);
    PUSH_TEMP(vars->items, vars->len, vars->cap, ((Variable){name, v, 1}));
    return v;
}
static Term *parse(Reader *, int, bool);
static bool comma(Reader *r) {
    return !r->quoted && r->kind == NAME && !strcmp(r->text, ",");
}
static Term *group(Reader *r, int open) {
    Pl *p = r->p;
    int close = open == '(' ? ')' : open == '[' ? ']' : '}';
    advance(r);
    Term *t = NULL;
    if (open == '[') {
        Term **at = &t;
        if (r->kind != ']')
            for (;;) {
                Term *item = parse(r, 999, false);
                if (!item)
                    return NULL;
                *at = cons(p, item, NULL);
                at = pl_arg_slot(*at, 1);
                if (!comma(r))
                    break;
                advance(r);
            }
        if (r->kind == '|') {
            advance(r);
            *at = parse(r, 999, false);
            if (!*at)
                return NULL;
        } else
            *at = nil(p);
    } else if (open == '{' && r->kind == '}')
        t = atom(p, "{}");
    else {
        t = parse(r, 1200, false);
        if (!t)
            return NULL;
        if (open == '{')
            t = unary(p, "{}", t);
    }
    if (r->kind != close) {
        syntax(r, "closing_delimiter");
        return NULL;
    }
    advance(r);
    return t;
}
static Term *application(Reader *r, Name name) {
    Term *local[4], **args = local, *out = NULL;
    size_t n = 0, cap = sizeof(local) / sizeof(*local);
    do {
        advance(r);
        if (!n && r->kind == ')' && pl_swi(r->p))
            break;
        Term *t = parse(r, 999, false);
        if (!t)
            goto done;
        if (n == cap)
            args = pl_spill(args, local, &cap, sizeof(*args));
        args[n++] = t;
    } while (comma(r));
    if (r->kind != ')') {
        syntax(r, "argument_list");
        goto done;
    }
    advance(r);
    if (n > PL_MAX_ARITY) {
        pl_error(r->p, "representation_error", "max_arity", NULL);
        goto done;
    }
    out = pl_application(r->p, name, (unsigned)n);
    pl_fill(out, 0, args, n);
done:
    if (args != local)
        pl_drop(args);
    return out;
}
static bool numeric_token(Reader *r) {
    return r->kind == NUM || r->kind == MIN_MAG || r->kind == LARGE_MAG;
}
static Term *read_numeric(Reader *r, bool negative) {
    if (r->kind == NUM) {
        Term *t = r->number;
        if (!negative)
            return t;
        return pl_tag(t) == INTEGER ? integer(r->p, -pl_i64(t)) : real(r->p, -pl_f64(t));
    }
    if (r->kind == MIN_MAG && negative)
        return integer(r->p, INT64_MIN);
    if (pl_swi(r->p) && r->base == 10) {
        Name digits = r->buf;
        if (negative) {
            char *text = pl_raw(r->p->heap, r->len + 1);
            text[0] = '-';
            memcpy(text + 1, digits, r->len);
            digits = text;
        }
        return pl_owned_leaf(r->p, atom_bigint(r->p->heap, digits));
    }
    pl_error(r->p, "representation_error", negative ? "min_integer" : "max_integer", NULL);
    return NULL;
}
static bool operand(Reader *r) {
    return numeric_token(r) || r->kind == VAR_NAME || r->kind == DOUBLE_QUOTE ||
           (r->kind == NAME && !comma(r)) || r->kind == '(' || r->kind == '[' || r->kind == '{';
}
static Term *expression(Reader *r, int max, bool immediate) {
    Term *lhs = NULL;
    Pl *p = r->p;
    int prec = 0;
    switch (r->kind) {
    case '(':
    case '[':
    case '{': {
        int opening = r->kind;
        lhs = group(r, opening);
        if (opening != '(' && lhs && is_atom(lhs) && r->kind == '(' && !r->gap)
            lhs = application(r, pl_name(lhs));
        break;
    }
    case NUM:
    case MIN_MAG:
    case LARGE_MAG:
        lhs = read_numeric(r, false);
        advance(r);
        break;
    case DOUBLE_QUOTE:
        lhs = !strcmp(p->double_quotes, "string")
                  ? pl_string_text(p, r->text)
                  : pl_chars(p, r->text, !strcmp(p->double_quotes, "codes"));
        advance(r);
        break;
    case VAR_NAME:
        lhs = read_var(r, r->text);
        advance(r);
        break;
    case NAME: {
        Name name = r->text;
        bool literal = r->quoted && pl_swi(p);
        if (comma(r)) {
            syntax(r, "operand");
            return NULL;
        }
        advance(r);
        if (r->kind == '(' && !r->gap)
            lhs = application(r, name);
        else if (literal)
            lhs = pl_named(p, name, 0);
        else if (!strcmp(name, "-") && numeric_token(r)) {
            lhs = read_numeric(r, true);
            advance(r);
        } else {
            Operator *op = lookup(p, name, 0);
            if (op && op->priority <= max && operand(r)) {
                prec = op->priority;
                Term *right = parse(r, prec - (op->spec[1] == 'x'), true);
                if (!right)
                    return NULL;
                lhs = unary(p, name, right);
            } else {
                /* An operator as an atom is legal in an argument or inside
                 * parentheses. Its priority of 1201 precludes a direct use
                 * as either operand of another operator. */
                if (p->strict && (op || lookup(p, name, 1) || lookup(p, name, 2))) {
                    if (immediate) {
                        syntax(r, "operator_operand");
                        return NULL;
                    }
                    prec = 1201;
                }
                lhs = pl_named(p, name, 0);
            }
        }
        break;
    }
    default: syntax(r, "operand"); return NULL;
    }
    if (!lhs || p->error)
        return NULL;
    while (r->kind == NAME || (r->kind == '|' && max > 1000)) {
        Name name = r->kind == '|' ? intern(p, "|") : r->text;
        /* In SWI, quotes disable operator syntax. Comma and bar also
         * serve as punctuation between complete expressions. */
        if (r->quoted && pl_swi(p) && strcmp(name, ",") && strcmp(name, "|"))
            break;
        Operator *op = lookup(p, name, 1);
        if (!op)
            op = lookup(p, name, 2);
        if (!op || op->priority > max || prec > op->priority - (op->spec[0] == 'x'))
            break;
        prec = op->priority;
        advance(r);
        if (category(op->spec) == 2)
            lhs = unary(p, op->name, lhs);
        else {
            Term *rhs = parse(r, prec - (op->spec[2] == 'x'), true);
            if (!rhs)
                return NULL;
            lhs = binary(p, op->name, lhs, rhs);
        }
    }
    return lhs;
}
static Term *parse(Reader *r, int max, bool immediate) {
    if (++r->depth > 1024) {
        pl_error(r->p, "resource_error", "term_depth", NULL);
        return NULL;
    }
    Term *t = expression(r, max, immediate);
    r->depth--;
    return t;
}
/* Stop at an end token, respecting quotes, comments, character constants,
 * conversion and maximal graphic tokens. Preserve the first diagnostic and
 * discard temporary terms allocated by the recovery scan. */
static void recover(Reader *r) {
    Pl *p = r->p;
    Term *error = p->error;
    Mark saved = mark(p);
    r->recovering = true;
    while (!r->stopped) {
        uint64_t before = r->in->consumed;
        unsigned pending = r->pending;
        p->error = NULL;
        advance(r);
        bool failed = p->error != NULL;
        pl_reset(p, saved);
        if (!failed && r->kind == END)
            break;
        if (failed && before == r->in->consumed && pending == r->pending) {
            /* A malformed character can be reported during lookahead. */
            if (pl_get(r->in) == EOF)
                break;
        }
    }
    p->error = error;
}
/* The reader issues variables in source order. The first occurrence
 * identifies the introducing argument even inside a list or an operator. */
static void locate_variables(Term *t) {
    typedef struct {
        Term *t;
        unsigned next;
    } Parent;
    Parent local[32], *stack = local;
    size_t n = 1, cap = 32;
    uint64_t latest = 0;
    local[0] = (Parent){t, 0};
    while (n) {
        Parent *top = stack + n - 1;
        if (top->next == pl_arity(top->t)) {
            --n;
            continue;
        }
        unsigned i = top->next++;
        Term *v = raw_arg(top->t, i);
        if (pl_tag(v) == VARIABLE && pl_variable_id(v) > latest) {
            latest = pl_variable_id(v);
            pl_locate(top->t, i);
        } else if (pl_arity(v)) {
            if (n == cap)
                stack = pl_spill(stack, local, &cap, sizeof(*stack));
            stack[n++] = (Parent){v, 0};
        }
    }
    if (stack != local)
        pl_drop(stack);
}
Term *pl_read(Pl *p, Input *in, Vars *vars) {
    in->error_line = 0;
    Reader reader = {
        .in = in, .p = p, .vars = vars, .conversions = p->conversion ? p->conversions : NULL};
    advance(&reader);
    in->term_line = reader.line;
    if (in->file && ferror(in->file))
        pl_error(p, "system_error", NULL, NULL);
    Term *t = NULL;
    if (reader.kind != END) {
        t = parse(&reader, 1200, false);
        if (reader.kind != STOP)
            syntax(&reader, "full_stop");
    }
    if (p->error) {
        in->error_line = reader.line;
        in->error_column = reader.column;
    }
    if (p->error && !reader.stopped)
        recover(&reader);
    if (reader.indexed)
        cetta_u64_index_free(&p->reader_names);
    if (reader.buf != reader.word)
        pl_drop(reader.buf);
    if (t && !p->error && pl_swi(p) && vars->len)
        locate_variables(t);
    return p->error ? NULL : t;
}

Term *pl_read_number(Pl *p, Name text) {
    Input in = {.text = text, .line = 1};
    /* Character lists supply literal digits. Leave the session flag
     * untouched even if the numeric reader exhausts its workspace. */
    Reader r = {.in = &in, .p = p};
    advance(&r);
    bool negative = r.kind == NAME && !strcmp(r.text, "-");
    if (negative)
        advance(&r);
    Term *value = NULL;
    if (!p->error && numeric_token(&r) && peek(&r, 0) == EOF)
        value = read_numeric(&r, negative);
    else if (!p->error)
        syntax(&r, "number");
    if (r.buf != r.word)
        pl_drop(r.buf);
    return value;
}
