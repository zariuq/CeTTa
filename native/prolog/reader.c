#include "internal.h"
#include "big_integer.h"
#include "u64_index.h"
#include "utf8.h"
#include <ctype.h>
#include <errno.h>

int pl_peek(Input *in, unsigned k) {
    while (in->buffered <= k) {
        if (in->pushed) {
            in->look[in->buffered++] = (unsigned char)in->pushed[in->taken++];
            if (in->taken == in->n_pushed)
                pl_free_input(in);
            continue;
        }
        if (in->encoding || in->dos) {
            pl_decode(in);
            continue;
        }
        int c = in->text ? (*in->text ? (unsigned char)*in->text++ : EOF) : fgetc(in->file);
        in->look[in->buffered++] = c;
    }
    return in->look[k];
}
void pl_free_input(Input *in) {
    free(in->pushed);
    in->pushed = NULL;
}
int pl_get(Input *in) {
    int c = pl_peek(in, 0);
    if (--in->buffered)
        memmove(in->look, in->look + 1, in->buffered * sizeof(int));
    if (c == EOF)
        return c;
    if (in->encoding <= PL_UTF_8)
        in->consumed++;
    if ((c & 0xc0) == 0x80)
        return c;
    if (in->encoding > PL_UTF_8)
        in->consumed += in->encoding < PL_UTF_16BE                  ? 1
                        : in->encoding == PL_WIDE || c >= 0xf0 ? 4
                                                               : 2;
    in->characters++;
    if (c >= ' ' && c < 0x7f && !in->escape) {
        in->column++;
        return c;
    }
    in->line += c == '\n';
    uint32_t code = (uint32_t)c;
    if (c >= 0xc0) {
        unsigned more = c >= 0xf0 ? 3 : c >= 0xe0 ? 2 : 1;
        code &= 0x3fu >> more;
        for (unsigned i = 0; i < more; i++)
            code = code << 6 | ((uint32_t)pl_peek(in, i) & 0x3f);
    }
    in->column = (unsigned)pl_next_column(in->column, &in->escape, code);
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
int pl_get_code(Input *in) {
    unsigned width;
    int c = pl_input_code(in, 0, &width);
    while (width--)
        pl_get(in);
    return c;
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
        pl_op(p, 700, "xfx", ":<");
        pl_op(p, 700, "xfx", ">:<");
        pl_op(p, 800, "xfx", ":=");
        pl_op(p, 1200, "xfx", "=>");
        pl_op(p, 1200, "xfx", "==>");
        pl_op(p, 400, "yfx", "rdiv");
        pl_op(p, 1, "fx", "$");
        pl_op(p, 100, "yfx", ".");
        pl_op(p, 1150, "fx", "public");
        pl_op(p, 1150, "fx", "volatile");
        pl_op(p, 1150, "fx", "module_transparent");
        pl_op(p, 1150, "fx", "thread_initialization");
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

enum {
    END = 256, STOP, NAME, VAR_NAME, NUM, DOUBLE_QUOTE, BACK_QUOTE, MIN_MAG, LARGE_MAG,
    OPENING, /* a bracket beyond ASCII. TEXT is the name of its pair */
    QUOTED   /* a text between a pair of quotation marks beyond ASCII */
};
typedef struct {
    Pl *p;
    Input *in;
    Vars *vars;
    const Conversion *conversions;
    bool indexed;
    int kind, quote; /* the token, and the quotes around it */
    Name text, marks; /* the quotation marks */
    Term *number;
    /* A name between quotes that it needs can be an operator. A bracket or a
     * quotation mark that opens nothing is an atom by itself, but no functor. */
    bool gap, literal, solitary, skipped, layout, stopped, recovering, malformed;
    bool keyed;    /* some terms are not in the order of the text */
    bool unclosed; /* the text ends in a quoted token or a comment */
    PlSyntax syntax;
    PlReading *asked;
    Term *place, **note;
    uint64_t began, until, ended; /* the token, and the end of the one before it */
    unsigned pending, base;
    unsigned char bytes[4];
    char *buf;
    char word[32];
    size_t len, cap;
    unsigned line, column;
} Reader;

static void syntax(Reader *r, Name reason) {
    pl_error(r->p, "syntax_error", reason, NULL);
    r->kind = END;
    r->malformed = true;
}
/* The error names the offending character. */
static void syntax_at(Reader *r, Name reason, int c) {
    char bytes[5];
    pl_fault(r->p, unary(r->p, "syntax_error",
                         unary(r->p, reason, atom(r->p, c > 0 && pl_utf8(bytes, c) ? bytes : ""))));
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
/* The class of the next character, and the character put in the token. */
static CharClass ahead(Reader *r) {
    int c = peek(r, 0);
    if (c >= 128) {
        unsigned width;
        c = pl_input_code(r->in, 0, &width);
        if (r->conversions)
            c = map_character(r, c);
    }
    return c < 0 ? CHAR_OTHER : pl_char_class(r->p, c);
}
static void put_character(Reader *r) {
    do
        put(r, take(r));
    while ((peek(r, 0) & 0xc0) == 0x80);
}
static bool layout(int c) {
    return c == ' ' || (c >= '\t' && c <= '\r');
}
static int digit(int c) {
    if (c >= '0' && c <= '9')
        return c - '0';
    if (c >= 'a' && c <= 'z')
        return 10 + c - 'a';
    if (c >= 'A' && c <= 'Z')
        return 10 + c - 'A';
    return 99;
}
static int literal_peek(Reader *r, bool mapped) {
    return mapped ? peek(r, 0) : pl_peek(r->in, 0);
}
static int literal_take(Reader *r, bool mapped) {
    return mapped ? take(r) : pl_get(r->in);
}
/* A place in SWI's form, from FROM to the end of the last token, with N more
 * arguments. */
static void place(Reader *r, Name shape, uint64_t from, unsigned n, Term *x, Term *y, Term *z) {
    if (!r->asked || !r->asked->places)
        return;
    Term *t = functor(r->p, shape, n + 2);
    pl_fill(t, 0, (Term *[]){integer(r->p, (int64_t)from), integer(r->p, (int64_t)r->ended), x, y, z},
            n + 2);
    r->place = t;
}
/* The place of a compound: its functor's, and those of its arguments. */
static void place_compound(Reader *r, uint64_t from, uint64_t name, uint64_t end, Term *parts) {
    if (r->asked && r->asked->places)
        place(r, "term_position", from, 3, integer(r->p, (int64_t)name), integer(r->p, (int64_t)end),
              parts ? parts : nil(r->p));
}
static Term *listed(Reader *r, Term *x, Term *rest) {
    return x ? cons(r->p, x, rest ? rest : nil(r->p)) : NULL;
}
Term *pl_position(Pl *p, const uint64_t at[4]) {
    Term *t = functor(p, "$stream_position", 4);
    for (unsigned i = 0; i < 4; i++)
        *pl_arg_slot(t, i) = integer(p, (int64_t)at[i]);
    return t;
}
static void here(Reader *r, uint64_t at[4]) {
    at[0] = r->in->characters;
    at[1] = r->in->line;
    at[2] = r->in->column;
    at[3] = r->in->consumed;
}
/* A character that changes the direction of the text around it can show a
 * person another program than the one that runs. */
static bool reordered(Reader *r) {
    unsigned width;
    int c = pl_swi(r->p) && pl_peek(r->in, 0) == 0xe2 ? pl_input_code(r->in, 0, &width) : 0;
    if (!((c >= 0x202a && c <= 0x202e) || (c >= 0x2066 && c <= 0x2069)))
        return false;
    pl_fault(r->p, unary(r->p, "syntax_error", unary(r->p, "bidi_override", integer(r->p, c))));
    r->kind = END;
    return true;
}
/* The end of a line, which also ends a comment. */
static bool line_end(Reader *r) {
    int c = peek(r, 0);
    return c == '\n' || (pl_swi(r->p) && (c == '\r' || (c == 0xc2 && peek(r, 1) == 0x85) ||
                                         (c == 0xe2 && peek(r, 1) == 0x80 && peek(r, 2) >= 0xa8 &&
                                          peek(r, 2) <= 0xa9)));
}
/* A character of a comment. */
static void comment_character(Reader *r) {
    reordered(r);
    int c = take(r);
    if (r->note)
        put(r, c);
}
static void comment(Reader *r, const uint64_t at[4]) {
    if (!r->note)
        return;
    put(r, 0);
    r->len = 0;
    *r->note = cons(r->p, binary(r->p, "-", pl_position(r->p, at), pl_string_text(r->p, r->buf)),
                    nil(r->p));
    r->note = pl_arg_slot(*r->note, 1);
}
/* Consume only characters that belong to the escape. On a missing digit
 * or terminator the next byte can close the quote or end the sentence. */
static bool escape(Reader *r, bool mapped) {
    int c = literal_peek(r, mapped);
    const char *keys = "abfnrtv\\'\"";
    const char *found = c > 0 ? strchr(keys, c) : NULL;
    if (found || c == 96 || c == '\n') {
        literal_take(r, mapped);
        while (c == '\n' && pl_swi(r->p) &&
               (literal_peek(r, mapped) == ' ' || literal_peek(r, mapped) == '\t'))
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

    if (pl_swi(r->p) && c == 'c') {
        literal_take(r, mapped);
        while (layout(literal_peek(r, mapped)))
            literal_take(r, mapped);
        return true;
    }
    unsigned fixed = !r->p->strict ? (c == 'u' ? 4 : c == 'U' ? 8 : 0) : 0;
    int base = fixed || c == 'x' ? 16 : 8;
    if (base == 16)
        literal_take(r, mapped);
    else if (digit(c) >= 10) {
        syntax_at(r, "undefined_char_escape", c);
        return false;
    }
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
        if (digits != fixed) {
            syntax(r, "Illegal \\u or \\U sequence");
            return false;
        }
    } else if (pl_swi(r->p) && digits) {
        /* SWI lets the closing backslash be left out. */
        if (literal_peek(r, mapped) == '\\')
            literal_take(r, mapped);
    } else {
        if (!digits && (pl_swi(r->p) || c != 'x'))
            syntax_at(r, "undefined_char_escape", c);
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
 * of the converted stream. If a text that starts with Q ends with another
 * MARK, that cannot be doubled inside. */
static void quoted(Reader *r, int q, int mark, bool mapped) {
    for (;;) {
        unsigned width;
        if (mark && pl_input_code(r->in, 0, &width) == mark) {
            while (width--)
                pl_get(r->in);
            return;
        }
        if (reordered(r)) {
            pl_get_code(r->in);
            continue;
        }
        int c = literal_take(r, mapped);
        if (c == q && !mark) {
            if (literal_peek(r, mapped) != q)
                return;
            literal_take(r, mapped);
        } else if (c == EOF || (c == '\n' && !pl_swi(r->p))) {
            syntax_at(r, "end_of_file_in_quoted", q);
            r->stopped = r->unclosed = c == EOF;
            return;
        } else if (c == 0xc0 || c == 127 || (c < 32 &&
                   !(pl_swi(r->p) && (c == '\n' || c == '\t' || c == '\r')))) {
            /* The internal spelling of zero is never a source byte sequence. */
            syntax(r, "character");
            continue;
        } else if (c == '\\' && !r->syntax.no_escapes) {
            /* Finish the token even after an invalid escape. A dot in the
             * rest of the quoted text is still data. */
            if (!escape(r, mapped))
                syntax(r, "Illegal character code");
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
    return c == '\'' ? next == '\'' || pl_swi(r->p) : next != '\n';
}
/* The length of a separator between two groups of digits. SWI writes an
 * underscore, with layout after it, or up to base 10 a single space. */
static unsigned digit_gap(Reader *r, int base) {
    unsigned k = 0;
    if (pl_swi(r->p) && peek(r, 0) == '_')
        for (k = 1; layout(peek(r, k)); k++) {
        }
    else if (pl_swi(r->p) && peek(r, 0) == ' ' && base <= 10)
        k = 1;
    return k && digit(peek(r, k)) < base ? k : 0;
}
static void digits(Reader *r, int base) {
    unsigned gap = 0;
    do {
        for (; gap; gap--)
            take(r);
        while (digit(peek(r, 0)) < base)
            put(r, take(r));
    } while ((gap = digit_gap(r, base)));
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
            if (value == '\\' && !r->syntax.no_escapes) {
                if (!escape(r, mapped) || !r->len) {
                    syntax(r, "illegal_number");
                    return;
                }
                put(r, 0);
                const char *ptr = r->buf;
                value = pl_code(&ptr);
            } else if (!pl_swi(r->p) && (value < 32 || value == 127))
                value = -1;
            else if (value == '\'' && literal_peek(r, mapped) == '\'')
                literal_take(r, mapped);
            if (value < 0)
                syntax(r, "illegal_number");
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
    digits(r, base);
    if (!r->len) {
        syntax(r, "illegal_number");
        return;
    }
    if (pl_swi(r->p) && base == 10 && peek(r, 0) == '\'' && r->len <= 2) {
        int radix = digit(r->buf[0]);
        if (r->len == 2)
            radix = 10 * radix + digit(r->buf[1]);
        if (radix > 1 && radix <= 36 && digit(peek(r, 1)) < radix) {
            take(r);
            r->len = 0;
            base = radix;
            digits(r, base);
        }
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
        if (!isfinite(f) || (errno == ERANGE && f == 0 && !pl_swi(r->p)))
            syntax(r, "float_overflow");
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
        /* A fraction, 1r3 or in the natural syntax 1/3. */
        if (pl_swi(r->p) && base == 10 && isdigit(peek(r, 1)) &&
            (peek(r, 0) == 'r' || (peek(r, 0) == '/' && r->syntax.natural_rationals))) {
            size_t den = r->len;
            take(r);
            r->buf[den - 1] = '/';
            digits(r, 10);
            put(r, 0);
            if (r->buf[den + strspn(r->buf + den, "0")])
                r->number = pl_fraction(r->p, r->buf, false);
            else
                syntax(r, "illegal_number");
            r->kind = NUM;
        }
    }
}
static Name form(Reader *r, int quote) {
    return quote == '"' ? r->syntax.double_quotes : r->syntax.back_quotes;
}
/* Skip the layout and the comments between two tokens. */
static void skip(Reader *r) {
    r->skipped = true;
    r->layout = false;
    r->len = 0;
    r->until = r->in->characters;
    for (;;) {
        r->line = r->in->line;
        r->column = r->in->column + 1;
        int c = peek(r, 0);
        if (layout(c)) {
            take(r);
            r->layout = true;
            continue;
        }
        if (c >= 128 && ahead(r) == CHAR_LAYOUT) {
            put_character(r);
            r->len = 0;
            r->layout = true;
            continue;
        }
        uint64_t at[4];
        if (c == '%') {
            here(r, at);
            for (;;) {
                while (peek(r, 0) != EOF && !line_end(r))
                    comment_character(r);
                /* Comments on lines one after the other are a single one. */
                if (peek(r, 0) != '\n' || peek(r, 1) != '%')
                    break;
                comment_character(r);
            }
            comment(r, at);
            r->layout = true;
            continue;
        }
        if (c == '/' && peek(r, 1) == '*') {
            here(r, at);
            comment_character(r);
            comment_character(r);
            while (peek(r, 0) != EOF && !(peek(r, 0) == '*' && peek(r, 1) == '/'))
                comment_character(r);
            if (peek(r, 0) == EOF) {
                syntax(r, "end_of_file_in_block_comment");
                r->stopped = r->unclosed = true;
                return;
            }
            comment_character(r);
            comment_character(r);
            comment(r, at);
            r->layout = true;
            continue;
        }
        return;
    }
}
/* A bracket or a quotation mark beyond ASCII. The name of a pair is both of
 * its marks. */
static void mark_token(Reader *r) {
    unsigned width;
    bool quotes;
    int opening = pl_input_code(r->in, 0, &width), mark = pl_closing(opening, &quotes);
    char closing[5] = "";
    put_character(r);
    if (mark >= 0)
        pl_utf8(closing, (uint32_t)mark);
    for (const char *s = closing; *s; s++)
        put(r, *s);
    put(r, 0);
    r->solitary = mark < 0;
    r->kind = mark < 0 ? NAME : quotes ? QUOTED : OPENING;
    if (r->kind == QUOTED) {
        r->marks = r->recovering ? NULL : intern(r->p, r->buf);
        r->len = 0;
        quoted(r, opening, mark, false);
        put(r, 0);
    }
    if (!r->recovering)
        r->text = intern(r->p, r->buf);
}
/* The token is the bracket that closes the pair NAME. */
static bool closed_by(Reader *r, Name pair) {
    return r->kind == NAME && r->solitary && pl_code(&pair) >= 0 && !strcmp(r->text, pair);
}
static void advance(Reader *r) {
    r->kind = END;
    r->quote = 0;
    r->literal = r->solitary = false;
    r->text = NULL;
    if (r->p->error)
        return;
    if (!r->skipped)
        skip(r);
    r->skipped = false;
    r->gap = r->layout;
    r->ended = r->until;
    if (r->p->error)
        return;
    r->began = r->in->characters;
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
    if (c >= 128) {
        CharClass first = ahead(r);
        if (first == CHAR_BRACKET) {
            mark_token(r);
            return;
        }
        r->kind = first == CHAR_CAPITAL && !r->syntax.var_prefix ? VAR_NAME : NAME;
        if (first == CHAR_EXTENDER || first == CHAR_OTHER) {
            if (!reordered(r))
                syntax(r, "illegal_character");
            return;
        }
        put_character(r);
        while ((first == CHAR_CAPITAL || first == CHAR_LETTER) && pl_word_class(ahead(r)))
            put_character(r);
        put(r, 0);
        if (!r->recovering)
            r->text = intern(r->p, r->buf);
        return;
    }
    bool mapped_quote = (c == 39 || c == '"' || c == '`') && pl_peek(r->in, 0) != c;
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
        if (r->syntax.var_prefix ? c == '_' : pl_variable_start(c))
            r->kind = VAR_NAME;
        put(r, c);
        while (pl_word_class(ahead(r)))
            put_character(r);
    } else if (c == '\'' || c == '"' ||
               (c == '`' && pl_swi(r->p) && strcmp(form(r, c), "symbol_char"))) {
        /* In atom mode double quotes have the same syntactic roles as
         * single quotes, including operator and functor positions. */
        if (c == '"' && strcmp(form(r, c), "atom"))
            r->kind = DOUBLE_QUOTE;
        if (c == '`')
            r->kind = BACK_QUOTE;
        r->quote = c;
        quoted(r, c, 0, mapped_quote);
    } else if (pl_graphic(c)) {
        put(r, c);
        while (pl_graphic(peek(r, 0)))
            put(r, take(r));
    } else if (c == ',' || c == ';' || c == '!')
        put(r, c);
    else {
        syntax(r, "illegal_character");
        return;
    }
    put(r, 0);
    for (const char *ptr = r->buf; *ptr;) {
        int scalar = pl_code(&ptr);
        if (scalar < 0 || (!scalar && !r->quote)) {
            syntax(r, "character");
            return;
        }
    }
    if (!r->recovering)
        r->text = intern(r->p, r->buf);
    r->literal = r->kind == NAME && r->quote && pl_swi(r->p) &&
                 (pl_plain_name(r->p, r->buf) || !strcmp(r->buf, "."));
}
/* Most clauses need just a few slots. Index larger sets by the
 * interned name, keeping the vector in first-occurrence order for read_term.
 * The anonymous variable is always fresh and never indexed. */
static void note_name(Reader *r, Name name, size_t index) {
    if (index >= UINT32_MAX ||
        cetta_u64_index_insert(&r->p->reader_names, (uintptr_t)name, (uint32_t)index) !=
            CETTA_GSLT_U32_INDEX_INSERTED_V1)
        pl_exhausted();
}
static Term *read_var(Reader *r, Name name) {
    Vars *vars = r->vars;
    if (strcmp(name, "_")) {
        if (!r->indexed && vars->len >= 16) {
            r->indexed = true;
            for (size_t i = 0; i < vars->len; i++) {
                Name prior = vars->items[i].name;
                if (strcmp(prior, "_"))
                    note_name(r, prior, i);
            }
        }
        if (r->indexed) {
            uint32_t i;
            if (cetta_u64_index_find(&r->p->reader_names, (uintptr_t)name, &i)) {
                vars->items[i].uses++;
                return vars->items[i].var;
            }
            note_name(r, name, vars->len);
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
/* SWI takes a prefix operator before an infix operator as an atom, unless
 * that has no right operand and so is an atom itself. */
static bool infix_ahead(Reader *r) {
    if (r->kind != NAME || r->literal || peek(r, 0) == '(' || lookup(r->p, r->text, 0))
        return false;
    if (!lookup(r->p, r->text, 1))
        return lookup(r->p, r->text, 2);
    if (!r->skipped)
        skip(r);
    int c = peek(r, 0), next = peek(r, 1);
    return c != EOF && !strchr(")]}|,", c) &&
           (c != '.' || (next != EOF && !layout(next) && next != '%'));
}
static bool comma(Reader *r) {
    return !r->quote && r->kind == NAME && !strcmp(r->text, ",");
}
/* A complete term is followed by a token that cannot continue it. */
static void unexpected(Reader *r) {
    bool closing = r->kind == ')' || r->kind == ']' || r->kind == '}';
    bool operator = r->kind == NAME && !r->literal &&
                    (lookup(r->p, r->text, 1) || lookup(r->p, r->text, 2));
    syntax(r, closing ? "cannot_start_term" : operator ? "operator_clash" : "operator_expected");
}
static bool numeric_token(Reader *r) {
    return r->kind == NUM || r->kind == MIN_MAG || r->kind == LARGE_MAG;
}
static Term *read_numeric(Reader *r, bool negative) {
    if (r->kind == NUM) {
        Term *t = r->number;
        if (!negative)
            return t;
        if (pl_exact_leaf(pl_tag(t)))
            return pl_fraction(r->p, pl_big_text(t), true);
        return pl_tag(t) == INTEGER ? integer(r->p, -pl_i64(t)) : real(r->p, -pl_f64(t));
    }
    if (r->kind == MIN_MAG && negative)
        return integer(r->p, INT64_MIN);
    if (pl_swi(r->p)) {
        CettaBigInteger value, base, next;
        cetta_big_init(&value);
        cetta_big_init(&base);
        cetta_big_init(&next);
        bool ok = r->base == 10 ? cetta_big_set_text(&value, r->buf)
                                : cetta_big_set_i64(&base, r->base);
        if (r->base != 10)
            for (const char *s = r->buf; ok && *s; s++)
                ok = cetta_big_operation(CETTA_EXACT_INTEGER_V1_MUL, &value, &value, &base) &&
                     cetta_big_set_i64(&next, digit(*s)) &&
                     cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, &value, &value, &next);
        if (ok && negative)
            ok = cetta_big_neg(&value, &value);
        Atom *number = ok ? cetta_big_atom(r->p->heap, &value) : NULL;
        cetta_big_free(&value);
        cetta_big_free(&base);
        cetta_big_free(&next);
        if (number)
            return pl_owned_leaf(r->p, number);
        pl_error(r->p, "resource_error", "memory", NULL);
        return NULL;
    }
    pl_error(r->p, "representation_error", negative ? "min_integer" : "max_integer", NULL);
    return NULL;
}
/* SWI reads arguments and list elements up to priority 1200. The comma, and
 * in a list the bar, then separates them and is no operator. In ISO their
 * priority is at most 999, which excludes both. */
enum { COMMA_SEPARATES = 1, BAR_SEPARATES = 2 };
/* The expression being read: the highest priority it may have, that of its
 * operand so far, and its start. */
typedef struct {
    int max, prec;
    unsigned separators;
    uint64_t from;
} Level;
/* A construct that waits for a term of its own, and the expression around it. */
typedef enum { PREFIXED, INFIXED, PARENTHESES, BRACES, ELEMENT, REST, ARGUMENT, VALUE } Part;
typedef struct {
    Level outer;
    Part part;
    Name name;            /* of the operator, the functor or the pair of brackets */
    uint64_t begin, end;  /* the operator, the functor, or a key of a dict */
    uint64_t colon, value; /* after the key */
    uint64_t body;         /* the braces after the tag */
    Term *first, *last;   /* the left operand, the list so far, or the tag */
    Term *places, *after; /* their places */
    size_t args;
} Open;
/* The unfinished constructs are kept here. A term can nest to any depth. */
typedef struct {
    Level at;
    bool immediate; /* directly after an operator */
    Open *open, few[8];
    size_t depth, room;
    Term **args, *local[16];
    size_t n, cap;
} Parser;
static void enter(Parser *s, Open open, int max, unsigned separators, bool immediate) {
    open.outer = s->at;
    if (s->depth == s->room)
        s->open = pl_spill(s->open, s->few, &s->room, sizeof(*s->open));
    s->open[s->depth++] = open;
    s->at = (Level){.max = max, .separators = separators};
    s->immediate = immediate;
}
/* A term between brackets, separated from the next one by SEPARATORS. */
static void enter_enclosed(Reader *r, Parser *s, Open open, int max, unsigned separators) {
    bool wide = separators && pl_swi(r->p);
    enter(s, open, wide ? 1200 : max, wide ? separators : 0, false);
}
/* Add X to the list from FIRST to LAST. */
static void append(Pl *p, Term **first, Term **last, Term *x) {
    Term *cell = cons(p, x, nil(p));
    if (*last)
        *pl_arg_slot(*last, 1) = cell;
    else
        *first = cell;
    *last = cell;
}
static Term *applied(Reader *r, Parser *s, Open *o) {
    size_t n = s->n - o->args;
    advance(r);
    if (n > PL_MAX_ARITY) {
        pl_error(r->p, "representation_error", "max_arity", NULL);
        return NULL;
    }
    Term *t = pl_application(r->p, o->name, (unsigned)n);
    r->in->functional |= n == 2 && !strcmp(o->name, ".");
    pl_fill(t, 0, s->args + o->args, n);
    s->n = o->args;
    place_compound(r, s->at.from, s->at.from, o->end, o->places);
    return t;
}
/* The arguments of NAME follow. */
static Term *application(Reader *r, Parser *s, Name name) {
    Open open = {.part = ARGUMENT, .name = name, .end = r->ended, .args = s->n};
    advance(r);
    if (r->kind == ')' && pl_swi(r->p))
        return applied(r, s, &open);
    enter_enclosed(r, s, open, 999, COMMA_SEPARATES);
    return NULL;
}
/* The next key of a dict, an atom or a small integer, and its colon. The value
 * follows. */
static bool dict_key(Reader *r, Parser *s, Open *o) {
    Pl *p = r->p;
    Term *key = NULL;
    o->begin = r->began;
    if (r->kind == '[' || r->kind == '{') {
        int close = r->kind == '[' ? ']' : '}';
        advance(r);
        if (r->kind == close)
            key = close == ']' ? nil(p) : atom(p, "{}");
    } else if (r->kind == NAME && !comma(r)) {
        Name name = r->text;
        if (!r->quote && !strcmp(name, "-") && isdigit(peek(r, 0))) {
            advance(r);
            key = numeric_token(r) ? read_numeric(r, true) : NULL;
        } else
            key = pl_named(p, name, 0);
    } else if (numeric_token(r))
        key = read_numeric(r, false);
    if (p->error || !key || !pl_dict_key(key)) {
        if (!p->error)
            syntax(r, key ? "key_domain" : "key_expected");
        return false;
    }
    advance(r);
    o->end = r->ended;
    o->colon = r->began;
    if (r->kind != NAME || strcmp(r->text, ":")) {
        syntax(r, "colon_expected");
        return false;
    }
    advance(r);
    o->value = r->ended;
    if (s->n == s->cap)
        s->args = pl_spill(s->args, s->local, &s->cap, sizeof(*s->args));
    s->args[s->n++] = key;
    return true;
}
static Term *located(Reader *r, Name name, const uint64_t *at, unsigned n, unsigned arity) {
    Term *place = functor(r->p, name, arity);
    for (unsigned i = 0; i < n; ++i)
        *pl_arg_slot(place, i) = integer(r->p, (int64_t)at[i]);
    return place;
}
/* The keys and values since O->args make a dict of the tag. */
static Term *dict(Reader *r, Parser *s, Open *o) {
    Pl *p = r->p;
    size_t n = (s->n - o->args) / 2;
    Term **pairs = s->args + o->args;
    for (size_t i = 0; i < n; ++i)
        pairs[i] = binary(p, "-", pairs[2 * i], pairs[2 * i + 1]);
    pl_sort(p, pairs, n, true, false);
    advance(r);
    s->n = o->args;
    for (size_t i = 1; i < n; ++i)
        if (!pl_compare(p, raw_arg(pairs[i - 1], 0), raw_arg(pairs[i], 0))) {
            pl_fault(p, unary(p, "syntax_error", unary(p, "duplicate_key", raw_arg(pairs[i], 0))));
            r->kind = END;
            return NULL;
        }
    if (2 * n >= PL_MAX_ARITY) {
        pl_error(p, "representation_error", "max_arity", NULL);
        return NULL;
    }
    Term *t = functor(p, PL_DICT, (unsigned)(2 * n + 1));
    *pl_arg_slot(t, 0) = o->first;
    for (unsigned i = 0; i < n; ++i)
        pl_fill(t, 2 * i + 1, (Term *[]){raw_arg(pairs[i], 1), raw_arg(pairs[i], 0)}, 2);
    r->keyed = r->keyed || n > 1;
    if (r->asked && r->asked->places) {
        r->place = located(r, "dict_position", (uint64_t[]){s->at.from, r->ended, s->at.from, o->body},
                           4, 5);
        *pl_arg_slot(r->place, 4) = o->places ? o->places : nil(p);
    }
    return t;
}
/* Braces directly after a TAG make a dict of it. NULL if a value comes first,
 * or after an error. */
static Term *tagged(Reader *r, Parser *s, Term *tag) {
    Open open = {.part = VALUE, .first = tag, .args = s->n, .body = r->began};
    advance(r);
    if (r->kind == '}')
        return dict(r, s, &open);
    if (dict_key(r, s, &open))
        enter_enclosed(r, s, open, 1200, COMMA_SEPARATES);
    return NULL;
}
/* The token closes the innermost pair of brackets, as only one beyond ASCII
 * is also a name. */
static bool closes(Reader *r, const Parser *s) {
    size_t i = r->solitary ? s->depth : 0;
    while (i && s->open[i - 1].part <= INFIXED)
        --i;
    return i && s->open[i - 1].part == BRACES && s->open[i - 1].name &&
           closed_by(r, s->open[i - 1].name);
}
static bool operand(Reader *r, const Parser *s) {
    return numeric_token(r) || r->kind == VAR_NAME || r->kind == DOUBLE_QUOTE ||
           r->kind == BACK_QUOTE || r->kind == OPENING || r->kind == QUOTED ||
           (r->kind == NAME && !comma(r) && !closes(r, s)) || r->kind == '(' || r->kind == '[' ||
           r->kind == '{';
}
/* The text of the token, in the form of text between QUOTEs. */
static Term *quoted_text(Reader *r, int quote) {
    Name value = form(r, quote);
    return !strcmp(value, "string") ? pl_string_text(r->p, r->text)
           : !strcmp(value, "atom") ? pl_named(r->p, r->text, 0)
                                    : pl_chars(r->p, r->text, !strcmp(value, "codes"));
}
/* Read an operand. NULL after an error, or if a construct was entered whose
 * own term comes first. */
static Term *start(Reader *r, Parser *s) {
    Pl *p = r->p;
    Term *t = NULL;
    uint64_t from = s->at.from = r->began;
    s->at.prec = 0;
    switch (r->kind) {
    case '(':
        advance(r);
        enter_enclosed(r, s, (Open){.part = PARENTHESES}, 1200, 0);
        return NULL;
    case '[':
    case '{': {
        bool list = r->kind == '[';
        advance(r);
        if (r->kind != (list ? ']' : '}')) {
            if (list)
                enter_enclosed(r, s, (Open){.part = ELEMENT}, 999, COMMA_SEPARATES | BAR_SEPARATES);
            else
                enter_enclosed(r, s, (Open){.part = BRACES}, 1200, 0);
            return NULL;
        }
        advance(r);
        if (r->kind == '(' && !r->gap)
            return application(r, s, intern(p, list ? "[]" : "{}"));
        t = list ? nil(p) : atom(p, "{}");
        place(r, "-", from, 0, NULL, NULL, NULL);
        return t;
    }
    case NUM:
    case MIN_MAG:
    case LARGE_MAG:
        t = read_numeric(r, false);
        advance(r);
        place(r, "-", from, 0, NULL, NULL, NULL);
        return t;
    case DOUBLE_QUOTE:
    case BACK_QUOTE: {
        t = quoted_text(r, r->quote);
        advance(r);
        place(r, "string_position", from, 0, NULL, NULL, NULL);
        return t;
    }
    case QUOTED: {
        Name marks = r->marks;
        t = quoted_text(r, '"');
        advance(r);
        place(r, "string_position", from, 0, NULL, NULL, NULL);
        return unary(p, marks, t);
    }
    case OPENING: {
        Name pair = r->text;
        advance(r);
        if (!closed_by(r, pair)) {
            enter_enclosed(r, s, (Open){.part = BRACES, .name = pair}, 1200, 0);
            return NULL;
        }
        advance(r);
        if (r->kind == '(' && !r->gap)
            return application(r, s, pair);
        place(r, "-", from, 0, NULL, NULL, NULL);
        return pl_named(p, pair, 0);
    }
    case VAR_NAME:
        t = read_var(r, r->text);
        advance(r);
        if (r->kind == '{' && !r->gap && pl_swi(p))
            return tagged(r, s, t);
        place(r, "-", from, 0, NULL, NULL, NULL);
        return t;
    case NAME: break;
    case '|': syntax(r, "quoted_punctuation"); return NULL;
    case STOP: syntax(r, s->immediate ? "operator_balance" : "end_of_clause"); return NULL;
    default: syntax(r, "cannot_start_term"); return NULL;
    }
    Name name = r->text;
    bool literal = r->literal, solitary = r->solitary;
    bool tag = pl_swi(p) && !solitary && (r->quote || (strcmp(name, ";") && strcmp(name, "!")));
    Name shape = r->quote == '"' ? "string_position" : "-";
    if (comma(r) || closes(r, s)) {
        syntax(r, comma(r) ? "quoted_punctuation" : s->immediate ? "operator_balance" : "cannot_start_term");
        return NULL;
    }
    advance(r);
    if (r->kind == '(' && !r->gap && !solitary)
        return application(r, s, name);
    if (r->kind == '{' && !r->gap && tag)
        return tagged(r, s, pl_named(p, name, 0));
    if (!literal && !strcmp(name, "-") && numeric_token(r) && !(r->gap && pl_swi(p))) {
        t = read_numeric(r, true);
        advance(r);
        place(r, "-", from, 0, NULL, NULL, NULL);
        return t;
    }
    Operator *op = literal ? NULL : lookup(p, name, 0);
    if (op && operand(r, s) && !(pl_swi(p) && infix_ahead(r))) {
        if (op->priority <= s->at.max) {
            s->at.prec = op->priority;
            enter(s, (Open){.part = PREFIXED, .name = name, .begin = from, .end = r->ended},
                  op->priority - (op->spec[1] == 'x'), s->at.separators, true);
            return NULL;
        }
        if (pl_swi(p)) {
            syntax(r, "operator_clash");
            return NULL;
        }
    }
    /* An operator as an atom is legal in an argument or inside
     * parentheses. Its priority of 1201 precludes a direct use
     * as either operand of another operator. */
    if (p->strict && !literal && (op || lookup(p, name, 1) || lookup(p, name, 2))) {
        if (s->immediate) {
            syntax(r, "operator_balance");
            return NULL;
        }
        s->at.prec = 1201;
    }
    t = pl_named(p, name, 0);
    place(r, shape, from, 0, NULL, NULL, NULL);
    return t;
}
/* Read the operators after the operand T. NULL if the right operand of one
 * comes first. */
static Term *continued(Reader *r, Parser *s, Term *t) {
    Pl *p = r->p;
    Level *at = &s->at;
    while (r->kind == NAME ||
           (r->kind == '|' && at->max > 1000 && !(at->separators & BAR_SEPARATES))) {
        if (comma(r) && at->separators & COMMA_SEPARATES)
            break;
        Name name = r->kind == '|' ? intern(p, "|") : r->text;
        /* In SWI, needless quotes make an operator a plain atom. */
        if (r->literal)
            break;
        Operator *op = lookup(p, name, 1);
        if (!op)
            op = lookup(p, name, 2);
        if (!op || op->priority > at->max || at->prec > op->priority - (op->spec[0] == 'x'))
            break;
        at->prec = op->priority;
        uint64_t begin = r->began;
        Term *left = r->place;
        advance(r);
        if (category(op->spec) != 2) {
            enter(s, (Open){.part = INFIXED, .name = op->name, .begin = begin, .end = r->ended,
                            .first = t, .places = left},
                  op->priority - (op->spec[2] == 'x'), at->separators, true);
            return NULL;
        }
        t = unary(p, op->name, t);
        place_compound(r, at->from, begin, r->ended, listed(r, left, NULL));
    }
    return t;
}
/* Give the expression T to the construct that waits for it. NULL after an
 * error, or if the construct has another term to read. */
static Term *finished(Reader *r, Parser *s, Term *t) {
    Pl *p = r->p;
    Open *o = &s->open[s->depth - 1];
    int close = o->part == ARGUMENT ? ')' : o->part == VALUE ? '}' : ']';
    s->immediate = false;
    switch (o->part) {
    case PREFIXED:
        s->at = o->outer;
        s->depth--;
        place_compound(r, o->begin, o->begin, o->end, listed(r, r->place, NULL));
        return unary(p, o->name, t);
    case INFIXED:
        s->at = o->outer;
        s->depth--;
        place_compound(r, s->at.from, o->begin, o->end,
                       listed(r, o->places, listed(r, r->place, NULL)));
        r->in->functional |= !strcmp(o->name, ".");
        return binary(p, o->name, o->first, t);
    case PARENTHESES:
    case BRACES: {
        bool braces = o->part == BRACES;
        Term *inner = r->place;
        Name pair = o->name;
        s->at = o->outer;
        s->depth--;
        if (pair ? !closed_by(r, pair) : r->kind != (braces ? '}' : ')')) {
            unexpected(r);
            return NULL;
        }
        advance(r);
        place(r, braces ? "brace_term_position" : "parentheses_term_position", s->at.from, 1, inner,
              NULL, NULL);
        return braces ? unary(p, pair ? pair : "{}", t) : t;
    }
    case VALUE:
        if (r->place) {
            Term *place = located(r, "key_value_position",
                                  (uint64_t[]){o->begin, r->ended, o->colon, o->value}, 4, 7);
            Term *key = located(r, "-", (uint64_t[]){o->begin, o->end}, 2, 2);
            pl_fill(place, 4, (Term *[]){s->args[s->n - 1], key, r->place}, 3);
            r->place = place;
        }
        /* fallthrough */
    case ARGUMENT:
        if (s->n == s->cap)
            s->args = pl_spill(s->args, s->local, &s->cap, sizeof(*s->args));
        s->args[s->n++] = t;
        break;
    case ELEMENT: append(p, &o->first, &o->last, t); break;
    case REST:
        *pl_arg_slot(o->last, 1) = t;
        if (comma(r) || r->kind == '|') {
            syntax(r, "list_rest");
            return NULL;
        }
    }
    Term *tail = o->part == REST ? r->place : NULL;
    if (o->part != REST) {
        if (r->place)
            append(p, &o->places, &o->after, r->place);
        if (comma(r) || (o->part == ELEMENT && r->kind == '|')) {
            if (r->kind == '|')
                o->part = REST;
            advance(r);
            if (o->part == VALUE)
                dict_key(r, s, o);
            return NULL;
        }
    }
    if (r->kind != close) {
        unexpected(r);
        return NULL;
    }
    s->at = o->outer;
    s->depth--;
    if (o->part == ARGUMENT)
        return applied(r, s, o);
    if (o->part == VALUE)
        return dict(r, s, o);
    advance(r);
    place(r, "list_position", s->at.from, 2, o->places, tail ? tail : atom(p, "none"), NULL);
    return o->first;
}
static Term *parse(Reader *r, int max) {
    Pl *p = r->p;
    Parser s = {.at.max = max, .room = 8, .cap = 16};
    s.open = s.few;
    s.args = s.local;
    Term *t = NULL;
    do {
        if (!t)
            t = start(r, &s);
        while (t && !p->error && (t = continued(r, &s, t)) && s.depth && !p->error)
            if (!(t = finished(r, &s, t)))
                break;
    } while (!p->error && !(t && !s.depth));
    if (s.open != s.few)
        pl_drop(s.open);
    if (s.args != s.local)
        pl_drop(s.args);
    return p->error ? NULL : t;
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
        if (r->unclosed && pl_swi(p)) {
            /* This explains any other irregularity. */
            error = p->error;
            break;
        }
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
PlSyntax pl_plain_syntax(Pl *p) {
    return (PlSyntax){.double_quotes = intern(p, pl_swi(p) ? "string" : "codes"),
                      .back_quotes = intern(p, "codes")};
}
Term *pl_read(Pl *p, Input *in, Vars *vars) {
    return pl_read_with(p, in, vars, NULL);
}
Term *pl_read_with(Pl *p, Input *in, Vars *vars, PlReading *asked) {
    in->error_line = 0;
    p->read_text = true;
    Reader reader = {.in = in,
                     .p = p,
                     .vars = vars,
                     .conversions = p->conversion ? p->conversions : NULL,
                     .syntax = asked ? asked->syntax : p->syntax,
                     .asked = asked};
    if (asked && asked->comments) {
        asked->found = nil(p);
        reader.note = &asked->found;
    }
    skip(&reader);
    if (asked)
        here(&reader, asked->at);
    advance(&reader);
    in->term_line = reader.line;
    if (in->file && ferror(in->file))
        pl_error(p, "system_error", NULL, NULL);
    Term *t = NULL;
    if (reader.kind == STOP && in->term_text && pl_swi(p))
        syntax(&reader, "end_of_string");
    else if (reader.kind != END) {
        t = parse(&reader, 1200);
        if (reader.kind != STOP)
            unexpected(&reader);
    }
    if (p->error) {
        in->error_line = reader.line;
        in->error_column = reader.column;
    }
    if (p->error && !reader.stopped)
        recover(&reader);
    if (pl_swi(p) && p->error && reader.malformed && !reader.stopped) {
        /* No end was found, which explains any other irregularity. */
        p->error = NULL;
        syntax(&reader, "end_of_file");
    }
    if (reader.indexed)
        cetta_u64_index_free(&p->reader_names);
    if (reader.buf != reader.word)
        pl_drop(reader.buf);
    if (asked && asked->places) {
        reader.ended = asked->at[0];
        if (!reader.place)
            place(&reader, "-", asked->at[0], 0, NULL, NULL, NULL);
        asked->place = reader.place;
    }
    return p->error ? NULL : t;
}

Term *pl_read_number(Pl *p, Name text) {
    /* SWI allows layout before the number and a sign +, but no comment. */
    bool wrong = false;
    if (pl_swi(p)) {
        while (*text && isspace((unsigned char)*text))
            ++text;
        bool plus = *text == '+';
        text += plus;
        wrong = !isdigit((unsigned char)text[!plus && *text == '-']);
    }
    Input in = {.text = text, .line = 1};
    /* Character lists supply literal digits. Leave the session flag
     * untouched even if the numeric reader exhausts its workspace. */
    Reader r = {.in = &in, .p = p};
    if (!wrong)
        advance(&r);
    bool negative = r.kind == NAME && !strcmp(r.text, "-");
    if (negative)
        advance(&r);
    Term *value = NULL;
    if (!p->error && !wrong && numeric_token(&r) && peek(&r, 0) == EOF)
        value = read_numeric(&r, negative);
    else if (!p->error)
        syntax(&r, pl_swi(p) ? "illegal_number" : "number");
    if (r.buf != r.word)
        pl_drop(r.buf);
    return value;
}
