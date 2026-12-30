#define _POSIX_C_SOURCE 200809L
#include "activation.h"
#include "big_integer.h"
#include "u64_index.h"
#include "utf8.h"
#include <assert.h>
#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <poll.h>
#include <unistd.h>

/* The bytes that the lookahead stands for. */
static size_t looked_at(const Input *in) {
    size_t n = 0;
    for (unsigned i = 0; i < in->buffered; i++)
        n += in->look[i].bytes;
    return n;
}
/* An operation of P begins to read. If a signal may interrupt it, what it takes
 * stays in the buffer. */
void pl_note_start(Pl *p, Input *in) {
    PlBuffer *b = in->buffer;
    b->heeding = p && in->file && in->direct &&
                 (p->heeded || p->workers || p->run.worker || pl_wake_deadline(p)) ? p : NULL;
    b->began = in->taken - looked_at(in);
    b->from = in->at;
}
void pl_give_back(Input *in) {
    in->taken = in->buffer->began;
    in->at = in->buffer->from;
    in->buffered = in->part = 0;
}
bool pl_refill(Input *in) {
    PlBuffer *b = in->buffer;
    if (b->ended || b->failed)
        return false;
    if (b->terminal && !b->prompted && (!in->file || in->direct || b->line_ended))
        pl_ask(b->terminal, in);
    if (!in->file) {
        /* The whole text is there. It comes in parts all the same. */
        size_t left = b->room - b->held, part = left < b->block ? left : b->block;
        b->held += part;
        b->ended = !part;
        return part;
    }
    size_t more = in->direct ? b->block : 1;
    if (b->room - b->held < more) {
        size_t gone = in->keeps ? 0 : in->taken - looked_at(in) - in->part;
        if (b->heeding && gone > b->began)
            gone = b->began;
        if (gone) {
            memmove(b->bytes, b->bytes + gone, b->held - gone);
            b->held -= gone;
            in->taken -= gone;
            b->began -= gone;
        }
        size_t room = b->room > b->block ? b->room : b->block + sizeof(in->look);
        while (room - b->held < more)
            room *= 2;
        char *bytes = room == b->room ? b->bytes : realloc(b->bytes, room);
        if (!bytes)
            pl_exhausted();
        b->bytes = bytes;
        b->room = room;
    }
    if (!in->direct) {
        int c = fgetc(in->file);
        b->line_ended = c == '\n' || c == EOF;
        if (c != EOF)
            b->bytes[b->held++] = (char)c;
        else if (ferror(in->file))
            b->failed = errno ? errno : EIO;
        else
            b->ended = true;
        return c != EOF;
    }
    int fd = fileno(in->file);
    if (b->limited || b->heeding) {
        struct pollfd input = {.fd = fd, .events = POLLIN};
        b->deadline = b->limited ? pl_seconds() + b->patience : INFINITY;
        int ready = pl_wait_io(b->heeding, &input, 1, b->deadline);
        if (ready <= 0) {
            b->prompted = ready < 0 && b->terminal;
            b->failed = ready ? EINTR : ETIMEDOUT;
            return false;
        }
    }
    b->prompted = false;
    ssize_t n;
    do
        n = read(fd, b->bytes + b->held, more);
    while (n < 0 && errno == EINTR);
    if (n < 0)
        b->failed = errno;
    else
        b->held += (size_t)n;
    b->ended = !n;
    return n > 0;
}
static int next_byte(Input *in) {
    if (in->text)
        return *in->text ? (unsigned char)*in->text++ : EOF;
    PlBuffer *b = in->buffer;
    if (!b)
        return fgetc(in->file);
    if (in->taken == b->held && !pl_refill(in))
        return EOF;
    return (unsigned char)b->bytes[in->taken++];
}
/* One more byte of the character that is being decoded. */
static int another_byte(Input *in) {
    int c = next_byte(in);
    in->part += c != EOF;
    return c;
}
enum { NO_START = PL_WRONG, NO_CONTINUATION, NO_SEQUENCE, SURROGATE, LONE_TRAIL, NO_TRAIL,
       HALF_UNIT, NO_SCALAR, HALF_SCALAR };
Name pl_wrong_bytes(int code) {
    static const Name reasons[] = {
        "Illegal UTF-8 start",         "Illegal UTF-8 continuation", "Illegal UTF-8 sequence",
        "UTF-8 surrogate code point",  "Lone UTF-16 trail surrogate", "Illegal UTF-16 continuation",
        "EOF in unicode character",    "Illegal UCS character",       "EOF in UCS character"};
    return code < PL_WRONG ? "non-ASCII character" : reasons[code - PL_WRONG];
}
static int utf8_character(Input *in, int first) {
    unsigned n = first < 0xc0 || first > 0xf7 ? 1 : first < 0xe0 ? 2 : first < 0xf0 ? 3 : 4;
    uint8_t bytes[4] = {(uint8_t)first};
    if (n == 1)
        return NO_START;
    while (in->part < n) {
        int c = another_byte(in);
        if (c < 0x80 || c > 0xbf) {
            if (c == EOF)
                return NO_CONTINUATION;
            /* This one belongs to the next character. */
            in->part--;
            if (in->text)
                in->text--;
            else if (in->buffer)
                in->taken--;
            else
                ungetc(c, in->file);
            return NO_CONTINUATION;
        }
        bytes[in->part - 1] = (uint8_t)c;
    }
    uint32_t value, width;
    return cetta_utf8_decode_one(bytes, n, 0, &value, &width) ? (int)value
           : first == 0xed                                    ? SURROGATE
                                                              : NO_SEQUENCE;
}
static int code_unit(Input *in, int first) {
    unsigned width = pl_unit_width(in->encoding);
    bool big = in->encoding == PL_UTF_16BE;
    uint32_t unit = 0;
    for (unsigned i = 0; i < width; i++) {
        int c = i ? another_byte(in) : first;
        if (c == EOF)
            return !i ? EOF : width == 2 ? HALF_UNIT : HALF_SCALAR;
        unit |= (uint32_t)c << 8 * (big ? width - 1 - i : i);
    }
    return unit < PL_WRONG ? (int)unit : NO_SCALAR;
}
/* The character that starts with the byte FIRST. */
static int character(Input *in, int first) {
    if (first == EOF || in->encoding == PL_LATIN_1 || in->encoding == PL_ASCII)
        return first;
    if (in->encoding == PL_UTF_8)
        return first < 0x80 ? first : utf8_character(in, first);
    int c = code_unit(in, first);
    if (c < 0xd800 || c > 0xdfff)
        return c;
    if (in->encoding == PL_WIDE)
        return NO_SCALAR;
    if (c >= 0xdc00)
        return LONE_TRAIL;
    int trail = code_unit(in, another_byte(in));
    return trail == EOF                         ? HALF_UNIT
           : trail >= 0xdc00 && trail <= 0xdfff ? 0x10000 + ((c - 0xd800) << 10) + (trail - 0xdc00)
                                                : NO_TRAIL;
}
/* Look at one more character. */
static void look_ahead(Input *in) {
    int c = next_byte(in);
    in->part = c != EOF;
    if (in->decodes || c >= 0x80)
        c = character(in, c);
    while (c == '\r' && in->newline != PL_POSIX) {
        uint32_t before = in->part;
        int next = character(in, another_byte(in));
        if (in->newline == PL_DETECT && next != '\n') {
            in->taken -= in->part - before;
            in->part = before;
            break;
        }
        in->newline = PL_DOS;
        c = next;
    }
    if (in->buffer && in->buffer->failed) {
        /* The rest of this character can still come. */
        in->taken -= in->part;
        in->part = 0;
        c = EOF;
    }
    in->look[in->buffered++] = (PlSeen){c, in->part};
    in->part = 0;
}
void pl_reread(Input *in, PlEncoding encoding, PlNewline newline) {
    if (in->buffer) {
        in->taken -= looked_at(in);
        in->buffered = 0;
    }
    in->encoding = (uint8_t)encoding;
    in->newline = (uint8_t)newline;
    in->decodes = encoding != PL_UTF_8 || newline != PL_POSIX;
}
int pl_peek(Input *in, unsigned k) {
    assert(k < PL_LOOKAHEAD);
    while (in->buffered <= k)
        look_ahead(in);
    return in->look[k].code;
}
int pl_get(Input *in) {
    int c = pl_peek(in, 0);
    uint32_t bytes = in->look[0].bytes;
    if (--in->buffered)
        memmove(in->look, in->look + 1, in->buffered * sizeof(*in->look));
    if (c == EOF)
        return c;
    in->at.bytes += bytes;
    if (in->copy) {
        char text[4];
        uint32_t shown = c < PL_WRONG ? (uint32_t)c : PL_REPLACEMENT;
        pl_transmit(in->copy, text, cetta_utf8_encode(shown, (uint8_t *)text));
    }
    if (c >= ' ' && c < 0x7f && !in->at.escape) {
        in->at.characters++;
        in->at.column++;
    } else
        pl_count_character(&in->at, c < PL_WRONG ? (uint32_t)c : PL_REPLACEMENT);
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
void pl_op(Pl *p, Name module, int priority, Name spec, Name name) {
    int kind = spec[0] == 'f' ? PL_PREFIX : spec[2] ? PL_INFIX : PL_POSTFIX;
    name = intern(p, name);
    pl_name_symbol(p, name);
    Operator **all = pl_operators_of(p, name), *op = all ? *all : NULL;
    if (!all)
        pl_exhausted();
    while (op && (op->module != module || op->kind != kind))
        op = op->other;
    if (!op) {
        op = pl_alloc(&p->db, sizeof(*op));
        *op = (Operator){
            .name = name, .module = module, .kind = kind, .next = p->ops, .other = *all};
        p->ops = *all = op;
    }
    op->priority = priority;
    op->spec = intern(p, spec);
}
static void standard(Pl *p, int priority, Name spec, Name name) {
    pl_op(p, p->system, priority, spec, name);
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
        standard(p, 1050, "xfy", "*->");
        standard(p, 1150, "fx", "meta_predicate");
        standard(p, 1150, "fx", "thread_local");
        standard(p, 1150, "fx", "table");
        standard(p, 700, "xfx", "as");
        standard(p, 600, "xfy", ":");
        standard(p, 400, "yfx", "xor");
        standard(p, 700, "xfx", "=@=");
        standard(p, 700, "xfx", "\\=@=");
        standard(p, 700, "xfx", ":<");
        standard(p, 700, "xfx", ">:<");
        standard(p, 800, "xfx", ":=");
        standard(p, 1200, "xfx", "=>");
        standard(p, 1200, "xfx", "==>");
        standard(p, 400, "yfx", "rdiv");
        standard(p, 1, "fx", "$");
        standard(p, 100, "yfx", ".");
        standard(p, 1150, "fx", "public");
        standard(p, 1150, "fx", "volatile");
        standard(p, 1150, "fx", "module_transparent");
        standard(p, 1150, "fx", "thread_initialization");
    }
    if (!p->strict) {
        standard(p, 1105, "xfy", "|");
        standard(p, 1150, "fx", "dynamic");
        standard(p, 1150, "fx", "discontiguous");
        standard(p, 1150, "fx", "multifile");
        standard(p, 1150, "fx", "initialization");
    }
    for (size_t i = 0; i < sizeof(rows) / sizeof(rows[0]); i++) {
        const char *s = rows[i].names;
        while (*s) {
            char name[16];
            size_t k = strcspn(s, " ");
            memcpy(name, s, k);
            name[k] = '\0';
            standard(p, rows[i].prec, rows[i].spec, name);
            s += k;
            if (*s)
                s++;
        }
    }
}

enum {
    END = 256, STOP, NAME, VAR_NAME, NUM, DOUBLE_QUOTE, BACK_QUOTE, MIN_MAG, LARGE_MAG, FRACTION_MAG,
    OPENING, /* a bracket beyond ASCII. TEXT is the name of its pair */
    QUOTED,  /* a text between a pair of quotation marks beyond ASCII */
    QUOTATION_TEXT
};
/* A place in the text. Its line counts from 1, the others from 0. */
typedef struct {
    uint64_t characters;
    unsigned line, column;
} Spot;
typedef struct {
    Pl *p;
    Input *in;
    Vars *vars;
    Name module; /* whose operators the text has */
    const Conversion *conversions;
    bool indexed;
    int kind, quote; /* the token, and the quotes around it */
    Name text, marks; /* the quotation marks */
    Term *number;
    /* A name between quotes that it needs can be an operator. A bracket or a
     * quotation mark that opens nothing is an atom by itself, but no functor. */
    bool gap, literal, solitary, stopped, recovering;
    bool clashes;  /* it is an operator that cannot follow the one before it */
    bool supplied; /* the full stop, which the text of a single term can lack */
    bool keyed;    /* some terms are not in the order of the text */
    bool unclosed; /* the text ends in a quoted token or a comment */
    PlSyntax syntax;
    PlReading *asked;
    PlMap attached;
    Term **attribute_end, *labels;
    Term *last_quote, *content;
    Term *place, **note;
    Name pending; /* the next token, which was read together with a number */
    int pending_kind;
    Spot pending_at;
    Spot first, token, ended; /* the term, the token, and the end of the one before it */
    Spot blank;               /* the last layout that is no space */
    Spot clash;               /* the end of the operator before the one that CLASHES */
    Spot fault, before;       /* where the text is wrong, and the last such layout then */
    size_t source;            /* so many bytes come before the term */
    size_t *comments, n_comments, room; /* where they begin and end in the text of a term */
    unsigned base;
    char *buf;
    char word[32];
    size_t len, cap;
} Reader;

static const Operator *lookup(const Reader *r, Name name, int kind) {
    return pl_operator(r->p, r->module, name, kind);
}
static Spot spot(const Reader *r) {
    const PlPosition *at = &r->in->at;
    return (Spot){at->characters, (unsigned)at->line, (unsigned)at->column};
}
/* The text is wrong AT this place. The first such place counts. */
static void syntax_at(Reader *r, Spot at, Term *what) {
    if (!r->p->error && !r->recovering) {
        r->fault = at;
        r->before = r->blank;
    }
    pl_fault(r->p, unary(r->p, "syntax_error", what));
    r->kind = END;
}
static void syntax(Reader *r, Name reason) {
    syntax_at(r, r->token, atom(r->p, reason));
}
/* The text ends before what begins AT this place does. In SWI-Prolog this
 * explains any other irregularity. */
static void endless(Reader *r, Spot at, Term *what) {
    if (pl_swi(r->p))
        r->p->error = NULL;
    syntax_at(r, at, what);
    r->fault = at;
    r->stopped = r->unclosed = true;
}
static Term *named_character(Reader *r, Name reason, int c) {
    char bytes[5];
    return unary(r->p, reason, atom(r->p, c > 0 && pl_utf8(bytes, c) ? bytes : ""));
}
bool pl_malformed(const Pl *p) {
    return p->error && has(p->error, "error", 2) && has(arg(p->error, 0), "syntax_error", 1);
}
/* The next character after K others, as it stands in the text. */
static int look(Reader *r, unsigned k) {
    int c = pl_peek(r->in, k);
    return c >= PL_WRONG && pl_swi(r->p) ? PL_REPLACEMENT : c;
}
static int get(Reader *r) {
    int c = look(r, 0);
    pl_get(r->in);
    return c;
}
/* Lookahead never consumes the following sentence. Quoted tokens read the
 * raw input and directives can change the conversion for the next term. */
static int map_character(Reader *r, int c) {
    for (const Conversion *row = r->conversions; row; row = row->next)
        if (row->from == c)
            return row->to;
    return c;
}
static int peek(Reader *r, unsigned k) {
    return map_character(r, look(r, k));
}
static int take(Reader *r) {
    return map_character(r, get(r));
}
/* Put a byte into the token. */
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
static void put_character(Reader *r, int c) {
    char bytes[5];
    if (c > 0 && c < 0x80)
        put(r, c);
    else if (pl_utf8(bytes, (uint32_t)c))
        for (const char *b = bytes; *b; b++)
            put(r, *b);
}
/* The class of the next character. */
static CharClass ahead(Reader *r) {
    int c = peek(r, 0);
    return c >= PL_WRONG ? CHAR_OTHER : pl_char_class(r->p, c);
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
    return mapped ? peek(r, 0) : look(r, 0);
}
static int literal_take(Reader *r, bool mapped) {
    return mapped ? take(r) : get(r);
}
/* A place in SWI's form, from FROM to the end of the last token, with N more
 * arguments. */
static void place(Reader *r, Name shape, uint64_t from, unsigned n, Term *x, Term *y, Term *z) {
    if (!r->asked || !r->asked->places)
        return;
    Term *t = functor(r->p, shape, n + 2);
    pl_fill(t, 0, (Term *[]){integer(r->p, (int64_t)from), integer(r->p, (int64_t)r->ended.characters), x, y, z},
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
    at[0] = r->in->at.characters;
    at[1] = r->in->at.line;
    at[2] = r->in->at.column;
    at[3] = r->in->at.bytes;
}
/* A character that changes the direction of the text around it can show a
 * person another program than the one that runs. */
static bool reordered(Reader *r) {
    int c = look(r, 0);
    if (c < 0x202a || c > 0x2069 || (c > 0x202e && c < 0x2066) || !pl_swi(r->p))
        return false;
    syntax_at(r, r->token, unary(r->p, "bidi_override", integer(r->p, c)));
    return true;
}
/* The end of a line, which also ends a comment. */
static bool line_end(Reader *r) {
    int c = peek(r, 0);
    return c == '\n' ||
           (pl_swi(r->p) && (c == '\r' || c == 0x85 || c == 0x2028 || c == 0x2029));
}
/* A character of a comment. */
static void comment_character(Reader *r) {
    reordered(r);
    int c = take(r);
    if (r->note)
        put_character(r, c);
}
/* A comment, which is noted for whoever asks. False if the text ends in it. */
static bool comment(Reader *r) {
    Pl *p = r->p;
    Input *in = r->in;
    bool whole = true;
    uint64_t at[4];
    here(r, at);
    if (peek(r, 0) == '%')
        for (;;) {
            while (peek(r, 0) != EOF && !line_end(r))
                comment_character(r);
            /* Comments on lines one after the other are a single one. */
            if (peek(r, 0) != '\n' || peek(r, 1) != '%')
                break;
            comment_character(r);
        }
    else {
        comment_character(r);
        comment_character(r);
        while (peek(r, 0) != EOF && !(peek(r, 0) == '*' && peek(r, 1) == '/'))
            comment_character(r);
        whole = peek(r, 0) != EOF;
        for (int i = 0; whole && i < 2; i++)
            comment_character(r);
    }
    if (in->term_text) {
        PUSH_TEMP(r->comments, r->n_comments, r->room, at[3]);
        PUSH_TEMP(r->comments, r->n_comments, r->room, in->at.bytes);
    }
    if (whole && r->note) {
        put(r, 0);
        r->len = 0;
        /* Text positions are relative to the string. A caller asking
         * only for the comments gets no source position for a string. */
        if (in->term_text) {
            at[1]--;
            at[3] = 0;
        }
        Term *where = in->term_text && !r->asked->places ? atom(p, "-") : pl_position(p, at);
        *r->note = cons(p, binary(p, "-", where, pl_string_text(p, r->buf)), nil(p));
        r->note = pl_arg_slot(*r->note, 1);
    }
    return whole;
}
/* Consume only characters that belong to the escape. On a missing digit
 * or terminator the next byte can close the quote or end the sentence. */
static bool escape(Reader *r, bool mapped) {
    Spot at = spot(r);
    int c = literal_peek(r, mapped);
    const char *keys = "abfnrtv\\'\"";
    const char *found = c > 0 && c < 128 ? strchr(keys, c) : NULL;
    bool line = c == '\n' || (pl_swi(r->p) && c == '\r');
    if (found || c == 96 || line) {
        literal_take(r, mapped);
        if (c == '\r' && literal_peek(r, mapped) == '\n')
            literal_take(r, mapped);
        while (line && pl_swi(r->p) &&
               (literal_peek(r, mapped) == ' ' || literal_peek(r, mapped) == '\t'))
            literal_take(r, mapped);
        if (!line)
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
    if (base == 16) {
        literal_take(r, mapped);
        if (!fixed && digit(literal_peek(r, mapped)) < base)
            at = spot(r);
    } else if (digit(c) >= 10) {
        syntax_at(r, at, named_character(r, "undefined_char_escape", c));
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
            syntax_at(r, at, atom(r->p, "Illegal \\u or \\U sequence"));
            return false;
        }
    } else if (pl_swi(r->p) && digits) {
        /* SWI lets the closing backslash be left out. */
        if (literal_peek(r, mapped) == '\\')
            literal_take(r, mapped);
    } else {
        if (!digits && (pl_swi(r->p) || c != 'x'))
            syntax_at(r, at, named_character(r, "undefined_char_escape", c));
        if (pl_swi(r->p))
            return false;
        /* Even a malformed digit sequence can have a closing backslash.
         * Leaving it behind would join it to the following period. */
        while (pl_word_byte(literal_peek(r, mapped))) {
            digits = 0;
            literal_take(r, mapped);
        }
        if (literal_peek(r, mapped) == '\\')
            literal_take(r, mapped);
        else
            digits = 0;
    }
    if (!digits || !cetta_utf8_scalar_valid(value)) {
        syntax_at(r, at, atom(r->p, "Illegal character code"));
        return false;
    }
    put_character(r, (int)value);
    return true;
}
/* Only literal quote delimiters in the input protect the intervening
 * text from conversion. A delimiter created by a mapping is itself part
 * of the converted stream. If a text that starts with Q ends with another
 * MARK, that cannot be doubled inside. */
static void quoted(Reader *r, int q, int mark, bool mapped) {
    for (;;) {
        if (mark && look(r, 0) == mark) {
            get(r);
            return;
        }
        if (reordered(r)) {
            get(r);
            continue;
        }
        int c = literal_take(r, mapped);
        if (c == q && !mark) {
            if (literal_peek(r, mapped) != q)
                return;
            literal_take(r, mapped);
        } else if (c == EOF || (c == '\n' && !pl_swi(r->p))) {
            Term *what = named_character(r, "end_of_file_in_quoted", q);
            if (c == EOF)
                endless(r, r->token, what);
            else
                syntax_at(r, r->token, what);
            return;
        } else if (!pl_swi(r->p) && (c >= PL_WRONG || c < 32 || c == 127)) {
            syntax(r, "character");
            continue;
        } else if (c == '\\' && !r->syntax.no_escapes) {
            /* Finish the token even after an invalid escape. A dot in the
             * rest of the quoted text is still data. */
            escape(r, mapped);
            continue;
        }
        put_character(r, c);
    }
}
/* A literal apostrophe protects the single quoted character in 0'c.
 * A converted apostrophe instead delimits converted input, as for atoms.
 * Lookahead must respect that rule when checking for a doubled quote. */
static bool character_constant(Reader *r, bool *mapped) {
    *mapped = look(r, 1) != '\'';
    int c = *mapped ? peek(r, 2) : look(r, 2);
    if (c != '\'' && c != '\\')
        return true;
    int next = *mapped ? peek(r, 3) : look(r, 3);
    return c == '\'' ? next == '\'' || pl_swi(r->p) : next != '\n';
}
static bool blanks(Reader *);
/* SWI has a separator between two groups of digits: an underscore, with layout
 * after it, or up to base 10 a single space. */
static bool next_group(Reader *r, int base) {
    if (!pl_swi(r->p))
        return false;
    if (peek(r, 0) == ' ' && base <= 10 && digit(peek(r, 1)) < base) {
        take(r);
        return true;
    }
    if (peek(r, 0) != '_')
        return false;
    Spot at = spot(r);
    take(r);
    if (!r->vars) {
        /* A number by itself has no comments. */
        while (layout(peek(r, 0)))
            take(r);
    } else if (digit(peek(r, 0)) >= base) {
        Term **note = r->note;
        Spot token = r->token;
        r->note = NULL;
        blanks(r);
        r->note = note;
        r->token = token;
    }
    if (digit(peek(r, 0)) < base)
        return true;
    /* No term goes on like this. */
    syntax_at(r, at, atom(r->p, r->vars ? "operator_expected" : "illegal_number"));
    return false;
}
static void digits(Reader *r, int base) {
    do
        while (digit(peek(r, 0)) < base)
            put(r, take(r));
    while (next_group(r, base));
}
static bool follows_operand(const Reader *r, Name name) {
    return lookup(r, name, PL_INFIX) || lookup(r, name, PL_POSTFIX);
}
/* In ISO the text 1e9 is an integer and a name. In a term the iso profile reads
 * a float unless that name is an operator that can follow. The buffer holds the
 * integer, which has WHOLE bytes and ends at BEHIND, and the exponent. The name
 * goes on as any word does. What the number leaves of it is the next token. */
static bool word_is_exponent(Reader *r, size_t whole, Spot behind) {
    size_t taken = r->len;
    Spot end = spot(r);
    while (pl_word_class(ahead(r)))
        put_character(r, take(r));
    bool longer = r->len > taken;
    put(r, 0);
    Name word = intern(r->p, r->buf + whole);
    bool operator = follows_operand(r, word);
    if (operator || longer) {
        r->pending = operator ? word : intern(r->p, r->buf + taken);
        r->pending_at = operator ? behind : end;
        const char *first = r->pending;
        r->pending_kind = pl_char_class(r->p, pl_code(&first)) == CHAR_CAPITAL ? VAR_NAME : NAME;
    }
    r->len = operator ? whole : taken;
    return !operator;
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
            Spot quote = spot(r);
            take(r);
            int value = literal_take(r, mapped);
            if (value == EOF && r->in->term_text) {
                endless(r, quote, atom(r->p, "end_of_file"));
                return;
            }
            if (value == '\\' && !r->syntax.no_escapes) {
                if (!escape(r, mapped) || !r->len) {
                    r->p->error = NULL; /* the number as a whole is wrong */
                    syntax(r, "illegal_number");
                    return;
                }
                put(r, 0);
                const char *ptr = r->buf;
                value = pl_code(&ptr);
            } else if (!pl_swi(r->p) && (value < 32 || value == 127 || value >= PL_WRONG))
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
        } else if (radix && pl_swi(r->p)) {
            syntax(r, "illegal_number");
            return;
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
        if (radix <= 36 && r->in->term_text && peek(r, 1) == EOF) {
            endless(r, spot(r), atom(r->p, "end_of_file"));
            return;
        }
        if (radix > 1 && radix <= 36 && digit(peek(r, 1)) < radix) {
            take(r);
            r->len = 0;
            base = radix;
            digits(r, base);
        }
    }
    if (base == 10 && peek(r, 0) == '.' && digit(peek(r, 1)) < 10) {
        fp = true;
        put(r, take(r));
        while (digit(peek(r, 0)) < 10)
            put(r, take(r));
    }
    if (fp || (!r->p->strict && base == 10)) {
        if (peek(r, 0) == 'e' || peek(r, 0) == 'E') {
            unsigned start = (peek(r, 1) == '-' || peek(r, 1) == '+') ? 2 : 1;
            bool word = !fp && !pl_swi(r->p) && r->vars && !r->recovering && peek(r, 0) == 'e';
            if (digit(peek(r, start)) < 10 &&
                !(word && start == 2 && follows_operand(r, intern(r->p, "e")))) {
                size_t whole = r->len;
                Spot behind = spot(r);
                fp = true;
                for (unsigned i = 0; i < start; i++)
                    put(r, take(r));
                while (digit(peek(r, 0)) < 10)
                    put(r, take(r));
                if (word && start == 1)
                    fp = word_is_exponent(r, whole, behind);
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
        bool wrong = isinf(f) ? !(r->p->special_floats & PL_FLOAT_OVERFLOW)
                              : errno == ERANGE && f == 0 && !pl_swi(r->p);
        if (wrong)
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
        if (pl_swi(r->p) && base == 10 && digit(peek(r, 1)) < 10 &&
            (peek(r, 0) == 'r' || (peek(r, 0) == '/' && r->syntax.natural_rationals))) {
            size_t den = r->len;
            take(r);
            r->buf[den - 1] = '/';
            digits(r, 10);
            put(r, 0);
            if (!r->buf[den + strspn(r->buf + den, "0")])
                syntax(r, "illegal_number");
            r->kind = FRACTION_MAG;
        }
    }
}
static Name form(Reader *r, int quote) {
    return quote == '"' ? r->syntax.double_quotes : r->syntax.back_quotes;
}
/* The layout and the comments between two tokens, if there is any. */
static bool blanks(Reader *r) {
    for (bool any = false;; any = true) {
        r->token = spot(r);
        int c = peek(r, 0);
        if (layout(c) || (c >= 128 && ahead(r) == CHAR_LAYOUT)) {
            if (c != ' ')
                r->blank = r->token;
            take(r);
            continue;
        }
        if (c != '%' && (c != '/' || peek(r, 1) != '*'))
            return any;
        if (!comment(r)) {
            endless(r, r->token, atom(r->p, "end_of_file_in_block_comment"));
            return true;
        }
    }
}
static void skip(Reader *r) {
    r->len = 0;
    r->ended = spot(r);
    r->gap = blanks(r);
}
/* A bracket or a quotation mark beyond ASCII. The name of a pair is both of
 * its marks. */
static void mark_token(Reader *r) {
    bool quotes;
    int opening = take(r), mark = pl_closing(opening, &quotes);
    put_character(r, opening);
    if (mark >= 0)
        put_character(r, mark);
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
/* Atom content policies apply to unquoted word atoms. Quoted data,
 * variables and symbolic punctuation keep their spelling. */
static Name word_name(Reader *r) {
    Name mode = r->syntax.unicode_atoms;
    if (mode && *mode != 'a' && r->kind == NAME) {
        Name s = r->buf;
        while (*s && (unsigned char)*s < 128)
            s++;
        if (*s) {
            if (*mode == 'r')
                syntax(r, "non_ascii_atom");
            else if (*mode == 'e' && !r->p->normalizer_module) {
                while (*s)
                    if (!pl_character_width(pl_code(&s))) {
                        syntax(r, "non_nfc_atom");
                        break;
                    }
            } else {
                Name nfc = pl_nfc(r->p, r->buf);
                if (!nfc)
                    return intern(r->p, r->buf);
                if (*mode == 'e' && strcmp(r->buf, nfc))
                    syntax(r, "non_nfc_atom");
                return nfc;
            }
        }
    }
    return intern(r->p, r->buf);
}
/* The same prefix policy applies to source text and explicit reads.
 * A graphic prefix alone remains punctuation. */
bool pl_var_prefix(Pl *p, Atom *x, char *out) {
    if (x->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (x->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", x);
    Name name = pl_symbol_spelling(p, atom_symbol_register_id(x));
    if (!strcmp(name, "false"))
        *out = 0;
    else if (!strcmp(name, "true") || !strcmp(name, "_"))
        *out = '_';
    else if (pl_graphic(*name) && *name != '.' && !name[1])
        *out = *name;
    else
        return pl_atom_domain(p, "var_prefix", x);
    return true;
}
static bool prefixed(Reader *r, int c, unsigned at) {
    if (!r->syntax.var_prefix || c != r->syntax.var_prefix)
        return false;
    int next = peek(r, at);
    return next < PL_WRONG && pl_word_class(pl_char_class(r->p, next));
}
/* After the double bar only the adjacent closing pair is special.
 * The quotation owns its input, even if the caller closes the source
 * stream or suspends while running the syntax predicate. */
static void quotation_text(Reader *r) {
    Pl *p = r->p;
    take(r);
    uint64_t position[4];
    here(r, position);
    position[3] = 0;
    if (r->in->term_text) {
        position[0] = position[2] = 0;
        position[1] = 1;
    }
    for (;;) {
        Spot before = spot(r);
        int c = get(r);
        if (c == EOF) {
            if (before.characters)
                --before.characters;
            endless(r, before, atom(p, "end_of_file_in_quasi_quotation"));
            return;
        }
        if (c == '|' && look(r, 0) == '}') {
            get(r);
            break;
        }
        if (!r->recovering)
            put_character(r, c);
    }
    r->kind = QUOTATION_TEXT;
    if (!r->recovering) {
        put(r, 0);
        r->content = r->asked && r->asked->collect_quotes
            ? pl_chars(p, r->buf, true)
            : binary(p, "$quotation", pl_string_text(p, r->buf), pl_position(p, position));
    }
}

/* With the flag allow_dot_in_atom a dot between two parts of an atom belongs to it. */
static bool word_goes_on(Reader *r) {
    if (pl_word_class(ahead(r)))
        return true;
    int next = r->p->dotted_atoms && r->kind == NAME && peek(r, 0) == '.' ? peek(r, 1) : EOF;
    return next >= 0 && next < PL_WRONG && pl_word_class(pl_char_class(r->p, next));
}
/* With the flag allow_variable_name_as_functor the name of a variable is a functor
 * directly before a parenthesis. */
static void name_functor(Reader *r) {
    if (r->kind == VAR_NAME && r->p->variable_functors && peek(r, 0) == '(')
        r->kind = NAME;
}
/* The token that begins here. */
static void scan(Reader *r) {
    int c = peek(r, 0);
    if (c == EOF) {
        if (!r->in->term_text)
            return;
        r->kind = STOP;
        r->stopped = r->supplied = true;
        /* A space comes with the full stop, unless there is layout. */
        r->token.characters += !r->gap;
        r->token.column += !r->gap;
        return;
    }
    if (digit(c) < 10) {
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
        put_character(r, take(r));
        while ((first == CHAR_CAPITAL || first == CHAR_LETTER) && word_goes_on(r))
            put_character(r, take(r));
        put(r, 0);
        if (!r->recovering)
            r->text = first == CHAR_CAPITAL || first == CHAR_LETTER
                          ? word_name(r) : intern(r->p, r->buf);
        name_functor(r);
        return;
    }
    bool mapped_quote = (c == 39 || c == '"' || c == '`') && look(r, 0) != c;
    take(r);
    if (c == '.' && (layout(peek(r, 0)) || peek(r, 0) == EOF || peek(r, 0) == '%')) {
        r->kind = STOP;
        r->stopped = true;
        return;
    }
    if (c == '|' && pl_swi(r->p) && !r->p->no_quasi_quotations && peek(r, 0) == '|') {
        quotation_text(r);
        return;
    }
    if (c > 0 && strchr("()[]{}|", c)) {
        r->kind = c;
        return;
    }
    r->kind = NAME;
    if (pl_small_letter(c) || pl_variable_start(c) || prefixed(r, c, 0)) {
        if (r->syntax.var_prefix ? c == r->syntax.var_prefix : pl_variable_start(c))
            r->kind = VAR_NAME;
        put(r, c);
        while (word_goes_on(r))
            put_character(r, take(r));
        name_functor(r);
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
        while (pl_graphic(peek(r, 0)) && !prefixed(r, peek(r, 0), 1))
            put(r, take(r));
    } else if (c == ',' || c == ';' || c == '!')
        put(r, c);
    else {
        syntax(r, "illegal_character");
        return;
    }
    put(r, 0);
    if (!r->recovering)
        r->text = !r->quote && (pl_small_letter(c) || pl_variable_start(c))
                      ? word_name(r) : intern(r->p, r->buf);
    r->literal = r->kind == NAME && r->quote && pl_swi(r->p) && strcmp(r->buf, "[]") &&
                 (pl_plain_name(r->p, r->buf) || !strcmp(r->buf, "."));
    r->in->assigns |= r->kind == NAME && pl_assigning(r->buf);
}
static void advance(Reader *r) {
    r->kind = END;
    r->quote = 0;
    r->literal = r->solitary = r->clashes = false;
    r->text = NULL;
    if (r->p->error)
        return;
    if (r->pending) {
        r->kind = r->pending_kind;
        r->text = r->pending;
        r->pending = NULL;
        r->ended = r->token = r->pending_at;
        r->gap = false;
        r->len = 0;
        for (Name c = r->text; *c; ++c)
            put(r, (unsigned char)*c);
        put(r, 0);
        return;
    }
    skip(r);
    if (!r->p->error)
        scan(r);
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
/* The highest priority that the operand before OP can have. */
static int left_max(const Operator *op) {
    return op->priority - (op->spec[0] == 'x');
}
/* In SWI a prefix operator, whose operand can have the priority MAX, is an atom
 * before an infix or a postfix one that takes operands of a higher priority. */
static bool infix_ahead(Reader *r, int max) {
    if (r->kind != NAME || r->literal || peek(r, 0) == '(' || lookup(r, r->text, PL_PREFIX))
        return false;
    const Operator *infix = lookup(r, r->text, PL_INFIX), *postfix = lookup(r, r->text, PL_POSTFIX);
    return (infix && left_max(infix) > max) || (postfix && left_max(postfix) > max);
}
static bool comma(Reader *r) {
    return !r->quote && r->kind == NAME && !strcmp(r->text, ",");
}
/* A complete term is followed by a token that cannot continue it. */
static void unexpected(Reader *r) {
    bool closing = r->kind == ')' || r->kind == ']' || r->kind == '}';
    bool operator = r->kind == NAME && !r->literal &&
                    (lookup(r, r->text, PL_INFIX) || lookup(r, r->text, PL_POSTFIX));
    if (operator)
        syntax_at(r, r->clashes ? r->clash : r->token, atom(r->p, "operator_clash"));
    else
        syntax(r, closing ? "cannot_start_term" : "operator_expected");
}
static bool numeric_token(Reader *r) {
    return r->kind == NUM || r->kind == MIN_MAG || r->kind == LARGE_MAG || r->kind == FRACTION_MAG;
}
static Term *read_numeric(Reader *r, bool negative) {
    /* Apply the sign before normalisation can turn N/D into a large
     * integer, whose canonical spelling no longer contains a slash. */
    if (r->kind == FRACTION_MAG)
        return pl_fraction(r->p, r->buf, negative);
    if (r->kind == NUM) {
        Term *t = r->number;
        if (!negative)
            return t;
        return pl_tag(t) == INTEGER ? integer(r->p, -pl_i64(t))
                                    : real(r->p, pl_signed(r->p, -pl_f64(t)));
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
 * operand so far, the end of the operator that has it, and its start. */
typedef struct {
    int max, prec;
    unsigned separators;
    Spot behind;
    uint64_t from;
} Level;
/* A construct that waits for a term of its own, and the expression around it. */
typedef enum { PREFIXED, INFIXED, PARENTHESES, BRACES, ELEMENT, REST, ARGUMENT, VALUE,
               QUOTATION } Part;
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
    Open open = {.part = ARGUMENT, .name = name, .end = r->ended.characters, .args = s->n};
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
    o->begin = r->token.characters;
    if (r->kind == '[' || r->kind == '{') {
        int close = r->kind == '[' ? ']' : '}';
        advance(r);
        if (r->kind == close)
            key = close == ']' ? nil(p) : atom(p, "{}");
    } else if (r->kind == NAME && !comma(r)) {
        Name name = r->text;
        if (!r->quote && !strcmp(name, "-") && digit(peek(r, 0)) < 10) {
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
    o->end = r->ended.characters;
    o->colon = r->token.characters;
    if (r->kind != NAME || strcmp(r->text, ":")) {
        syntax(r, "colon_expected");
        return false;
    }
    advance(r);
    o->value = r->ended.characters;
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
/* Keep the variable itself at every occurrence. The payloads are
 * imported with the term, including variables mentioned only inside
 * an attribute. Do not bind a label until all its uses have been read. */
static bool variable_fields(Reader *r, Term *tag, Term **fields, size_t count) {
    Pl *p = r->p;
    void **kind = pl_entry(p, &r->attached, tag, NULL);
    for (size_t i = 0; i < count; ++i) {
        Term *key = fields[2*i], *value = fields[2*i+1];
        if (has(key, "=", 0)) {
            if (count != 1 || *kind) {
                syntax(r, *kind == tag ? "duplicate_label_value" : "label_on_attvar");
                return false;
            }
            *kind = tag;
            r->labels = cons(p, binary(p, "=", tag, value), r->labels ? r->labels : nil(p));
            continue;
        }
        if (*kind == tag) {
            syntax(r, "attvar_on_label");
            return false;
        }
        if (!is_atom(key)) {
            pl_type(p, "atom", key);
            return false;
        }
        *kind = r;
        if (!pl_first_visit(p, &r->attached, tag, pl_name(key))) {
            syntax(r, "duplicate_attribute");
            return false;
        }
        kind = pl_entry(p, &r->attached, tag, NULL);
        Term *attr = functor(p, "$attribute", 3);
        pl_fill(attr, 0, (Term *[]){tag, key, value}, 3);
        if (!r->attribute_end)
            r->attribute_end = &r->vars->attributes;
        *r->attribute_end = cons(p, attr, nil(p));
        r->attribute_end = pl_arg_slot(*r->attribute_end, 1);
    }
    return true;
}

/* The keys and values since O->args make a dict of the tag. */
static Term *dict(Reader *r, Parser *s, Open *o) {
    Pl *p = r->p;
    size_t n = (s->n - o->args) / 2;
    Term **pairs = s->args + o->args;
    if (pl_tag(o->first) == VARIABLE && !strcmp(r->syntax.var_tag, "attvar")) {
        if (!variable_fields(r, o->first, pairs, n))
            return NULL;
        advance(r);
        s->n = o->args;
        if (r->asked && r->asked->places)
            place(r, "-", s->at.from, 0, NULL, NULL, NULL);
        return o->first;
    }
    for (size_t i = 0; i < n; ++i)
        pairs[i] = binary(p, "-", pairs[2 * i], pairs[2 * i + 1]);
    pl_sort(p, pairs, n, true, false);
    for (size_t i = 1; i < n; ++i)
        if (!pl_compare(p, raw_arg(pairs[i - 1], 0), raw_arg(pairs[i], 0))) {
            syntax_at(r, r->token, unary(p, "duplicate_key", raw_arg(pairs[i], 0)));
            return NULL;
        }
    advance(r);
    s->n = o->args;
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
        r->place = located(r, "dict_position", (uint64_t[]){s->at.from, r->ended.characters, s->at.from, o->body},
                           4, 5);
        *pl_arg_slot(r->place, 4) = o->places ? o->places : nil(p);
    }
    return t;
}
/* Braces directly after a TAG make a dict of it. NULL if a value comes first,
 * or after an error. */
static Term *tagged(Reader *r, Parser *s, Term *tag) {
    Open open = {.part = VALUE, .first = tag, .args = s->n, .body = r->token.characters};
    advance(r);
    if (r->kind == '}')
        return dict(r, s, &open);
    if (dict_key(r, s, &open))
        enter_enclosed(r, s, open, 1200, COMMA_SEPARATES);
    return NULL;
}
/* The construct around the operators that wait for an operand. */
static const Open *enclosing(const Parser *s) {
    size_t i = s->depth;
    while (i && s->open[i - 1].part <= INFIXED)
        --i;
    return i ? &s->open[i - 1] : NULL;
}
/* The token closes the innermost pair of brackets, as only one beyond ASCII
 * is also a name. */
static bool closes(Reader *r, const Parser *s) {
    const Open *o = r->solitary ? enclosing(s) : NULL;
    return o && o->part == BRACES && o->name && closed_by(r, o->name);
}
static int closer(const Open *o) {
    return o->part == QUOTATION ? QUOTATION_TEXT
           : o->part == PARENTHESES || o->part == ARGUMENT ? ')'
           : o->part == ELEMENT || o->part == REST       ? ']'
                                                         : '}';
}
/* C is between two parts of the construct, and no operator. */
static bool separates(const Parser *s, int c) {
    return s->at.separators & (c == ',' ? COMMA_SEPARATES : c == '|' ? BAR_SEPARATES : 0);
}
/* The token C ends the term, the construct around it or a part of that. */
static bool suits(Reader *r, const Parser *s, int c) {
    const Open *o = enclosing(s);
    return !o                               ? c == '.'
           : o->part == BRACES && o->name ? closed_by(r, o->name)
                                          : c == closer(o) || separates(s, c);
}
static bool operand(Reader *r, const Parser *s) {
    return numeric_token(r) || r->kind == VAR_NAME || r->kind == DOUBLE_QUOTE ||
           r->kind == BACK_QUOTE || r->kind == OPENING || r->kind == QUOTED ||
           (r->kind == NAME && !comma(r) && !closes(r, s)) || r->kind == '(' || r->kind == '[' ||
           r->kind == '{';
}
/* No operand begins with this token. Where it is in its place all the same, the
 * infix operator before it lacks one. SWI names a comma or a semicolon that does. */
static void no_operand(Reader *r, const Parser *s) {
    Pl *p = r->p;
    const Open *o = s->immediate ? &s->open[s->depth - 1] : NULL;
    int c = comma(r) ? ',' : r->kind == STOP ? '.' : r->kind;
    bool pair = closes(r, s), lacks = o && (!pl_swi(p) ? c == '.' || pair
                                                       : o->part == INFIXED && suits(r, s, c));
    if (lacks && pl_swi(p) && !pair && (!strcmp(o->name, ",") || !strcmp(o->name, ";")))
        syntax_at(r, r->token,
              binary(p, "punct", atom(p, o->name), atom(p, (char[]){(char)c, '\0'})));
    else
        syntax(r, lacks                  ? "operator_balance"
                  : c == ',' || c == '|' ? "quoted_punctuation"
                  : c == '.'             ? "end_of_clause"
                                         : "cannot_start_term");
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
    uint64_t from = s->at.from = r->token.characters;
    s->at.prec = 0;
    switch (r->kind) {
    case '(':
        advance(r);
        enter_enclosed(r, s, (Open){.part = PARENTHESES}, 1200, 0);
        return NULL;
    case '[':
    case '{': {
        bool list = r->kind == '[';
        if (!list && pl_swi(p) && !p->no_quasi_quotations && peek(r, 0) == '|') {
            take(r);
            advance(r);
            enter_enclosed(r, s, (Open){.part = QUOTATION}, 1200, BAR_SEPARATES);
            return NULL;
        }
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
        if (!list && pl_swi(p) && operand(r, s)) {
            const Operator *op = lookup(r, pl_name(t), PL_PREFIX);
            if (op && op->priority <= s->at.max) {
                int max = op->priority - (op->spec[1] == 'x');
                if (!infix_ahead(r, max)) {
                    s->at.prec = op->priority;
                    s->at.behind = r->ended;
                    enter(s, (Open){.part = PREFIXED, .name = op->name, .begin = from,
                                    .end = r->ended.characters}, max, s->at.separators, true);
                    return NULL;
                }
            }
        }
        return t;
    }
    case NUM:
    case FRACTION_MAG:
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
        t = read_var(r, r->syntax.var_prefix && r->syntax.var_prefix != '_' &&
                        !strcmp(r->text + 1, "_") ? intern(p, "_") : r->text);
        advance(r);
        if (r->kind == '{' && !r->gap && pl_swi(p)) {
            if (!strcmp(r->syntax.var_tag, "error")) {
                syntax(r, "var_tag");
                return NULL;
            }
            if (!strcmp(r->syntax.var_tag, "#") || !strcmp(r->syntax.var_tag, "warning")) {
                if (!strcmp(r->syntax.var_tag, "warning")) {
                    fprintf(p->err, "Warning: variable tag read as #\n");
                    ++p->statistics.warnings;
                }
                t = atom(p, "#");
            }
            return tagged(r, s, t);
        }
        place(r, "-", from, 0, NULL, NULL, NULL);
        return t;
    case QUOTATION_TEXT:
        syntax(r, "double_bar_outside_quasiquotation");
        return NULL;
    case NAME: break;
    case STOP:
        if (!s->depth && pl_swi(p))
            r->token = spot(r); /* there is nothing before the full stop */
        /* fallthrough */
    default: no_operand(r, s); return NULL;
    }
    if (comma(r) || closes(r, s)) {
        no_operand(r, s);
        return NULL;
    }
    Name name = r->text;
    bool literal = r->literal, solitary = r->solitary;
    bool tag = pl_swi(p) && !solitary && (r->quote || (strcmp(name, ";") && strcmp(name, "!")));
    Name shape = r->quote == '"' ? "string_position" : "-";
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
    const Operator *op = literal ? NULL : lookup(r, name, PL_PREFIX);
    int max = op ? op->priority - (op->spec[1] == 'x') : 0;
    if (op && pl_swi(p) && ((r->kind == '|' && !separates(s, '|')) ||
                            (comma(r) && !separates(s, ',') && max >= 999))) {
        syntax(r, "quoted_punctuation");
        return NULL;
    }
    if (op && pl_swi(p) && r->kind == STOP && enclosing(s)) {
        syntax(r, "end_of_clause");
        return NULL;
    }
    if (op && operand(r, s) && !(pl_swi(p) && infix_ahead(r, max))) {
        if (op->priority <= s->at.max) {
            s->at.prec = op->priority;
            s->at.behind = r->ended;
            enter(s, (Open){.part = PREFIXED, .name = name, .begin = from, .end = r->ended.characters},
                  max, s->at.separators, true);
            return NULL;
        }
        if (pl_swi(p)) {
            syntax_at(r, s->open[s->depth - 1].outer.behind, atom(p, "operator_clash"));
            return NULL;
        }
    }
    /* An operator as an atom is legal in an argument or inside
     * parentheses. Its priority of 1201 precludes a direct use
     * as either operand of another operator. */
    if (p->strict && !literal &&
        (op || lookup(r, name, PL_INFIX) || lookup(r, name, PL_POSTFIX))) {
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
/* The operand at hand is too small for OP. Can what stands around it be the operand
 * of OP instead? */
static bool reaches_out(const Parser *s, const Operator *op) {
    const Open *o = s->depth ? &s->open[s->depth - 1] : NULL;
    return o && (o->part == PREFIXED || o->part == INFIXED) && o->outer.prec <= left_max(op);
}
/* Read the operators after the operand T. NULL if the right operand of one
 * comes first. */
static Term *continued(Reader *r, Parser *s, Term *t) {
    Pl *p = r->p;
    Level *at = &s->at;
    while (r->kind == NAME ||
           (r->kind == '{' && pl_swi(p)) ||
           (r->kind == '|' && at->max > 1000 && !(at->separators & BAR_SEPARATES))) {
        if (comma(r) && at->separators & COMMA_SEPARATES)
            break;
        bool block = r->kind == '{';
        Name name = block ? intern(p, "{}") : r->kind == '|' ? intern(p, "|") : r->text;
        /* In SWI, needless quotes make an operator a plain atom. */
        if (r->literal)
            break;
        const Operator *op = lookup(r, name, PL_INFIX), *behind = lookup(r, name, PL_POSTFIX);
        bool clashes = false;
        if (op && behind && op->priority > at->max && !reaches_out(s, op))
            op = NULL;
        else
            clashes = (op || behind) && at->prec > left_max(op ? op : behind);
        if (!op) {
            op = behind;
            behind = NULL;
        }
        if (clashes && !r->clashes) {
            r->clashes = true;
            r->clash = at->behind;
        }
        if (!op || clashes || op->priority > at->max)
            break;
        uint64_t begin = r->token.characters;
        Term *left = r->place;
        advance(r);
        if (block) {
            if (r->kind != '}') {
                enter_enclosed(r, s, (Open){.part = BRACES, .first = t, .places = left,
                                            .begin = begin}, 1200, 0);
                return NULL;
            }
            advance(r);
        }
        /* A name that can also follow its operand does so where no other begins, and
         * before an operator that takes the whole as its operand. */
        if (behind && (!operand(r, s) || infix_ahead(r, op->priority - (op->spec[2] == 'x'))))
            op = behind;
        if (op->priority > at->max) {
            syntax_at(r, s->depth ? s->open[s->depth - 1].outer.behind : r->ended,
                      atom(p, "operator_clash"));
            return NULL;
        }
        at->prec = op->priority;
        at->behind = r->ended;
        if (op->kind != PL_POSTFIX) {
            enter(s, (Open){.part = INFIXED, .name = op->name, .begin = begin, .end = r->ended.characters,
                            .first = t, .places = left},
                  op->priority - (op->spec[2] == 'x'), at->separators, true);
            return NULL;
        }
        t = unary(p, op->name, t);
        place_compound(r, at->from, begin, r->ended.characters, listed(r, left, NULL));
    }
    return t;
}
/* Only an explicitly declared syntax can be invoked. A client collecting
 * the quotations instead is free to interpret a callable syntax itself. */
static Term *quotation(Reader *r, Parser *s, Term *syntax_term, uint64_t from) {
    Pl *p = r->p;
    if (r->kind != QUOTATION_TEXT) {
        if (r->kind == NAME || operand(r, s))
            unexpected(r);
        else
            syntax(r, "double_bar_expected");
        return NULL;
    }
    Name module = r->module;
    Term *head = syntax_term;
    while (has(head, ":", 2) && is_atom(arg(head, 0))) {
        module = has(arg(head, 0), "user", 0) ? NULL : pl_name(arg(head, 0));
        head = arg(head, 1);
    }
    if (!pl_callable(head)) {
        syntax_at(r, r->token, unary(p, "invalid_quasi_quotation_syntax", syntax_term));
        return NULL;
    }
    if (!r->asked || !r->asked->collect_quotes) {
        Pred *handler = pl_lookup_procedure(p, module, pl_name(head), 4);
        if (!handler)
            handler = pl_pred_in(p, module, pl_name(head), 4, false);
        if (!handler || !handler->quasi_syntax) {
            syntax_at(r, r->token, binary(p, "unknown_quasi_quotation_syntax", syntax_term,
                                          atom(p, module ? module : "user")));
            return NULL;
        }
    }
    Term *result = variable(p), *args = functor(p, "quasi_quotation", 4);
    pl_fill(args, 0, (Term *[]){syntax_term, r->content, nil(p), result}, 4);
    append(p, &r->vars->quotations, &r->last_quote, args);
    uint64_t start = r->token.characters + 2, end = spot(r).characters - 2;
    Term *span = r->place ? located(r, "-", (uint64_t[]){start, end}, 2, 2) : NULL;
    advance(r);
    place(r, "quasi_quotation_position", from, 3, syntax_term, r->place, span);
    return result;
}

/* A nonempty operator block contributes its entire braced term as
 * the first argument. Decide postfix versus infix only after the
 * closing brace, when the next operand is visible. */
static Term *brace_operator(Reader *r, Parser *s, Term *block, Term *left, Term *position) {
    Pl *p = r->p;
    Name name = pl_name(block);
    const Operator *op = lookup(r, name, left ? PL_INFIX : PL_PREFIX);
    if (left) {
        const Operator *post = lookup(r, name, PL_POSTFIX);
        if (post && (!op || op->priority > s->at.max || !operand(r, s) ||
                     infix_ahead(r, op->priority - (op->spec[2] == 'x'))))
            op = post;
    } else if (!op || !operand(r, s) || infix_ahead(r, op->priority - (op->spec[1] == 'x')))
        return block;
    if (!op || op->priority > s->at.max || (left && s->at.prec > left_max(op))) {
        syntax(r, "operator_clash");
        return NULL;
    }
    s->at.prec = op->priority;
    s->at.behind = r->ended;
    if (op->kind == PL_POSTFIX) {
        place_compound(r, s->at.from, 0, 0, listed(r, r->place, listed(r, position, NULL)));
        return binary(p, name, block, left);
    }
    enter(s, (Open){.part = left ? INFIXED : PREFIXED, .name = name,
                    .first = left, .last = block, .places = position, .after = r->place},
          op->priority - (op->spec[left ? 2 : 1] == 'x'), s->at.separators, true);
    return NULL;
}

/* Give the expression T to the construct that waits for it. NULL after an
 * error, or if the construct has another term to read. */
static Term *finished(Reader *r, Parser *s, Term *t) {
    Pl *p = r->p;
    Open *o = &s->open[s->depth - 1];
    int close = closer(o);
    s->immediate = false;
    switch (o->part) {
    case QUOTATION:
        s->at = o->outer;
        --s->depth;
        return quotation(r, s, t, s->at.from);
    case PREFIXED:
        s->at = o->outer;
        s->depth--;
        if (o->last) {
            place_compound(r, s->at.from, 0, 0, listed(r, o->after, listed(r, r->place, NULL)));
            return binary(p, o->name, o->last, t);
        }
        place_compound(r, o->begin, o->begin, o->end, listed(r, r->place, NULL));
        return unary(p, o->name, t);
    case INFIXED:
        s->at = o->outer;
        s->depth--;
        if (o->last) {
            place_compound(r, s->at.from, 0, 0,
                           listed(r, o->after, listed(r, o->places, listed(r, r->place, NULL))));
            Term *value = functor(p, o->name, 3);
            pl_fill(value, 0, (Term *[]){o->last, o->first, t}, 3);
            return value;
        }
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
        if (pair ? !closed_by(r, pair) : r->kind != close) {
            unexpected(r);
            return NULL;
        }
        advance(r);
        place(r, braces ? "brace_term_position" : "parentheses_term_position",
              o->first ? o->begin : s->at.from, 1, inner, NULL, NULL);
        if (!braces)
            return t;
        Term *block = unary(p, pair ? pair : "{}", t);
        return !pair && pl_swi(p) ? brace_operator(r, s, block, o->first, o->places) : block;
    }
    case VALUE:
        if (r->place) {
            Term *place = located(r, "key_value_position",
                                  (uint64_t[]){o->begin, r->ended.characters, o->colon, o->value}, 4, 7);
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
/* The text of a term as SWI shows it: with blanks for the comments and a full
 * stop, unless it has no end. */
static Term *shown_text(Reader *r) {
    const char *bytes = r->in->buffer->bytes;
    size_t from = r->source, end = r->in->at.bytes;
    PlText out = {0};
    for (size_t i = 0; i < r->n_comments; i += 2) {
        if (r->comments[i] < from)
            continue;
        pl_put(&out, bytes + from, r->comments[i] - from);
        for (from = r->comments[i]; from < r->comments[i + 1]; from++)
            if ((bytes[from] & 0xc0) != 0x80)
                pl_put(&out, bytes[from] == '\n' ? "\n" : " ", 1);
    }
    pl_put(&out, bytes + from, end - from);
    if (r->supplied)
        pl_put(&out, r->gap ? ". " : " . ", r->gap ? 2 : 3);
    else if (!r->unclosed && out.len > 1)
        pl_put(&out, " ", 1);
    Atom *text = atom_string_n(r->p->heap, out.len ? out.bytes : "", out.len);
    pl_drop(out.bytes);
    if (!text)
        pl_exhausted();
    return pl_owned_leaf(r->p, text);
}
/* SWI says where a text is wrong by the last character before that place,
 * unless the term begins there or what begins there has no end. */
static void tell_place(Reader *r) {
    Pl *p = r->p;
    Input *in = r->in;
    Spot at = r->fault;
    if (!r->unclosed && at.characters > r->first.characters) {
        Spot last = r->before.characters + 1 == at.characters
                        ? r->before
                        : (Spot){at.characters - 1, at.line, at.column - 1};
        /* On the line where the term begins the column is the next one. */
        if (last.line == r->first.line)
            last.column = last.line == at.line ? at.column : last.column + 1;
        at = last;
    }
    in->error_line = at.line;
    in->error_column = at.column + 1;
    Term *line = integer(p, at.line), *column = integer(p, at.column), *place;
    if (in->term_text) {
        uint64_t before = r->first.characters;
        place = binary(p, "string", shown_text(r),
                       integer(p, at.characters > before ? (int64_t)(at.characters - before) : 0));
    } else {
        Stream *s = r->asked ? r->asked->stream : NULL;
        if (!s && !(in->origin && (in->file || in->buffer)))
            return;
        place = functor(p, in->origin ? "file" : "stream", 4);
        pl_fill(place, 0, (Term *[]){in->origin ? atom(p, in->origin) : pl_stream_label(p, s), line,
                                     column, integer(p, (int64_t)at.characters)}, 4);
    }
    p->error = binary(p, "error", arg(p->error, 0), place);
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
        uint64_t before = r->in->at.bytes;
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
        if (failed && before == r->in->at.bytes) {
            /* A malformed character can be reported during lookahead. */
            if (pl_get(r->in) == EOF)
                break;
        }
    }
    p->error = error;
}
PlSyntax pl_plain_syntax(Pl *p) {
    return (PlSyntax){.double_quotes = intern(p, pl_swi(p) ? "string" : "codes"),
                      .var_tag = "dict",
                      .unicode_atoms = "accept",
                      .back_quotes = intern(p, "codes")};
}
Term *pl_read(Pl *p, Input *in, Vars *vars) {
    return pl_read_with(p, in, vars, NULL);
}
/* The dictionary and every quotation share the original reader cells. */
Term *pl_variable_names(Pl *p, const Vars *vars, bool all) {
    Term *list = nil(p);
    for (size_t i = vars ? vars->len : 0; i--;)
        if (all || strcmp(vars->items[i].name, "_"))
            list = cons(p, binary(p, "=", atom(p, vars->items[i].name), vars->items[i].var), list);
    return list;
}

Term *pl_read_with(Pl *p, Input *in, Vars *vars, PlReading *asked) {
    vars->attributes = NULL;
    vars->quotations = NULL;
    in->error_line = 0;
    in->assigns = false;
    p->read_text = true;
    Name module = asked ? asked->module : pl_syntax_module(p);
    Reader reader = {.in = in,
                     .p = p,
                     .vars = vars,
                     .conversions = p->conversion ? p->conversions : NULL,
                     .syntax = asked ? asked->syntax : pl_read_syntax(p, module),
                     .module = module,
                     .asked = asked,
                     .kind = END,
                     .blank.characters = UINT64_MAX};
    if (asked && asked->comments) {
        asked->found = nil(p);
        reader.note = &asked->found;
    }
    skip(&reader);
    reader.first = reader.token;
    reader.source = in->at.bytes;
    in->term_line = reader.first.line;
    if (asked)
        here(&reader, asked->at);
    if (!p->error)
        scan(&reader);
    if (pl_input_failed(in))
        pl_error(p, "system_error", NULL, NULL);
    Term *t = NULL;
    if (reader.kind != END && !reader.supplied) {
        t = parse(&reader, 1200);
        if (reader.kind != STOP)
            unexpected(&reader);
        for (Term *xs = reader.labels; !p->error && xs && has(xs, p->list_cons, 2);
             xs = raw_arg(xs, 1)) {
            Term *equation = raw_arg(xs, 0);
            if (!unify(p, raw_arg(equation, 0), raw_arg(equation, 1)))
                syntax(&reader, "duplicate_label_value");
        }
    }
    if (!p->error && vars->quotations) {
        /* Names written after a quotation are in scope in its handler. */
        Term *dict = pl_variable_names(p, vars, false);
        for (Term *qs = vars->quotations; pl_is_cell(p, qs); qs = raw_arg(qs, 1))
            *pl_arg_slot(raw_arg(qs, 0), 2) = dict;
    }
    if (p->error) {
        in->error_line = reader.token.line;
        in->error_column = reader.token.column + 1;
        if (!reader.stopped)
            recover(&reader);
        if (pl_swi(p) && pl_malformed(p)) {
            if (!reader.stopped) {
                /* No end was found, which explains any other irregularity. */
                p->error = NULL;
                reader.recovering = false;
                reader.token = spot(&reader);
                syntax(&reader, "end_of_file");
            }
            tell_place(&reader);
        }
    }
    pl_drop(reader.comments);
    if (reader.indexed)
        cetta_u64_index_free(&p->reader_names);
    if (reader.buf != reader.word)
        pl_drop(reader.buf);
    if (asked && asked->places) {
        reader.ended.characters = asked->at[0];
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
    Input in = {.text = text, .at.line = 1};
    /* Character lists supply literal digits. Leave the session flag
     * untouched even if the numeric reader exhausts its workspace. */
    Reader r = {.in = &in, .p = p};
    /* SWI converts the literal character after 0' in a number string.
     * Escapes belong to the enclosing source text, already read once. */
    r.syntax.no_escapes = pl_swi(p);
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
