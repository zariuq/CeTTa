#define _POSIX_C_SOURCE 200809L
#include "streams.h"
#include "pipe_output.h"
#include "utf8.h"
#include <errno.h>
#include <poll.h>
#include <unistd.h>

/* The characters of streams, one by one and as texts. */

bool pl_writable(const Stream *s, uint32_t c) {
    PlEncoding to = s->input.encoding;
    return to == PL_ASCII ? c < 128 : to != PL_LATIN_1 || c < 256;
}
void pl_advance(PlPosition *at, const char *bytes, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint32_t c = (unsigned char)bytes[i], width;
        if (c >= ' ' && c < 0x7f && !at->escape) {
            at->characters++;
            at->column++;
            continue;
        }
        if ((c & 0xc0) == 0x80)
            continue;
        if (c >= 0x80 && !cetta_utf8_decode_one((const uint8_t *)bytes, n, i, &c, &width))
            c = 0;
        pl_count_character(at, c);
    }
}
/* Collect the encoded bytes of one action. They become part of the
 * suspended continuation before the next action can run. A repeated
 * block, such as a run of padding, needs only its length and one copy. */
typedef struct PlEmission {
    Stream *stream;
    PlText bytes;
    size_t total;
} Emission;

static Pl *producer(const Stream *s) {
    Pl *p = s->pipe_writer;
    return p && p->exclusive_writer && (p->workers || p->run.worker) &&
           p->active && p->run.scan && !p->run.yielded ? p : NULL;
}

static void emit(Pl *p, Stream *s, const char *bytes, size_t n) {
    PlControl *r = &p->run;
    Emission *last = r->emitted ? &r->emissions[r->emitted - 1] : NULL;
    if (last && last->stream == s && last->bytes.len == n && n &&
        !memcmp(last->bytes.bytes, bytes, n)) {
        if (n > SIZE_MAX - last->total)
            pl_exhausted();
        last->total += n;
        return;
    }
    if (!last || last->stream != s || last->total != last->bytes.len) {
        PUSH_TEMP(r->emissions, r->emitted, r->emission_capacity, ((Emission){.stream = s}));
        last = &r->emissions[r->emitted - 1];
    }
    pl_put(&last->bytes, bytes, n);
    last->total = last->bytes.len;
}

/* A copy can have a partial read and an outstanding write. The
 * write comes first. The retained read will recheck its own deadline. */
void pl_schedule_writes(Pl *p, Handler *handler, bool ok) {
    PlControl *r = &p->run;
    if (r->wake_at)
        pl_defer_io(p);
    for (size_t i = r->emitted; i; --i) {
        Emission *part = &r->emissions[i-1];
        Stream *s = part->stream;
        if (ok) {
            PlText *b = &part->bytes;
            while (b->len && b->len <= PIPE_BUF / 2 && b->len <= part->total / 2) {
                size_t len = b->len;
                char *more = pl_extend_text(b, len);
                memcpy(more, b->bytes, len);
            }
            Arena *a = &r->scan->terms;
            Goal *g = pl_goal(p, WAIT_OUTPUT, r->todo, handler, r->depth);
            g->work.remaining = pl_stream_atom(p, a, s);
            g->work.result = pl_require_atom(atom_string_n(a, b->len ? b->bytes : "", b->len));
            g->work.bytes = part->total;
            g->work.deadline = s->buffer.limited ? pl_seconds() + s->buffer.patience : INFINITY;
            r->todo = g;
        }
        pl_drop(part->bytes.bytes);
    }
    pl_drop(r->emissions);
    r->emissions = NULL;
    r->emitted = r->emission_capacity = 0;
}

/* The session is the only writer on this pipe. Poll before each
 * atomic-sized write. A yield never repeats the text conversion or
 * the accepted prefix, and never changes flags on the host descriptor. */
bool pl_output_step(Pl *p, Goal *g) {
    Stream *s = pl_select_stream(p, g->work.remaining, false, -1);
    if (!s)
        return false;
    struct pollfd fd = {.fd = pl_descriptor(s), .events = POLLOUT};
    int ready = pl_wait_io(p, &fd, 1, g->work.deadline);
    if (ready < 0) {
        p->run.todo = g;
        return true;
    }
    if (!ready)
        return pl_stream_error(p, s, "write", ETIMEDOUT);
    if (fd.revents & (POLLERR | POLLHUP | POLLNVAL))
        return s->tolerant || pl_stream_error(p, s, "write", EPIPE);
    if (s->buffered_output) {
        s->buffered_output = false;
        if (fflush(s->file)) {
            int why = errno;
            clearerr(s->file);
            return s->tolerant || pl_stream_error(p, s, "write", why);
        }
    } else if (g->work.bytes) {
        const Atom *data = g->work.result;
        size_t length = atom_string_len(data);
        size_t part = (g->work.bytes - 1) % length + 1;
        size_t n = part < PIPE_BUF ? part : PIPE_BUF;
        ssize_t sent = write(fd.fd, data->ground.sval + length - part, n);
        if (sent > 0)
            g->work.bytes -= (size_t)sent;
        else if (!sent || (errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK))
            return s->tolerant || pl_stream_error(p, s, "write", sent ? errno : EIO);
    }
    if (g->work.bytes)
        p->run.todo = g;
    return true;
}

/* The system can refuse the bytes. Whoever writes the text is told of it when
 * all is written, and what comes in between is lost. */
static void put_raw(Stream *s, const char *bytes, size_t n) {
    Pl *p = producer(s);
    if (p)
        emit(p, s, bytes, n);
    else if (s->file) {
        if (s->pipe_writer && !s->pipe_writer->exclusive_writer)
            s->failed = cetta_pipe_output(s->file, CETTA_PIPE_WRITE, bytes, n);
        else if (fwrite(bytes, 1, n, s->file) < n)
            s->failed = errno ? errno : EIO;
        if (s->pipe_writer)
            s->buffered_output = true;
    }
    s->input.at.bytes += n;
}
static void put_unit(Stream *s, uint32_t unit) {
    unsigned width = pl_unit_width(s->input.encoding);
    bool big = s->input.encoding == PL_UTF_16BE;
    char bytes[4];
    for (unsigned i = 0; i < width; i++)
        bytes[i] = (char)(unit >> 8 * (big ? width - 1 - i : i));
    put_raw(s, bytes, width);
}
static void put_code(Stream *s, uint32_t c) {
    char bytes[4];
    if (s->input.encoding == PL_UTF_8)
        put_raw(s, bytes, cetta_utf8_encode(c, (uint8_t *)bytes));
    else if (c > 0xffff && s->input.encoding != PL_WIDE) {
        put_unit(s, 0xd800 + ((c - 0x10000) >> 10));
        put_unit(s, 0xdc00 + ((c - 0x10000) & 0x3ff));
    } else
        put_unit(s, c);
}
static void put_escape(Stream *s, uint32_t c) {
    char text[16];
    snprintf(text, sizeof(text), *s->lacking == 'p'   ? "\\x%" PRIX32 "\\"
                                 : *s->lacking == 'x' ? "&#%" PRIu32 ";"
                                 : c > 0xffff         ? "\\U%08" PRIX32
                                                      : "\\u%04" PRIX32, c);
    for (const char *t = text; *t; t++)
        put_code(s, (unsigned char)*t);
    pl_advance(&s->input.at, text, strlen(text));
}
static int last_character(const char *bytes, size_t n) {
    uint32_t c, width;
    size_t at = n - 1;
    while (at && ((unsigned char)bytes[at] & 0xc0) == 0x80)
        at--;
    return cetta_utf8_decode_one((const uint8_t *)bytes, n, at, &c, &width) ? (int)c : 0;
}
size_t pl_transmit(Stream *s, const char *bytes, size_t n) {
    PlEncoding to = s->input.encoding;
    bool posix = s->input.newline == PL_POSIX;
    size_t i = 0;
    if (s->input.copy)
        pl_transmit(s->input.copy, bytes, n);
    while (i < n && !s->failed) {
        /* What the encoding has as it stands goes out at once. */
        size_t end = to == PL_UTF_8 && posix ? n : i;
        while (end < n && to <= PL_ASCII && (unsigned char)bytes[end] < 128 &&
               (posix || bytes[end] != '\n'))
            end++;
        if (end > i) {
            put_raw(s, bytes + i, end - i);
            pl_advance(&s->input.at, bytes + i, end - i);
            s->last = last_character(bytes + i, end - i);
            i = end;
            continue;
        }
        uint32_t c, width;
        if (!cetta_utf8_decode_one((const uint8_t *)bytes, n, i, &c, &width)) {
            c = PL_REPLACEMENT;
            width = 1;
        }
        if (c == '\n' && !posix && s->last != '\r') {
            put_code(s, '\r');
            pl_count_character(&s->input.at, '\r');
        }
        if (pl_writable(s, c))
            put_code(s, c);
        else if (s->lacking)
            put_escape(s, c);
        else {
            s->failed = EILSEQ;
            break;
        }
        pl_count_character(&s->input.at, c);
        s->last = (int)c;
        i += width;
    }
    return i;
}
void pl_send(Stream *s, PlText *text) {
    pl_transmit(s, text->bytes, text->len);
    text->len = 0;
}
static bool sent(Pl *p, Stream *s) {
    int why = s->failed;
    s->failed = 0;
    if (why && s->file)
        clearerr(s->file);
    return !why || (s->tolerant && why != EILSEQ) || pl_stream_error(p, s, "write", why);
}
bool pl_finish_text(Pl *p, Stream *s, PlText *text, bool ok) {
    pl_send(s, text);
    pl_drop(text->bytes);
    return sent(p, s) && ok;
}
bool pl_put_bytes(Pl *p, Stream *s, const char *bytes, size_t n) {
    pl_transmit(s, bytes, n);
    return sent(p, s);
}
bool pl_put_raw(Pl *p, Stream *s, const unsigned char *bytes, size_t n) {
    /* Bytes do not go to a copy, unless it is all that there is. */
    for (Stream *to = s; to; to = to->file ? NULL : to->input.copy) {
        put_raw(to, (const char *)bytes, n);
        for (size_t i = 0; i < n; i++)
            pl_count_character(&to->input.at, bytes[i]);
        to->last = n ? bytes[n - 1] : to->last;
    }
    return sent(p, s);
}
bool pl_flush(Pl *p, Stream *s) {
    /* Without a file of its own its text is with the stream that has the copy. */
    while (!s->file && s->input.copy)
        s = s->input.copy;
    if (producer(s)) {
        if (s->buffered_output)
            emit(p, s, NULL, 0);
        return true;
    }
    s->buffered_output = false;
    int why = s->pipe_writer && !s->pipe_writer->exclusive_writer
                  ? cetta_pipe_output(s->file, CETTA_PIPE_FLUSH, NULL, 0)
                  : s->file && fflush(s->file) ? errno : 0;
    if (why)
        clearerr(s->file);
    return !why || pl_stream_error(p, s, "write", why);
}
static Stream *output(Pl *p, const PlCall *call, bool optional, int binary) {
    return pl_select_stream(p, optional ? call->args[0] : NULL, false, binary);
}
bool pl_flush_output(Pl *p, const PlCall *call) {
    Stream *s = output(p, call, call->signature->arity == 1, -1);
    return s && pl_flush(p, s);
}
bool pl_new_line(Pl *p, const PlCall *call) {
    Stream *s = output(p, call, call->signature->arity == 1, 0);
    return s && pl_put_bytes(p, s, "\n", 1);
}
static bool tab(Pl *p, const PlCall *call) {
    unsigned arity = call->signature->arity;
    Stream *s = output(p, call, arity == 2, 0);
    Atom *n = s ? pl_evaluated(p, call->args[arity - 1]) : NULL;
    if (!n)
        return false;
    int64_t left;
    if (!pl_is_int64(n) && !pl_is_bigint(n))
        return pl_atom_type(p, "integer_expression", n);
    pl_int_argument(p, n, &left);
    char blanks[4096];
    memset(blanks, ' ', left < (int64_t)sizeof(blanks) ? (size_t)(left > 0 ? left : 0) : sizeof(blanks));
    for (int64_t written = 0; left > 0;) {
        const size_t part = left < (int64_t)sizeof(blanks) ? (size_t)left : sizeof(blanks);
        if (!pl_put_bytes(p, s, blanks, part))
            return false;
        left -= (int64_t)part;
        written += (int64_t)part;
        /* A long one gives way to signals and other threads, and the rest is a call of its own. */
        if (left > 0 && (p->run.emissions || p->run.worker || p->workers || pl_waiting_event(p))) {
            Atom *rest = pl_term(p, "-", n, pl_integer_atom(p, written));
            return pl_replace_call(p, call, arity == 2 ? pl_term(p, "tab", call->args[0], rest)
                                                       : pl_term(p, "tab", rest));
        }
    }
    return true;
}
bool pl_give_character(Pl *p, const PlCall *call) {
    unsigned arity = call->signature->arity, kind = call->signature->variant;
    Atom *x = call->args[arity - 1], *v = pl_value(p, x);
    bool byte = kind == PL_BYTE;
    uint32_t c = 0;
    if (v->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (byte && (!pl_is_int64(v) || (uint64_t)v->ground.ival > 255))
        return pl_atom_type(p, "byte", x);
    /* ISO looks at the stream before the character. */
    if (pl_swi(p) && !byte && !pl_given_character(p, x, &c))
        return false;
    Stream *s = output(p, call, arity == 2, byte);
    if (!s)
        return false;
    if (byte)
        return pl_put_raw(p, s, &(unsigned char){(unsigned char)v->ground.ival}, 1);
    if (!pl_swi(p) && kind == PL_CODE && !pl_is_code(v, &c))
        return pl_is_int64(v) || pl_is_bigint(v)
                   ? pl_error(p, "representation_error", "character_code", NULL)
                   : pl_atom_type(p, "integer", x);
    if (!pl_swi(p) && kind == PL_CHARACTER && !pl_given_character(p, x, &c))
        return false;
    char bytes[4];
    return pl_put_bytes(p, s, bytes, cetta_utf8_encode(c, (uint8_t *)bytes));
}

/* ISO looks at the place for a character before it reads one. */
static bool is_place(Pl *p, Atom *x, unsigned kind) {
    Atom *v = pl_value(p, x);
    bool number = pl_is_int64(v), end = number && v->ground.ival == -1;
    uint32_t c;
    if (v->kind == ATOM_VAR)
        return true;
    if (kind == PL_BYTE)
        return end || (number && (uint64_t)v->ground.ival <= 255) || pl_atom_type(p, "in_byte", x);
    if (kind == PL_CHARACTER)
        return pl_has(v, "end_of_file", 0) || pl_is_character(p, v, &c) ||
               pl_atom_type(p, "in_character", x);
    if (!number && !pl_is_bigint(v))
        return pl_atom_type(p, "integer", x);
    return end || pl_is_code(v, &c) ||
           pl_error(p, "representation_error", "in_character_code", NULL);
}
/* The next bytes are no character, and the program wants to know. */
static bool is_wrong(const Input *in, int c) {
    return in->exact && (c >= PL_WRONG || (c >= 128 && in->encoding == PL_ASCII));
}
/* Tell what is wrong with them. The next read goes on behind them. */
static bool wrong_bytes(Pl *p, Stream *s) {
    Input *in = &s->input;
    Name why = pl_wrong_bytes(pl_get(in));
    if (p->error)
        return false;
    Term *place = functor(p, "stream", 4);
    pl_fill(place, 0, (Term *[]){pl_stream_term(p, s), integer(p, (int64_t)in->at.line),
                                 integer(p, (int64_t)in->at.column),
                                 integer(p, (int64_t)in->at.characters)}, 4);
    p->error = binary(p, "error", unary(p, "syntax_error", unary(p, "encoding", atom(p, why))), place);
    return false;
}
/* X is the character C, or the end. SWI-Prolog compares what it has only looked
 * at in every form that stands for a character. */
static bool is_character(Pl *p, Atom *x, int c, unsigned variant) {
    Atom *v = pl_value(p, x);
    if (pl_swi(p) && v->kind != ATOM_VAR) {
        bool end = pl_has(v, "end_of_file", 0) || (pl_is_int64(v) && v->ground.ival == -1);
        uint32_t given = 0;
        if (!end && !pl_given_character(p, x, &given))
            return false;
        if (variant & PL_LOOKS)
            return end ? c < 0 : c == (int)given;
    }
    if ((variant & ~(unsigned)PL_LOOKS) != PL_CHARACTER)
        return meet(p, x, pl_integer_atom(p, c));
    return meet(p, x, c < 0 ? pl_symbol_atom(p, "end_of_file") : pl_character_atom(p, (uint32_t)c));
}
bool pl_take_character(Pl *p, const PlCall *call) {
    unsigned arity = call->signature->arity, variant = call->signature->variant;
    bool looks = variant & PL_LOOKS, byte = (variant & ~(unsigned)PL_LOOKS) == PL_BYTE;
    Atom *ref = arity == 2 ? call->args[0] : NULL, *x = call->args[arity - 1];
    Stream *s = pl_select_stream(p, ref, true, byte);
    if (!s || (!pl_swi(p) && !is_place(p, x, variant & ~(unsigned)PL_LOOKS)) ||
        !pl_begin_reading(p, s, ref, !looks))
        return false;
    /* A byte is what the file has, whatever it means there. */
    Input *in = &s->input;
    PlEncoding encoding = in->encoding;
    PlNewline newline = in->newline;
    bool other = byte && (encoding != PL_LATIN_1 || newline != PL_POSIX);
    if (other)
        pl_reread(in, PL_LATIN_1, PL_POSIX);
    int c = pl_peek(in, 0);
    if (!looks && is_wrong(in, c))
        return wrong_bytes(p, s);
    if (!looks)
        pl_get(in);
    if (other)
        pl_reread(in, encoding, newline);
    if (c == EOF && !pl_end_reading(p, s, !looks))
        return false;
    if (c >= PL_WRONG) {
        if (!pl_swi(p))
            return pl_error(p, "representation_error", "character", NULL);
        c = PL_REPLACEMENT;
    }
    return is_character(p, x, c, variant);
}

/* The characters of a text. */
typedef struct {
    CettaText text;
    bool plain[128]; /* the ASCII characters that it has */
} CharacterSet;
static bool character_set(Pl *p, Atom *x, CharacterSet *set) {
    memset(set->plain, 0, sizeof(set->plain));
    if (!pl_argument_text(p, x, PL_TEXT_LIST, "string", &set->text))
        return false;
    for (size_t i = 0; i < set->text.len; i++)
        if ((unsigned char)set->text.bytes[i] < 128)
            set->plain[(unsigned char)set->text.bytes[i]] = true;
    return true;
}
static bool contains(const CharacterSet *set, uint32_t c) {
    uint32_t other, width;
    if (c < 128)
        return set->plain[c];
    for (size_t i = 0; i < set->text.len; i += width)
        if (!cetta_utf8_decode_one((const uint8_t *)set->text.bytes, set->text.len, i, &other, &width))
            width = 1;
        else if (other == c)
            return true;
    return false;
}
/* Take up to LIMIT characters. The result is LIMITED, or AT_END, or the one of
 * STOPS that ended the text, which is taken as well, or WRONG if the next bytes
 * are. */
enum { AT_END = -1, LIMITED = -2, WRONG = -3 };
static int take(Input *in, const CharacterSet *stops, size_t limit, PlText *text, size_t *taken) {
    const PlBuffer *b = in->buffer;
    for (*taken = 0; *taken < limit;) {
        /* Most of a text is plain. */
        size_t n = 0, most = in->decodes || in->buffered || in->at.escape ? 0 : b->held - in->taken;
        if (most > limit - *taken)
            most = limit - *taken;
        for (const char *from = most ? b->bytes + in->taken : NULL;
             n < most && from[n] >= ' ' && from[n] < 0x7f &&
             !(stops && stops->plain[(unsigned char)from[n]]);)
            n++;
        if (n) {
            pl_put(text, b->bytes + in->taken, n);
            if (in->copy)
                pl_transmit(in->copy, b->bytes + in->taken, n);
            in->taken += n;
            in->at.bytes += n;
            in->at.characters += n;
            in->at.column += n;
            *taken += n;
            continue;
        }
        int c = pl_peek(in, 0);
        if (c == EOF)
            return AT_END;
        if (is_wrong(in, c))
            return WRONG;
        pl_get(in);
        if (c >= PL_WRONG)
            c = PL_REPLACEMENT;
        if (stops && contains(stops, (uint32_t)c))
            return c;
        char bytes[4];
        pl_put(text, bytes, cetta_utf8_encode((uint32_t)c, (uint8_t *)bytes));
        ++*taken;
    }
    return LIMITED;
}
/* A reader that leaves everything as it is for the next one, and is content
 * with wrong bytes. */
static Input ahead(const Stream *s) {
    Input in = s->input;
    in.keeps = true;
    in.exact = false;
    in.copy = NULL;
    return in;
}
/* What it has read, which is TEXT, is taken. */
static void commit(Stream *s, Input in, const PlText *text) {
    Stream *copy = s->input.copy;
    in.keeps = false;
    in.exact = s->input.exact;
    in.copy = copy;
    in.buffer = &s->buffer;
    pl_placed(s)->input = in;
    if (copy)
        pl_transmit(copy, text->bytes, text->len);
}
static bool is_text(Pl *p, Atom *x, PlText *text) {
    Atom *string = pl_text_atom(p, true, text->len ? text->bytes : "", text->len);
    pl_drop(text->bytes);
    return meet(p, x, string);
}
/* The text was read up to END. */
static bool complete(Pl *p, Stream *s, PlText *text, int end, bool takes) {
    if (end == WRONG ? wrong_bytes(p, s) : end != AT_END || pl_end_reading(p, s, takes))
        return true;
    pl_drop(text->bytes);
    return false;
}
static bool read_string(Pl *p, const PlCall *call) {
    Stream *s = pl_select_stream(p, call->args[0], true, 0);
    size_t limit, n;
    PlText text = {0};
    if (!s || !pl_count_argument(p, call->args[1], &limit) ||
        !pl_begin_reading(p, s, call->args[0], true) ||
        !complete(p, s, &text, take(&s->input, NULL, limit, &text, &n), true))
        return false;
    return is_text(p, call->args[2], &text) &&
           (limit != PL_ANY_COUNT || meet(p, call->args[1], pl_integer_atom(p, (int64_t)n)));
}
static bool peek_string(Pl *p, const PlCall *call) {
    Stream *s = pl_select_stream(p, call->args[0], true, 0);
    size_t limit, n;
    PlText text = {0};
    if (!s || !pl_count_argument(p, call->args[1], &limit) ||
        (limit == PL_ANY_COUNT && !pl_instantiation(p)) ||
        !pl_begin_reading(p, s, call->args[0], false))
        return false;
    Input in = ahead(s);
    return complete(p, s, &text, take(&in, NULL, limit, &text, &n), false) &&
           is_text(p, call->args[2], &text);
}
/* read_string(Stream, Separators, Padding, End, String) */
static bool read_field(Pl *p, const PlCall *call) {
    Stream *s = pl_select_stream(p, call->args[0], true, 0);
    CharacterSet stops, padding;
    if (!s || !character_set(p, call->args[1], &stops) || !character_set(p, call->args[2], &padding) ||
        !pl_begin_reading(p, s, call->args[0], true))
        return false;
    PlText text = {0};
    size_t n;
    for (int c; (c = pl_peek(&s->input, 0)) != EOF && !is_wrong(&s->input, c); pl_get(&s->input))
        if (!contains(&padding, c < PL_WRONG ? (uint32_t)c : PL_REPLACEMENT))
            break;
    int end = take(&s->input, &stops, SIZE_MAX, &text, &n);
    if (!complete(p, s, &text, end, true))
        return false;
    while (text.len) {
        size_t last = text.len - 1;
        while (last && ((unsigned char)text.bytes[last] & 0xc0) == 0x80)
            last--;
        if (!contains(&padding, (uint32_t)last_character(text.bytes, text.len)))
            break;
        text.len = last;
    }
    return is_text(p, call->args[4], &text) && meet(p, call->args[3], pl_integer_atom(p, end));
}
/* How many bytes at the end of the buffer say nothing without the next ones. */
static size_t unfinished(const Input *in) {
    const PlBuffer *b = in->buffer;
    const uint8_t *end = (const uint8_t *)b->bytes + b->held;
    unsigned width = pl_unit_width(in->encoding);
    size_t n = b->held - in->taken, part = n % width;
    if (b->ended || n < width)
        return b->ended ? 0 : n;
    uint32_t last = 0;
    for (unsigned i = 1; i <= width; i++)
        last |= (uint32_t)end[-(ptrdiff_t)(part + i)]
                << 8 * (in->encoding == PL_UTF_16BE ? i - 1 : width - i);
    if (in->encoding == PL_UTF_8 && last >= 128) {
        size_t k = 1;
        while (k < 4 && k < n && (end[-(ptrdiff_t)k] & 0xc0) == 0x80)
            k++;
        uint8_t first = end[-(ptrdiff_t)k];
        return first >= 0xc0 && k < (first >= 0xf0 ? 4u : first >= 0xe0 ? 3u : 2u) ? k : 0;
    }
    bool open = (last == '\r' && in->newline != PL_POSIX) ||
                (width == 2 && last >= 0xd800 && last < 0xdc00);
    return part + (open ? width : 0);
}
/* What is there is read, and nothing is waited for. */
static bool read_pending(Pl *p, const PlCall *call) {
    Stream *s = pl_select_stream(p, call->args[0], true, 0);
    if (!s || !pl_begin_reading(p, s, call->args[0], false))
        return false;
    PlBuffer there = s->buffer;
    Input in = ahead(s);
    there.held -= unfinished(&in);
    there.ended = true;
    in.buffer = &there;
    PlText text = {0};
    size_t n;
    take(&in, NULL, SIZE_MAX, &text, &n);
    Atom *list = pl_text_list(p, (CettaText){.bytes = n ? text.bytes : "", .len = text.len},
                              call->signature->variant, n ? call->args[2] : NULL);
    bool good = list && meet(p, call->args[1], list) && (n || meet(p, call->args[2], list));
    while (in.buffered && in.look[in.buffered - 1].code == EOF)
        in.buffered--;
    if (good)
        commit(s, in, &text);
    pl_drop(text.bytes);
    return good;
}
/* Have something to read, unless the input has ended. The host's own input is
 * read by lines. */
static bool fill_buffer(Pl *p, const PlCall *call) {
    Stream *s = pl_select_stream(p, call->args[0], true, 0);
    if (!s || !pl_begin_reading(p, s, call->args[0], false))
        return false;
    Input *in = &s->input;
    const PlBuffer *b = &s->buffer;
    bool lines = s->file && !in->direct, some = b->held - in->taken >= b->block;
    while (!some) {
        if (!pl_refill(in))
            return pl_end_reading(p, s, true);
        some = lines ? b->bytes[b->held - 1] == '\n' : b->held - in->taken > unfinished(in);
    }
    return true;
}
static bool copy_data(Pl *p, const PlCall *call) {
    Stream *from = pl_select_stream(p, call->args[0], true, -1);
    Stream *to = from ? pl_select_stream(p, call->args[1], false, -1) : NULL;
    size_t left = SIZE_MAX, n;
    if (to && call->signature->arity == 3) {
        int64_t length;
        if (!pl_int_argument(p, call->args[2], &length))
            return false;
        left = length < 0 ? 0 : (size_t)length;
    }
    if (!to || !pl_begin_reading(p, from, call->args[0], false))
        return false;
    for (int end = LIMITED; left && end == LIMITED; left -= n) {
        PlText text = {0};
        Input in = ahead(from);
        in.exact = from->input.exact;
        end = take(&in, NULL, left < PL_BLOCK ? left : PL_BLOCK, &text, &n);
        size_t gone = pl_transmit(to, text.bytes, text.len);
        if (gone == text.len) {
            commit(from, in, &text);
            pl_note_start(p, &from->input);
        } else {
            /* The output does not take the next character. */
            PlPosition at = {0};
            pl_advance(&at, text.bytes, gone);
            pl_drop(text.bytes);
            text = (PlText){0};
            take(&from->input, NULL, at.characters + 1, &text, &n);
        }
        pl_drop(text.bytes);
        if (!sent(p, to) || (end == AT_END && !pl_end_reading(p, from, true)) ||
            (end == WRONG && !wrong_bytes(p, from))) {
            if (!p->run.interrupted || call->signature->arity == 2)
                return false;
            p->run.interrupted = false;
            Atom *rest = pl_integer_atom(p, (int64_t)(left - n));
            Atom *resume = pl_term(p, "copy_stream_data", call->args[0], call->args[1], rest);
            if (!pl_replace_call(p, call, resume))
                return false;
            Goal *step = p->run.asked;
            step->next = pl_resume_read(p, call->goal, step->next);
            return true;
        }
        /* Even a pair of perpetually ready descriptors must return
         * control. The committed block belongs to the output, so a
         * resumed bounded copy owes only the remaining characters. */
        if (end == LIMITED && left > n &&
            (p->run.emissions || p->run.worker || p->workers || pl_waiting_event(p))) {
            if (call->signature->arity == 2)
                return pl_run_before(p, call, pl_symbol_atom(p, "true"));
            return pl_replace_call(p, call, pl_term(p, "copy_stream_data", call->args[0],
                                                    call->args[1], pl_integer_atom(p, (int64_t)(left - n))));
        }
    }
    return true;
}

const PlSignature pl_text_stream_operations[] = {
    {"tab", 1, PL_COMMAND, .holds = tab},
    {"tab", 2, PL_COMMAND, .holds = tab},
    {"read_string", 3, PL_COMMAND, .holds = read_string},
    {"read_string", 5, PL_COMMAND, .holds = read_field},
    {"peek_string", 3, PL_COMMAND, .holds = peek_string},
    {"read_pending_codes", 3, PL_COMMAND, .holds = read_pending, .variant = true},
    {"read_pending_chars", 3, PL_COMMAND, .holds = read_pending},
    {"fill_buffer", 1, PL_COMMAND, .holds = fill_buffer},
    {"copy_stream_data", 2, PL_PAUSES, .holds = copy_data},
    {"copy_stream_data", 3, PL_PAUSES, .holds = copy_data},
    {0}};
