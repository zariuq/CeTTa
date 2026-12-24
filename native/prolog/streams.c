#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include "utf8.h"
#include <sys/stat.h>
#include <unistd.h>

static Term *handle(Pl *p, Stream *s) {
    return unary(p, "$stream", integer(p, s->id));
}
Term *pl_stream_term(Pl *p, Stream *s) {
    return handle(p, s);
}
static bool stream_term(Pl *p, Term *x) {
    return has(x, "$stream", 1) && pl_tag(arg(x, 0)) == INTEGER && pl_i64(arg(x, 0)) > 0 &&
           pl_i64(arg(x, 0)) <= p->stream_id;
}
static void forget_name(Pl *p, size_t i) {
    memmove(p->aliases + i, p->aliases + i + 1, (--p->n_aliases - i) * sizeof(*p->aliases));
}
/* A name moves from the stream that had it. */
void pl_name_stream(Pl *p, Stream *s, Name name) {
    for (size_t i = p->n_aliases; i; i--)
        if (p->aliases[i - 1].name == name)
            forget_name(p, i - 1);
    PUSH(p->aliases, p->n_aliases, p->alias_cap, ((PlAlias){name, s}));
}
static bool put_bytes(Pl *p, Stream *s, char *bytes, size_t n);
/* Two names stand for whatever stream is current. */
static Stream **current(Pl *p, Term *x) {
    if (!pl_swi(p))
        return NULL;
    return has(x, "current_output", 0) ? &p->out : has(x, "current_input", 0) ? &p->in : NULL;
}
/* DOMAIN is what an unsuitable term should have been, NULL for no errors. */
static Stream *lookup(Pl *p, Term *x, Name domain) {
    if (is_atom(x)) {
        for (size_t i = 0; i < p->n_aliases; i++)
            if (p->aliases[i].name == pl_name(x))
                return p->aliases[i].stream;
        if (current(p, x))
            return *current(p, x);
    } else if (stream_term(p, x)) {
        for (Stream *s = p->streams; s; s = s->next)
            if (s->file && s->id == pl_i64(arg(x, 0)))
                return s;
    } else {
        if (domain && pl_tag(x) == VARIABLE)
            pl_instantiation(p);
        else if (domain)
            pl_domain(p, domain, x);
        return NULL;
    }
    if (domain)
        pl_error(p, "existence_error", "stream", x);
    return NULL;
}
/* For implicit streams the strict profile uses the target names
 * from 7.10.2.5. Explicit aliases and handles stay as supplied. */
static Term *target(Pl *p, Term *ref, bool input) {
    if (ref)
        return ref;
    if (p->strict)
        return atom(p, input ? "current_input_stream" : "current_output_stream");
    return handle(p, input ? p->in : p->out);
}
/* Tell whoever is at the terminal that the program waits for a line. */
static void ask(Pl *p) {
    Name text = p->next_prompt ? p->next_prompt : p->prompt;
    p->next_prompt = NULL;
    put_bytes(p, p->user_out, (char *)text, strlen(text));
    fflush(p->user_out->file);
}
/* In the SWI profile bytes are welcome where a character is one byte, and
 * characters on a binary stream, unless a flag asks for more or for less. */
static bool wrong_type(const Pl *p, const Stream *s, bool bytes) {
    if (s->binary == bytes || (pl_swi(p) && *p->type_check == 'f'))
        return false;
    return !pl_swi(p) || *p->type_check == 't' || (bytes && s->input.encoding != PL_LATIN_1);
}
Stream *pl_select_stream(Pl *p, Term *x, bool input, int binary) {
    Stream *s = x ? lookup(p, x, "stream_or_alias") : (input ? p->in : p->out);
    if (!s)
        return NULL;
    Name operation = input ? "input" : "output";
    if (input != (strcmp(s->mode, "read") == 0)) {
        pl_permission(p, !pl_swi(p) ? operation : input ? "read" : "write", "stream",
                      target(p, x, input));
        return NULL;
    }
    if (binary >= 0 && wrong_type(p, s, binary)) {
        pl_permission(p, operation, s->binary ? "binary_stream" : "text_stream",
                      target(p, x, input));
        return NULL;
    }
    if (input && p->prompt && s == p->user_in && !s->input.buffered && !s->input.column &&
        !s->input.pushed && isatty(fileno(s->file)))
        ask(p);
    return s;
}
static const struct {
    Name name;
    PlEncoding encoding;
} encodings[] = {{"utf8", PL_UTF_8},         {"text", PL_UTF_8},
                 {"octet", PL_LATIN_1},      {"iso_latin_1", PL_LATIN_1},
                 {"ascii", PL_ASCII},        {"utf16be", PL_UTF_16BE},
                 {"unicode_be", PL_UTF_16BE}, {"utf16le", PL_UTF_16LE},
                 {"unicode_le", PL_UTF_16LE}, {"wchar_t", PL_WIDE}};
static bool encoding(Pl *p, Stream *s, Term *v) {
    if (!is_atom(v))
        return pl_type(p, "atom", v);
    for (size_t i = 0; i < sizeof(encodings) / sizeof(*encodings); i++)
        if (!strcmp(pl_name(v), encodings[i].name)) {
            s->encoding = pl_name(v);
            s->input.encoding = encodings[i].encoding;
            return true;
        }
    return pl_domain(p, "encoding", v);
}
bool pl_writable(const Stream *s, uint32_t c) {
    return s->input.encoding == PL_ASCII     ? c < 128
           : s->input.encoding == PL_LATIN_1 ? c < 256
                                             : true;
}
static int code_unit(Input *in, unsigned width, bool big) {
    int unit = 0;
    for (unsigned i = 0; i < width; i++) {
        int c = fgetc(in->file);
        if (c == EOF)
            return EOF;
        unit |= c << 8 * (big ? width - 1 - i : i);
    }
    return unit;
}
/* Take one character of a stream that is not in UTF-8, and leave the
 * bytes it has there. */
void pl_decode(Input *in) {
    unsigned width = in->encoding == PL_WIDE ? 4 : in->encoding >= PL_UTF_16BE ? 2 : 1;
    bool big = in->encoding == PL_UTF_16BE;
    int c;
    do
        c = in->text ? (*in->text ? (unsigned char)*in->text++ : EOF) : code_unit(in, width, big);
    while (c == '\r' && in->dos);
    if (width == 2 && c >= 0xd800 && c < 0xdc00) {
        int low = code_unit(in, width, big);
        c = low >= 0xdc00 && low < 0xe000 ? 0x10000 + ((c - 0xd800) << 10) + (low - 0xdc00) : 0xfffd;
    }
    char bytes[5];
    if (c <= 0 || !in->encoding)
        in->look[in->buffered++] = c;
    else {
        pl_utf8(bytes, cetta_utf8_scalar_valid((uint32_t)c) ? (uint32_t)c : 0xfffd);
        for (const char *b = bytes; *b; b++)
            in->look[in->buffered++] = (unsigned char)*b;
    }
}
static size_t put_unit(Stream *s, uint32_t unit, unsigned width, bool big) {
    size_t n = 0;
    for (unsigned i = 0; i < width; i++)
        n += fputc((int)(unit >> 8 * (big ? width - 1 - i : i) & 255), s->file) != EOF;
    return n;
}
static void encode(Stream *s, const char *bytes, size_t len) {
    PlEncoding to = s->input.encoding;
    unsigned width = to == PL_WIDE ? 4 : to >= PL_UTF_16BE ? 2 : 1;
    bool big = to == PL_UTF_16BE;
    for (size_t i = 0; i < len;) {
        size_t n = 1;
        while (i + n < len && ((unsigned char)bytes[i + n] & 0xc0) == 0x80)
            n++;
        uint32_t c = 0, width_read;
        if (bytes[i])
            cetta_utf8_decode_one((const uint8_t *)bytes, len, i, &c, &width_read);
        if (c == '\n' && s->input.dos)
            s->written += put_unit(s, '\r', width, big);
        if (to == PL_UTF_8)
            s->written += fwrite(bytes + i, 1, n, s->file);
        else if (!pl_writable(s, c))
            s->unwritten = true;
        else if (width == 2 && c > 0xffff) {
            s->written += put_unit(s, 0xd800 + ((c - 0x10000) >> 10), width, big);
            s->written += put_unit(s, 0xdc00 + ((c - 0x10000) & 0x3ff), width, big);
        } else
            s->written += put_unit(s, c, width, big);
        i += n;
    }
}
void pl_advance(PlPosition *at, const char *bytes, size_t n) {
    for (size_t i = 0; i < n; i++) {
        uint32_t c = (unsigned char)bytes[i], size;
        if ((c & 0xc0) == 0x80)
            continue;
        if (c >= 0x80 && !cetta_utf8_decode_one((const uint8_t *)bytes, n, i, &c, &size))
            c = 0;
        at->characters++;
        at->line += c == '\n';
        at->column = pl_next_column(at->column, &at->escape, c);
    }
}
void pl_send(Stream *s, PlText *text) {
    if (s->input.encoding || s->input.dos)
        encode(s, text->bytes, text->len);
    else if (text->len)
        s->written += fwrite(text->bytes, 1, text->len, s->file);
    pl_advance(&s->at, text->bytes, text->len);
    if (text->len) {
        const char *last = text->bytes + text->len - 1;
        while (last > text->bytes && ((unsigned char)*last & 0xc0) == 0x80)
            last--;
        s->last = pl_code(&last);
    }
    text->len = 0;
}
static bool sent(Pl *p, Stream *s) {
    if (s->unwritten) {
        s->unwritten = false;
        return pl_fault(p, binary(p, "io_error", atom(p, "write"), handle(p, s)));
    }
    return !ferror(s->file) || pl_error(p, "system_error", NULL, NULL);
}
/* Send the text even after an error, which it precedes. */
static bool finish_text(Pl *p, Stream *s, PlText *text, bool ok) {
    pl_send(s, text);
    pl_drop(text->bytes);
    return ok && sent(p, s);
}
static bool put_bytes(Pl *p, Stream *s, char *bytes, size_t n) {
    pl_send(s, &(PlText){.bytes = bytes, .len = n});
    return sent(p, s);
}
/* Output can go to a term such as atom(A), which receives its text. */
static bool sink(Term *dest) {
    return has(dest, "string", 1) || has(dest, "atom", 1) || has(dest, "codes", 1) ||
           has(dest, "chars", 1) || has(dest, "codes", 2) || has(dest, "chars", 2);
}
static bool deliver(Pl *p, Term *dest, const char *bytes, size_t n) {
    Term *result = pl_owned_leaf(p, atom_string_n(p->heap, n ? bytes : "", n));
    if (!has(dest, "string", 1)) {
        Name text = pl_string_spelling(p, result);
        if (has(dest, "atom", 1))
            result = atom(p, text);
        else {
            result = pl_chars(p, text, !strcmp(pl_name(dest), "codes"));
            if (p->error)
                return false;
            if (pl_arity(dest) == 2) {
                Term **tail = &result;
                while (pl_is_cell(p, *tail))
                    tail = pl_arg_slot(*tail, 1);
                *tail = raw_arg(dest, 1);
            }
        }
    }
    return unify(p, arg(dest, 0), result);
}
static Stream *output_target(Pl *p, Term *dest) {
    if (dest && pl_tag(dest) != VARIABLE && !is_atom(dest) && !stream_term(p, dest)) {
        pl_type(p, "output", dest);
        return NULL;
    }
    return pl_select_stream(p, dest, false, 0);
}
/* Gives finished text to a stream, or to the argument of a term such as
 * atom(A), and drops it. Unfinished text is only dropped. */
bool pl_hand_over(Pl *p, Term *dest, PlText *text, bool ok) {
    bool memory = sink(dest);
    Stream *s = ok && !memory ? output_target(p, dest) : NULL;
    if (s)
        return finish_text(p, s, text, true);
    ok = ok && memory && deliver(p, dest, text->bytes, text->len);
    pl_drop(text->bytes);
    return ok;
}
/* The scope exit owns the buffer until the first success, failure,
 * exception or cancellation. Stream descriptors may be reused while
 * the goal runs, so verify the saved identity before restoring it.
 * The stream writes to the address of DATA, so none of this moves. */
struct PlOutput {
    Stream *saved, stream;
    unsigned saved_id;
    char *data;
    size_t size;
};

bool pl_begin_output(Pl *p, Term *dest, Goal *marker, struct PlOutput **slot) {
    bool memory = sink(dest);
    Stream start = {.standard = true}, *out = NULL;
    if (memory) {
        start.mode = intern(p, "write");
        start.eof_action = intern(p, "eof_code");
        start.encoding = intern(p, "utf8");
    } else if (!(out = output_target(p, dest)))
        return false;
    pl_choice(p, marker);
    struct PlOutput *capture = calloc(1, sizeof(*capture));
    if (capture && memory) {
        out = &capture->stream;
        *out = start;
        out->file = open_memstream(&capture->data, &capture->size);
        if (!out->file) {
            free(capture);
            capture = NULL;
        }
    }
    if (!capture) {
        --p->run.depth;
        pl_exhausted();
    }
    if (memory) {
        out->id = ++p->stream_id;
        out->next = p->streams;
        p->streams = out;
    }
    capture->saved = p->out;
    capture->saved_id = p->out->id;
    *slot = capture;
    p->out = out;
    return true;
}

bool pl_collected(Pl *p, struct PlOutput *capture, Term *dest) {
    FILE *file = capture->stream.file;
    if (!file)
        return true;
    /* Only want of memory stops a stream in memory. */
    if (fflush(file) || ferror(file))
        pl_exhausted();
    return deliver(p, dest, capture->data, capture->size);
}
void pl_end_output(Pl *p, struct PlOutput *capture) {
    Stream *saved = capture->saved, *out = &capture->stream;
    p->out = saved->file && saved->id == capture->saved_id ? saved : p->user_out;
    if (out->file) {
        Stream **link = &p->streams;
        while (*link != out)
            link = &(*link)->next;
        *link = out->next;
        fclose(out->file);
        free(capture->data);
    }
    free(capture);
}
static bool options(Pl *p, Term *list, Term ***items, size_t *n) {
    *n = 0;
    if (!list)
        return true;
    if (pl_swi(p) && !pl_list_tail(list, NULL, true) && pl_acyclic(p, list)) {
        while (pl_is_cell(p, list))
            list = arg(list, 1);
        return pl_type(p, "list", list);
    }
    if (!pl_items(p, list, false, items, n))
        return false;
    for (size_t i = 0; i < *n; i++)
        if (pl_tag((*items)[i]) == VARIABLE)
            return pl_instantiation(p);
    return true;
}
/* SWI's options are Name(Value) or Name = Value, and Name for Name(true).
 * An operation ignores the names that it does not know. */
static Term *swi_option(Pl *p, Term *item, Name *name) {
    Term *value = NULL;
    if (has(item, "=", 2) && is_atom(arg(item, 0))) {
        value = arg(item, 1);
        item = arg(item, 0);
    } else if (pl_tag(item) == FUNCTOR && pl_arity(item) < 2)
        value = pl_arity(item) ? arg(item, 0) : atom(p, "true");
    else
        pl_type(p, "option", item);
    *name = value ? pl_name(item) : NULL;
    return value;
}
static bool switch_value(Pl *p, Term *v, bool *on) {
    *on = has(v, "true", 0) || has(v, "on", 0) || (pl_tag(v) == INTEGER && pl_i64(v) == 1);
    return *on || has(v, "false", 0) || has(v, "off", 0) ||
           (pl_tag(v) == INTEGER && !pl_i64(v)) || pl_type(p, "bool", v);
}
static bool small_integer(Pl *p, Term *v) {
    if (pl_tag(v) == PL_BIGINT)
        return pl_fault(p, unary(p, "representation_error", unary(p, "int", v)));
    return pl_tag(v) == INTEGER || pl_type(p, "integer", v);
}
static bool boolean(Term *t) {
    return has(t, "true", 0) || has(t, "false", 0);
}
/* Share the ordinary stdio operations when long represents every file
 * offset. Hosts with a wider off_t keep the large-file operations. */
static off_t position(FILE *file) {
    return sizeof(long) == sizeof(off_t) ? ftell(file) : ftello(file);
}
static int seek(FILE *file, int64_t offset, int origin) {
    off_t where = (off_t)offset;
    if ((int64_t)where != offset) {
        errno = EOVERFLOW;
        return -1;
    }
    return sizeof(long) == sizeof(off_t) ? fseek(file, where, origin) : fseeko(file, where, origin);
}

/* Output to a file that keeps its text, from the end or from the start. An
 * explicit reposition is still effective for subsequent output, unlike a
 * descriptor with O_APPEND. */
static FILE *open_kept(Name path, bool at_end) {
    int fd = open(path, O_WRONLY | O_CREAT, 0666);
    if (fd < 0)
        return NULL;
    FILE *file = fdopen(fd, "wb");
    if (file && (!at_end || seek(file, 0, SEEK_END) == 0 || errno == ESPIPE))
        return file;
    int error = errno;
    if (file)
        fclose(file);
    else
        close(fd);
    errno = error;
    return NULL;
}
/* Each byte of a binary stream is a character. */
static void of_bytes(Pl *p, Stream *s) {
    s->binary = true;
    s->encoding = intern(p, "octet");
    s->input.encoding = PL_LATIN_1;
}
static bool publish_stream(Pl *p, Term *ref, Stream value) {
    p->opening = value.file;
    value.id = p->stream_id + 1;
    value.next = p->streams;
    value.input.file = value.file;
    value.input.origin = value.path;
    value.input.line = 1;
    if (value.binary)
        of_bytes(p, &value);
    else if (!value.encoding)
        value.encoding = intern(p, "utf8");
    if (!value.locale.point && pl_swi(p))
        value.locale = *pl_locale(p);
    if (!unify(p, ref, handle(p, &value))) {
        fclose(value.file);
        p->opening = NULL;
        return false;
    }
    Stream *s = p->free_streams;
    if (s)
        p->free_streams = s->next;
    else
        s = pl_alloc(&p->db, sizeof(*s));
    *s = value;
    p->streams = s;
    p->stream_id = s->id;
    p->opening = NULL;
    return true;
}

/* The stream owns its input across backtracking and heap collection.
 * The ordinary reader and its buffered lookahead serve both sources. */
static bool open_string(Pl *p, Term *text, Term *ref) {
    Atom *a = pl_input_string(p, text);
    if (!a)
        return false;
    if (pl_tag(ref) != VARIABLE)
        return pl_uninstantiation(p, ref);
    if (p->stream_id == UINT_MAX)
        return pl_error(p, "resource_error", "open_streams", NULL);
    size_t n = atom_string_len(a);
    FILE *f = fmemopen(NULL, n + 1, "w+");
    if (!f)
        return pl_error(p, "resource_error", "open_streams", NULL);
    if (fwrite(a->ground.sval, 1, n, f) != n || fseek(f, 0, SEEK_SET)) {
        fclose(f);
        return pl_error(p, "system_error", NULL, NULL);
    }
    return publish_stream(p, ref, (Stream){.file = f, .mode = "read",
                                          .reposition = true, .eof_action = "eof_code"});
}

static bool choice(Pl *p, Term *v, Name name, Name values) {
    if (!is_atom(v))
        return pl_type(p, "atom", v);
    const char *at = strstr(values, pl_name(v));
    size_t len = strlen(pl_name(v));
    return (len && at && at[-1] == ' ' && at[len] == ' ') || pl_domain(p, name, v);
}
static bool set_buffer(Pl *p, Stream *s, Term *v) {
    if (!choice(p, v, "buffer", " full line false "))
        return false;
    s->buffer = pl_name(v);
    return true;
}
/* An input is read by blocks of its own, whatever its buffer is called. */
static bool send_through_buffer(Stream *s) {
    int mode = !strcmp(s->buffer, "full") ? _IOFBF : !strcmp(s->buffer, "line") ? _IOLBF : _IONBF;
    return !strcmp(s->mode, "read") || !setvbuf(s->file, NULL, mode, 0);
}
static bool iso_open_option(Pl *p, Term *o, Stream *s, Name *alias) {
    Term *v = pl_arity(o) == 1 ? arg(o, 0) : NULL;
    if (!v)
        return pl_domain(p, "stream_option", o);
    if (pl_tag(v) == VARIABLE && (has(o, "alias", 1) || has(o, "type", 1) ||
                                  has(o, "reposition", 1) || has(o, "eof_action", 1)))
        return pl_instantiation(p);
    if (has(o, "alias", 1) && is_atom(v))
        *alias = pl_name(v);
    else if (has(o, "type", 1) && (has(v, "text", 0) || has(v, "binary", 0)))
        s->binary = has(v, "binary", 0);
    else if (has(o, "reposition", 1) && boolean(v))
        s->reposition = has(v, "true", 0);
    else if (has(o, "eof_action", 1) &&
             (has(v, "error", 0) || has(v, "reset", 0) || has(v, "eof_code", 0)))
        s->eof_action = pl_name(v);
    else
        return pl_domain(p, "stream_option", o);
    return true;
}
static bool swi_open_option(Pl *p, Term *o, Stream *s, Name *alias) {
    Name name;
    Term *v = swi_option(p, o, &name);
    bool on;
    if (!v)
        return false;
    if (!strcmp(name, "alias")) {
        *alias = is_atom(v) ? pl_name(v) : NULL;
        return *alias || pl_type(p, "atom", v);
    }
    if (!strcmp(name, "type")) {
        if (is_atom(v) && !has(v, "text", 0) && !has(v, "binary", 0))
            return pl_domain(p, "stream_option", o);
        s->binary = has(v, "binary", 0);
        return is_atom(v) || pl_type(p, "atom", v);
    }
    if (!strcmp(name, "encoding"))
        return encoding(p, s, v);
    if (!strcmp(name, "newline")) {
        s->input.dos = has(v, "dos", 0);
        return choice(p, v, name, " posix dos detect ");
    }
    if (!strcmp(name, "eof_action")) {
        s->eof_action = is_atom(v) ? pl_name(v) : NULL;
        return choice(p, v, name, " error reset eof_code ");
    }
    if (!strcmp(name, "lock"))
        return choice(p, v, name, " none read shared write exclusive ");
    if (!strcmp(name, "bom"))
        return switch_value(p, v, &s->bom);
    if (!strcmp(name, "reposition"))
        return switch_value(p, v, &s->reposition);
    if (!strcmp(name, "locale"))
        return pl_read_locale(p, v, &s->locale);
    if (!strcmp(name, "buffer"))
        return strcmp(s->mode, "read") ? set_buffer(p, s, v) : is_atom(v) || pl_type(p, "atom", v);
    return (strcmp(name, "wait") && strcmp(name, "close_on_abort")) || switch_value(p, v, &on);
}
/* A file can start with a mark that tells its encoding. */
static void skip_mark(Pl *p, Stream *s) {
    unsigned char start[3] = {0};
    off_t from = position(s->file);
    size_t n = fread(start, 1, sizeof(start), s->file), len = 0;
    Name name = NULL;
    if (n == 3 && !memcmp(start, "\xef\xbb\xbf", 3))
        name = "utf8", len = 3;
    else if (n > 1 && (!memcmp(start, "\xfe\xff", 2) || !memcmp(start, "\xff\xfe", 2)))
        name = start[0] == 0xfe ? "utf16be" : "utf16le", len = 2;
    s->bom = name;
    if (name)
        encoding(p, s, atom(p, name));
    seek(s->file, from + (int64_t)len, SEEK_SET);
    s->input.consumed = len;
}
/* While a program is loaded, its file is a stream like any other. */
Stream *pl_source_stream(Pl *p, FILE *file, Name path) {
    Stream s = {.file = file, .path = path, .mode = intern(p, "read"),
                .eof_action = intern(p, "eof_code")};
    s.reposition = position(file) >= 0;
    if (s.reposition)
        skip_mark(p, &s);
    publish_stream(p, variable(p), s);
    return p->streams;
}
bool pl_stream_encoding(Pl *p, Stream *s, Term *name) {
    return encoding(p, s, name);
}
static bool open_file(Pl *p, Term *call) {
    Term *path = arg(call, 0), *mode = arg(call, 1), *ref = arg(call, 2);
    if (pl_tag(path) == VARIABLE || pl_tag(mode) == VARIABLE)
        return pl_instantiation(p);
    if (pl_swi(p) && !file_name(path) && !pl_text_of(p, path, 0, "string"))
        return false;
    if (!pl_swi(p) && !file_name(path))
        return pl_domain(p, "source_sink", path);
    if (!is_atom(mode))
        return pl_type(p, "atom", mode);
    if (pl_tag(ref) != VARIABLE)
        return pl_uninstantiation(p, ref);
    bool update = pl_swi(p) && has(mode, "update", 0);
    if (!has(mode, "read", 0) && !has(mode, "write", 0) && !has(mode, "append", 0) && !update)
        return pl_domain(p, "io_mode", mode);
    Term **opts = NULL;
    size_t n;
    if (!options(p, pl_arity(call) == 4 ? arg(call, 3) : NULL, &opts, &n))
        return false;
    Name alias = NULL, file = pl_text_of(p, path, 0, NULL);
    bool input = has(mode, "read", 0);
    Stream s = {.path = intern(p, file), .mode = pl_name(mode), .reposition = true, .bom = input,
                .eof_action = intern(p, pl_swi(p) ? "eof_code" : "error")};
    Term *alias_option = NULL, *position_option = NULL;
    for (size_t i = 0; i < n; i++) {
        Name before = alias;
        if (!(pl_swi(p) ? swi_open_option : iso_open_option)(p, opts[i], &s, &alias))
            return false;
        if (alias != before)
            alias_option = opts[i];
        if (has(opts[i], "reposition", 1) && s.reposition)
            position_option = opts[i];
    }
    if (s.binary && s.encoding && strcmp(s.encoding, "octet"))
        return pl_domain(p, "encoding", atom(p, s.encoding));
    if (alias_option && lookup(p, atom(p, alias), NULL))
        return pl_permission(p, "open", "source_sink", alias_option);
    if (p->stream_id == UINT_MAX)
        return pl_error(p, "resource_error", "open_streams", NULL);
    s.file = has(mode, "append", 0) || update ? open_kept(file, !update)
                                              : fopen(file, input ? "rb" : "wb");
    if (!s.file) {
        if (errno == ENOENT)
            return pl_error(p, "existence_error", "source_sink", path);
        if (errno == EMFILE || errno == ENFILE)
            return pl_error(p, "resource_error", "open_streams", NULL);
        return pl_permission(p, "open", "source_sink", path);
    }
    struct stat status;
    if (fstat(fileno(s.file), &status) == 0 && S_ISDIR(status.st_mode)) {
        fclose(s.file);
        return pl_permission(p, "open", "source_sink", path);
    }
    if (s.reposition && position(s.file) < 0) {
        if (position_option) {
            fclose(s.file);
            return pl_permission(p, "open", "source_sink", position_option);
        }
        s.reposition = false;
    }
    if (s.buffer)
        send_through_buffer(&s);
    s.bom = s.bom && pl_swi(p) && !s.binary && (!input || s.reposition);
    if (s.bom && input)
        skip_mark(p, &s);
    else if (s.bom) {
        pl_send(&s, &(PlText){.bytes = "\xef\xbb\xbf", .len = 3});
        s.at = (PlPosition){0};
    }
    /* SWI answers with the name of a stream that has one. */
    bool named = alias && pl_swi(p);
    if (!publish_stream(p, named ? variable(p) : ref, s))
        return false;
    if (alias)
        pl_name_stream(p, p->streams, alias);
    return !named || unify(p, ref, atom(p, alias));
}
int pl_close_stream(Pl *p, Stream *s) {
    if (s == p->in)
        p->in = p->user_in;
    if (s == p->out)
        p->out = p->user_out;
    pl_free_input(&s->input);
    int err = fclose(s->file);
    s->file = NULL;
    for (size_t i = p->n_aliases; i; i--)
        if (p->aliases[i - 1].stream == s)
            forget_name(p, i - 1);
    /* Enumeration snapshots own their property terms. Closed descriptors
     * can be reused immediately, while handle identities are never reused. */
    Stream **link = &p->streams;
    while (*link != s)
        link = &(*link)->next;
    *link = s->next;
    s->next = p->free_streams;
    p->free_streams = s;
    return err;
}
static bool close_file(Pl *p, Term *call) {
    Stream *s = lookup(p, arg(call, 0), "stream_or_alias");
    if (!s)
        return false;
    Term **opts = NULL;
    size_t n;
    if (!options(p, pl_arity(call) == 2 ? arg(call, 1) : NULL, &opts, &n))
        return false;
    bool force = false;
    for (size_t i = 0; i < n; i++) {
        if (has(opts[i], "force", 1) && pl_tag(arg(opts[i], 0)) == VARIABLE)
            return pl_instantiation(p);
        if (!has(opts[i], "force", 1) || !boolean(arg(opts[i], 0)))
            return pl_domain(p, "close_option", opts[i]);
        force = has(arg(opts[i], 0), "true", 0);
    }
    if (s->standard) {
        /* Closing host output sends buffered text without closing the file. */
        return !strcmp(s->mode, "read") || !fflush(s->file) || force ||
               pl_error(p, "system_error", NULL, NULL);
    }
    return !pl_close_stream(p, s) || force || pl_error(p, "system_error", NULL, NULL);
}
static bool at_end(Stream *s) {
    if (strcmp(s->mode, "read"))
        return false;
    if (s->past)
        return true;
    if (s->input.buffered)
        return s->input.look[0] == EOF;
    if (feof(s->file))
        return true;
    int fd = fileno(s->file);
    struct stat status;
    if (fd >= 0 && fstat(fd, &status) == 0 && S_ISREG(status.st_mode))
        return position(s->file) >= status.st_size;
    /* A read on an idle terminal or an open, empty pipe could block.
     * On hangup, stdio can still contain unread bytes. */
    struct pollfd ready = {.fd = fd, .events = POLLIN};
    if (fd >= 0 && (poll(&ready, 1, 0) != 1 || !(ready.revents & (POLLIN | POLLHUP))))
        return false;
    return pl_peek(&s->input, 0) == EOF && !ferror(s->file);
}
static Term *swi_position(Pl *p, Stream *s) {
    bool input = !strcmp(s->mode, "read");
    return pl_position(p, (uint64_t[]){input ? s->input.characters : s->at.characters,
                                       input ? s->input.line : s->at.line + 1,
                                       input ? s->input.column : s->at.column,
                                       input ? s->input.consumed : s->written});
}
static Name buffering(Stream *s) {
    return s->buffer ? s->buffer : s->file == stderr ? "false" : s->standard ? "line" : "full";
}
static Term *property(Pl *p, Stream *s, int k) {
    switch (k) {
    case 0: return unary(p, "mode", atom(p, s->mode));
    case 1: return atom(p, !strcmp(s->mode, "read") ? "input" : "output");
    case 2: return unary(p, "type", atom(p, s->binary ? "binary" : "text"));
    case 3: return unary(p, "eof_action", atom(p, s->eof_action));
    case 4: return unary(p, "reposition", atom(p, s->reposition ? "true" : "false"));
    case 5:
        if (pl_swi(p) && strcmp(s->mode, "read"))
            return NULL;
        return unary(p, "end_of_stream", atom(p, s->past ? "past" : at_end(s) ? "at" : "not"));
    case 6: return s->path ? unary(p, "file_name", atom(p, s->path)) : NULL;
    case 8: {
        if (pl_swi(p))
            return unary(p, "position", swi_position(p, s));
        off_t pos = position(s->file);
        /* Pipes have a logical position even though they cannot seek.
         * Buffered lookahead counts only after the reader consumes it. */
        if (pos < 0)
            pos = !strcmp(s->mode, "read") ? s->input.consumed : s->written;
        else
            for (unsigned j = 0; j < s->input.buffered; j++)
                if (s->input.look[j] != EOF)
                    pos--;
        Term *offset = integer(p, pos);
        if (s->past)
            offset = unary(p, "$past", offset);
        return unary(p, "position", binary(p, "$position", integer(p, s->id), offset));
    }
    case 9: return fileno(s->file) < 0 ? NULL : unary(p, "file_no", integer(p, fileno(s->file)));
    case 10: return unary(p, "buffer", atom(p, buffering(s)));
    case 11: return unary(p, "encoding", atom(p, s->encoding));
    case 12: return unary(p, "newline", atom(p, s->input.dos ? "dos" : "posix"));
    case 13: return s->bom ? unary(p, "bom", atom(p, "true")) : NULL;
    case 14:
        return (s->tty ? !strcmp(s->tty, "true") : isatty(fileno(s->file)))
                   ? unary(p, "tty", atom(p, "true")) : NULL;
    case 17:
        return unary(p, "locale", pl_locale_term(p, s->locale.point ? &s->locale : pl_locale(p)));
    /* What holds for every stream here. */
    case 15: return unary(p, "error", atom(p, "false"));
    case 16: return unary(p, "close_on_abort", atom(p, s->standard ? "false" : "true"));
    case 18: return unary(p, "representation_errors", atom(p, "error"));
    case 19: return unary(p, "write_errors", atom(p, "error"));
    case 20: return unary(p, "timeout", atom(p, "infinite"));
    case 21:
        return strcmp(buffering(s), "false")
                   ? unary(p, "buffer_size", integer(p, s->buffer_size ? s->buffer_size : 4096))
                   : NULL;
    default: return NULL;
    }
}
static bool properties(Pl *p, Goal *g, Term *ref, Term *prop) {
    bool all = pl_tag(ref) == VARIABLE;
    if (!all && !stream_term(p, ref) && !(pl_swi(p) && is_atom(ref)))
        return pl_domain(p, "stream", ref);
    /* The first nine are ISO's. */
    static const Name fields[] = {"mode", NULL, "type", "eof_action", "reposition", "end_of_stream",
                                  "file_name", "alias", "position", "file_no", "buffer", "encoding",
                                  "newline", "bom", "tty", "error", "close_on_abort", "locale",
                                  "representation_errors", "write_errors", "timeout",
                                  "buffer_size"};
    unsigned start = 0, end = pl_swi(p) ? sizeof(fields) / sizeof(*fields) : 9;
    if (pl_tag(prop) != VARIABLE) {
        for (; start < end; start++)
            if (fields[start] ? has(prop, fields[start], 1)
                              : has(prop, "input", 0) || has(prop, "output", 0))
                break;
        if (start == end)
            return !pl_swi(p) && pl_domain(p, "stream_property", prop);
        end = start + 1;
    }
    /* In the strict profile a previously issued handle is a valid
     * pattern, but a closed stream has no current properties. */
    Stream *s = all ? p->streams : lookup(p, ref, p->strict ? NULL : "stream");
    if (!s)
        return false;
    Rows rows = {0};
    for (; s; s = all ? s->next : NULL) {
        Term *id = all ? handle(p, s) : ref;
        for (unsigned k = start; k < end; k++) {
            if (fields[k] && !strcmp(fields[k], "alias")) {
                if (pl_tag(prop) != VARIABLE && current(p, arg(prop, 0))) {
                    if (s == *current(p, arg(prop, 0)))
                        pl_add_row(p, &rows, id, prop, NULL);
                    continue;
                }
                for (size_t i = 0; i < p->n_aliases; i++)
                    if (p->aliases[i].stream == s)
                        pl_add_row(p, &rows, id, unary(p, "alias", atom(p, p->aliases[i].name)), NULL);
                continue;
            }
            Term *value = property(p, s, k);
            if (!value || (pl_tag(prop) != VARIABLE && pl_name(prop) != pl_name(value)))
                continue;
            pl_add_row(p, &rows, id, value, NULL);
        }
    }
    return pl_rows(g, rows);
}
/* Forget what was read ahead before the file moved. */
static void restart(Stream *s) {
    s->past = false;
    s->input.buffered = 0;
    pl_free_input(&s->input);
}
static bool set_position(Pl *p, Term *ref, Term *pos) {
    Stream *s = lookup(p, ref, "stream_or_alias");
    if (!s)
        return false;
    if (pl_tag(pos) == VARIABLE)
        return pl_instantiation(p);
    if (pl_swi(p)) {
        bool good = has(pos, "$stream_position", 4);
        for (unsigned i = 0; good && i < 4; i++)
            good = pl_tag(arg(pos, i)) == INTEGER && pl_i64(arg(pos, i)) >= 0;
        if (!good)
            return pl_domain(p, "stream_position", pos);
        if (!s->reposition || seek(s->file, pl_i64(arg(pos, 3)), SEEK_SET))
            return pl_permission(p, "reposition", "stream", ref);
        restart(s);
        s->input.characters = s->at.characters = (uint64_t)pl_i64(arg(pos, 0));
        s->input.line = (unsigned)pl_i64(arg(pos, 1));
        s->at.line = (uint64_t)s->input.line - 1;
        s->input.column = (unsigned)pl_i64(arg(pos, 2));
        s->at.column = s->input.column;
        s->input.consumed = s->written = (uint64_t)pl_i64(arg(pos, 3));
        return true;
    }
    if (!has(pos, "$position", 2) || pl_tag(arg(pos, 0)) != INTEGER || pl_i64(arg(pos, 0)) != s->id)
        return pl_domain(p, "stream_position", pos);
    Term *offset = arg(pos, 1);
    bool past = has(offset, "$past", 1);
    if (past)
        offset = arg(offset, 0);
    if (pl_tag(offset) != INTEGER || pl_i64(offset) < 0 || (past && strcmp(s->mode, "read")))
        return pl_domain(p, "stream_position", pos);
    if (!s->reposition || seek(s->file, pl_i64(offset), SEEK_SET))
        return pl_permission(p, "reposition", "stream", ref);
    restart(s);
    s->past = past;
    s->input.consumed = s->written = pl_i64(offset);
    return true;
}
/* seek(Stream, Offset, Method, NewLocation) */
static bool seek_stream(Pl *p, Term *call) {
    Stream *s = lookup(p, arg(call, 0), "stream_or_alias");
    Term *offset = arg(call, 1), *method = arg(call, 2);
    if (!s)
        return false;
    if (pl_tag(offset) != INTEGER)
        return pl_tag(offset) == VARIABLE ? pl_instantiation(p) : pl_domain(p, "integer", offset);
    int64_t from = 0;
    if (has(method, "current", 0))
        from = (int64_t)(strcmp(s->mode, "read") ? s->written : s->input.consumed);
    else if (has(method, "eof", 0)) {
        struct stat status;
        fflush(s->file);
        from = fstat(fileno(s->file), &status) ? 0 : (int64_t)status.st_size;
    } else if (!has(method, "bof", 0))
        return !is_atom(method) ? pl_type(p, "atom", method) : pl_domain(p, "seek_method", method);
    from += pl_i64(offset);
    if (from < 0)
        return pl_domain(p, "position", offset);
    if (!s->reposition || seek(s->file, from, SEEK_SET))
        return pl_permission(p, "reposition", "stream", arg(call, 0));
    restart(s);
    s->input.consumed = s->written = s->input.characters = s->at.characters = (uint64_t)from;
    return unify(p, arg(call, 3), integer(p, from));
}
/* set_stream(Stream, Attribute) */
static bool set_stream(Pl *p, Term *ref, Term *attribute) {
    Stream *s = lookup(p, ref, "stream_or_alias");
    if (!s)
        return false;
    if (pl_arity(attribute) != 1)
        return pl_type(p, "stream_attribute", attribute);
    Name name = pl_name(attribute);
    Term *v = arg(attribute, 0);
    bool on;
    if (!strcmp(name, "alias")) {
        if (!is_atom(v))
            return pl_type(p, "atom", v);
        if (current(p, v)) {
            if (!strcmp(s->mode, "read") != has(v, "current_input", 0))
                return pl_domain(p, name, v);
            *current(p, v) = s;
            return true;
        }
        pl_name_stream(p, s, pl_name(v));
        if (has(v, "user_input", 0))
            p->user_in = s;
        else if (has(v, "user_output", 0))
            p->user_out = s;
        return true;
    }
    if (!strcmp(name, "encoding"))
        return encoding(p, s, v);
    if (!strcmp(name, "newline")) {
        s->input.dos = has(v, "dos", 0);
        return choice(p, v, name, " posix dos detect ");
    }
    if (!strcmp(name, "eof_action")) {
        if (!choice(p, v, name, " error reset eof_code "))
            return false;
        s->eof_action = pl_name(v);
        return true;
    }
    if (!strcmp(name, "type")) {
        if (!choice(p, v, name, " text binary "))
            return false;
        if (has(v, "binary", 0))
            of_bytes(p, s);
        else if (s->binary) {
            s->binary = false;
            s->encoding = intern(p, "utf8");
            s->input.encoding = PL_UTF_8;
        }
        return true;
    }
    if (!strcmp(name, "file_name")) {
        Name path = pl_text_of(p, v, 0, "string");
        if (path)
            s->path = intern(p, path);
        return path;
    }
    if (!strcmp(name, "line_position")) {
        if (!small_integer(p, v))
            return false;
        s->input.column = (unsigned)pl_i64(v);
        s->at.column = (uint64_t)pl_i64(v);
        return true;
    }
    if (!strcmp(name, "buffer"))
        return set_buffer(p, s, v) &&
               (send_through_buffer(s) || pl_error(p, "system_error", NULL, NULL));
    if (!strcmp(name, "buffer_size")) {
        if (!small_integer(p, v))
            return false;
        if (pl_i64(v) < 1)
            return pl_domain(p, "not_less_than_one", v);
        s->buffer_size = (unsigned)pl_i64(v);
        return true;
    }
    if (!strcmp(name, "tty")) {
        if (!switch_value(p, v, &on))
            return false;
        s->tty = intern(p, on ? "true" : "false");
        return true;
    }
    /* These make no difference to what a program reads and writes here. */
    if (!strcmp(name, "close_on_abort") || !strcmp(name, "close_on_exec") ||
        !strcmp(name, "record_position"))
        return switch_value(p, v, &on);
    if (!strcmp(name, "representation_errors") || !strcmp(name, "encoding_errors") ||
        !strcmp(name, "write_errors") || !strcmp(name, "unicode_atoms"))
        return is_atom(v) || pl_type(p, "atom", v);
    if (!strcmp(name, "timeout") && !pl_number(pl_tag(v)))
        return has(v, "infinite", 0) || pl_type(p, "float", v);
    if (!strcmp(name, "locale"))
        return pl_read_locale(p, v, &s->locale);
    return pl_domain(p, "stream_attribute", attribute);
}
/* What SWI reads where the input is not in the encoding of its stream. */
enum { NO_CHARACTER = 0xfffd };
static bool readable(Pl *p, Stream *s, Term *ref) {
    if (!s->past)
        return true;
    if (!strcmp(s->eof_action, "error"))
        return pl_permission(p, "input", "past_end_of_stream", target(p, ref, true));
    if (!strcmp(s->eof_action, "reset")) {
        clearerr(s->file);
        s->input.buffered = 0;
        s->past = false;
    }
    return true;
}
/* SWI takes a character as itself or as its code. */
static int character(Pl *p, Term *x) {
    return pl_character(p, x, pl_tag(x) == INTEGER);
}
static bool character_io(Pl *p, Term *call, bool write, bool peek, bool byte, bool code) {
    Term *ref = pl_arity(call) == 2 ? arg(call, 0) : NULL, *x = arg(call, pl_arity(call) - 1);
    if (write && pl_tag(x) == VARIABLE)
        return pl_instantiation(p);
    if (write && byte && (pl_tag(x) != INTEGER || pl_i64(x) < 0 || pl_i64(x) > 255))
        return pl_type(p, "byte", x);
    Stream *s = pl_select_stream(p, ref, !write, byte);
    if (!s)
        return false;
    if (write) {
        int c = byte ? (int)pl_i64(x) : pl_swi(p) ? character(p, x) : pl_character(p, x, code);
        if (c < 0)
            return false;
        char bytes[5] = {(char)c};
        bool raw = !c || (byte && s->input.encoding != PL_LATIN_1);
        if (!raw)
            pl_utf8(bytes, (uint32_t)c);
        return put_bytes(p, s, bytes, raw ? 1 : strlen(bytes));
    }
    int given = 0;
    if (pl_swi(p) && !byte && pl_tag(x) != VARIABLE) {
        bool end = has(x, "end_of_file", 0) || (pl_tag(x) == INTEGER && pl_i64(x) == -1);
        given = end ? -1 : character(p, x);
        if (given < 0 && !end)
            return false;
    } else if (pl_tag(x) != VARIABLE) {
        if (byte && (pl_tag(x) != INTEGER || pl_i64(x) < -1 || pl_i64(x) > 255))
            return pl_type(p, "in_byte", x);
        if (code && pl_tag(x) != INTEGER)
            return pl_type(p, "integer", x);
        if (code && (pl_i64(x) < -1 || pl_i64(x) > 0x10ffff ||
                     (pl_i64(x) >= 0xd800 && pl_i64(x) <= 0xdfff)))
            return pl_error(p, "representation_error", "in_character_code", NULL);
        if (!byte && !code && !has(x, "end_of_file", 0)) {
            const char *name = is_atom(x) ? pl_name(x) : "";
            if (pl_code(&name) < 0 || *name)
                return pl_type(p, "in_character", x);
        }
    }
    if (!readable(p, s, ref))
        return false;
    int value = pl_peek(&s->input, 0);
    if (value == EOF) {
        if (ferror(s->file))
            return pl_error(p, "system_error", NULL, NULL);
        if (!peek)
            s->past = true;
        if (pl_swi(p) && !byte && pl_tag(x) != VARIABLE)
            return given < 0;
        return unify(p, x, byte || code ? integer(p, -1) : atom(p, "end_of_file"));
    }
    unsigned len = 1;
    int c = byte && s->input.encoding != PL_LATIN_1 ? value : pl_input_code(&s->input, 0, &len);
    if (!peek)
        for (unsigned i = 0; i < len; i++)
            pl_get(&s->input);
    if (c < 0 && pl_swi(p))
        c = NO_CHARACTER;
    if (c < 0)
        return pl_error(p, "representation_error", "character", NULL);
    if (pl_swi(p) && !byte && pl_tag(x) != VARIABLE)
        return given == c;
    if (byte || code)
        return unify(p, x, integer(p, c));
    char chars[5];
    pl_utf8(chars, c);
    return unify(p, x, atom(p, chars));
}
/* Read characters up to LIMIT, the end, or one of STOPS, which is taken
 * too and becomes END. At the end of the input END is -1. */
static bool take(Pl *p, Stream *s, Name stops, size_t limit, PlText *text, size_t *count, int *end) {
    *end = -2;
    for (*count = 0; *count < limit;) {
        unsigned width;
        int c = pl_input_code(&s->input, 0, &width);
        if (!width) {
            *end = -1;
            if (!ferror(s->file))
                return true;
            pl_drop(text->bytes);
            return pl_error(p, "system_error", NULL, NULL);
        }
        if (c < 0) {
            if (!pl_swi(p)) {
                pl_drop(text->bytes);
                return pl_error(p, "representation_error", "character", NULL);
            }
            c = NO_CHARACTER;
        }
        while (width--)
            pl_get(&s->input);
        if (stops && pl_contains_code(stops, c)) {
            *end = c;
            return true;
        }
        char bytes[5] = {0};
        if (c)
            pl_utf8(bytes, (uint32_t)c);
        pl_put(text, bytes, c ? strlen(bytes) : 1);
        ++*count;
    }
    return true;
}
static bool unify_text(Pl *p, Term *out, PlText *text) {
    Atom *value = atom_string_n(p->heap, text->bytes ? text->bytes : "", text->len);
    pl_drop(text->bytes);
    return unify(p, out, pl_owned_leaf(p, value));
}
static bool length_limit(Pl *p, Term *length, size_t *limit) {
    if (pl_tag(length) != INTEGER)
        return pl_type(p, "integer", length);
    if (pl_i64(length) < 0)
        return pl_domain(p, "not_less_than_zero", length);
    *limit = (size_t)pl_i64(length);
    return true;
}
static bool read_string(Pl *p, Term *ref, Term *length, Term *out) {
    Stream *s = pl_select_stream(p, ref, true, 0);
    size_t limit = SIZE_MAX, count;
    int end;
    PlText text = {0};
    return s && readable(p, s, ref) &&
           (pl_tag(length) == VARIABLE || length_limit(p, length, &limit)) &&
           take(p, s, NULL, limit, &text, &count, &end) && unify_text(p, out, &text) &&
           (pl_tag(length) != VARIABLE || unify(p, length, integer(p, (int64_t)count)));
}
/* read_string(Stream, Separators, Padding, End, String) */
static bool read_field(Pl *p, Term *call) {
    Stream *s = pl_select_stream(p, arg(call, 0), true, 0);
    Name stops = s ? pl_text_of(p, arg(call, 1), PL_TEXT_LIST, "string") : NULL;
    Name padding = stops ? pl_text_of(p, arg(call, 2), PL_TEXT_LIST, "string") : NULL;
    if (!padding || !readable(p, s, arg(call, 0)))
        return false;
    PlText text = {0};
    size_t count;
    unsigned width;
    int c, end;
    while ((c = pl_input_code(&s->input, 0, &width)) >= 0 && width && pl_contains_code(padding, c))
        while (width--)
            pl_get(&s->input);
    if (!take(p, s, stops, SIZE_MAX, &text, &count, &end))
        return false;
    while (text.len) {
        size_t last = text.len - 1;
        while (last && ((unsigned char)text.bytes[last] & 0xc0) == 0x80)
            last--;
        uint32_t code, len;
        if (!cetta_utf8_decode_one((const uint8_t *)text.bytes, text.len, last, &code, &len) ||
            !pl_contains_code(padding, (int)code))
            break;
        text.len = last;
    }
    return unify_text(p, arg(call, 4), &text) && unify(p, arg(call, 3), integer(p, end));
}
/* Look at the next characters: read them and put them back. */
static bool peek_text(Pl *p, Stream *s, size_t limit, PlText *text) {
    Input before = s->input;
    size_t count;
    int end;
    if (!take(p, s, NULL, limit, text, &count, &end))
        return false;
    Input *in = &s->input;
    PlText again = {0};
    pl_put(&again, text->bytes, text->len);
    for (unsigned i = 0; i < in->buffered; i++)
        if (in->look[i] != EOF)
            pl_put(&again, (char[]){(char)in->look[i]}, 1);
    if (in->pushed)
        pl_put(&again, in->pushed + in->taken, in->n_pushed - in->taken);
    pl_free_input(in);
    in->buffered = 0;
    in->line = before.line;
    in->column = before.column;
    in->consumed = before.consumed;
    in->characters = before.characters;
    in->taken = 0;
    in->n_pushed = again.len;
    if (again.len) {
        in->pushed = malloc(again.len);
        if (!in->pushed)
            pl_exhausted();
        memcpy(in->pushed, again.bytes, again.len);
    }
    pl_drop(again.bytes);
    return true;
}
static bool peek_string(Pl *p, Term *ref, Term *length, Term *out) {
    Stream *s = pl_select_stream(p, ref, true, 0);
    size_t limit = 0;
    PlText text = {0};
    return s && length_limit(p, length, &limit) && readable(p, s, ref) &&
           peek_text(p, s, limit, &text) && unify_text(p, out, &text);
}
/* What can be read without waiting for more: what is there already, else
 * the next part of the file or the next line of another source. */
enum { PENDING = 4096 };
static bool read_pending(Pl *p, Term *call, bool codes) {
    Stream *s = pl_select_stream(p, arg(call, 0), true, 0);
    if (!s || !readable(p, s, arg(call, 0)))
        return false;
    Input *in = &s->input;
    PlText text = {0};
    size_t count = 0;
    int end = -2;
    if (in->pushed) {
        uint64_t until = in->consumed + in->buffered + (in->n_pushed - in->taken);
        while (in->consumed < until && end == -2)
            if (!take(p, s, NULL, 1, &text, &count, &end))
                return false;
    } else if (s->reposition) {
        if (!take(p, s, NULL, PENDING, &text, &count, &end))
            return false;
    } else if (!take(p, s, "\n", PENDING, &text, &count, &end))
        return false;
    else if (end >= 0)
        pl_put(&text, "\n", 1);
    if (!text.len) {
        pl_drop(text.bytes);
        return unify(p, arg(call, 1), nil(p)) && unify(p, arg(call, 2), nil(p));
    }
    Term *list, **next = &list;
    for (size_t i = 0; i < text.len;) {
        uint32_t c = 0, width = 1;
        char bytes[5];
        if (text.bytes[i])
            cetta_utf8_decode_one((const uint8_t *)text.bytes, text.len, i, &c, &width);
        i += width;
        pl_utf8(bytes, c);
        *next = cons(p, codes ? integer(p, c) : atom(p, bytes), NULL);
        next = pl_arg_slot(*next, 1);
    }
    *next = arg(call, 2);
    pl_drop(text.bytes);
    return unify(p, arg(call, 1), list);
}
static bool fill_buffer(Pl *p, Term *ref) {
    Stream *s = pl_select_stream(p, ref, true, 0);
    PlText text = {0};
    if (!s || !readable(p, s, ref) || !peek_text(p, s, PENDING, &text))
        return false;
    pl_drop(text.bytes);
    return true;
}
static bool copy_data(Pl *p, Term *call) {
    Stream *in = pl_select_stream(p, arg(call, 0), true, -1);
    Stream *out = in ? pl_select_stream(p, arg(call, 1), false, -1) : NULL;
    Term *length = pl_arity(call) == 3 ? arg(call, 2) : NULL;
    if (!out || (length && !small_integer(p, length)) || !readable(p, in, arg(call, 0)))
        return false;
    size_t left = !length ? SIZE_MAX : pl_i64(length) > 0 ? (size_t)pl_i64(length) : 0, count;
    for (int end = -2; left && end == -2; left -= count) {
        PlText text = {0};
        size_t part = left < PENDING ? left : PENDING;
        if (!take(p, in, NULL, part, &text, &count, &end))
            return false;
        if (!finish_text(p, out, &text, true))
            return false;
    }
    return true;
}
static bool open_null_stream(Pl *p, Term *ref) {
    if (pl_tag(ref) != VARIABLE)
        return pl_uninstantiation(p, ref);
    FILE *file = fopen("/dev/null", "wb");
    return file ? publish_stream(p, ref, (Stream){.file = file, .mode = intern(p, "append"),
                                                  .eof_action = intern(p, "eof_code"), .buffer = "false"})
                : pl_error(p, "resource_error", "open_streams", NULL);
}
/* Cut the file off where the stream is. */
static bool end_stream(Pl *p, Term *ref) {
    Stream *s = pl_select_stream(p, ref, false, -1);
    if (!s)
        return false;
    fflush(s->file);
    off_t end = position(s->file);
    return (end >= 0 && !ftruncate(fileno(s->file), end)) ||
           pl_permission(p, "set_end_of_stream", "stream", ref);
}
static bool iso_read_options(Pl *p, Term **items, size_t n) {
    for (size_t i = 0; i < n; i++) {
        Term *t = items[i];
        if ((!has(t, "variables", 1) && !has(t, "variable_names", 1) && !has(t, "singletons", 1)) ||
            !pl_list_tail(arg(t, 0), NULL, false))
            return pl_domain(p, "read_option", t);
    }
    return true;
}
/* ERRORS says what to do about a syntax error: throw it, or fail or read on
 * after a report, or fail quietly. */
static bool swi_read_options(Pl *p, Term **items, size_t n, PlReading *asked, Name *errors,
                             bool *cycles) {
    static const struct {
        Name name, values;
    } choices[] = {{"double_quotes", "atom codes chars string"},
                   {"back_quotes", "codes chars string symbol_char"},
                   {"syntax_errors", "error fail quiet dec10"},
                   {"module", NULL}};
    for (size_t i = 0; i < n; i++) {
        Name name;
        Term *v = swi_option(p, items[i], &name);
        if (!v)
            return false;
        bool *field = !strcmp(name, "character_escapes") ? &asked->syntax.no_escapes
                      : !strcmp(name, "var_prefix")      ? &asked->syntax.var_prefix
                      : !strcmp(name, "cycles")          ? cycles
                                                         : NULL;
        if (field) {
            if (!switch_value(p, v, field))
                return false;
            *field ^= field == &asked->syntax.no_escapes;
        }
        asked->places |= !strcmp(name, "subterm_positions");
        asked->comments |= !strcmp(name, "comments");
        for (size_t k = 0; k < sizeof(choices) / sizeof(*choices); k++) {
            if (strcmp(name, choices[k].name))
                continue;
            if (!is_atom(v))
                return pl_type(p, "atom", v);
            if (choices[k].values && !pl_one_of(choices[k].values, pl_name(v)))
                return pl_domain(p, name, v);
            if (k < 3)
                *(k == 0   ? &asked->syntax.double_quotes
                  : k == 1 ? &asked->syntax.back_quotes
                           : errors) = pl_name(v);
        }
    }
    return true;
}
/* A term that contains itself can be written as @(Template, Equations). */
static bool solved(Pl *p, Term **term) {
    if (!has(*term, "@", 2))
        return true;
    Term **equations;
    size_t n;
    if (!pl_items(p, arg(*term, 1), false, &equations, &n))
        return false;
    for (size_t i = 0; i < n; i++) {
        if (!has(equations[i], "=", 2))
            return pl_type(p, "equation", equations[i]);
        if (!unify(p, arg(equations[i], 0), arg(equations[i], 1)))
            return false;
    }
    *term = arg(*term, 0);
    return true;
}
static bool input_term(Pl *p, Term *ref, Term *result, Term *opts) {
    Stream *s = pl_select_stream(p, ref, true, 0);
    if (!s || !readable(p, s, ref))
        return false;
    Term **items = NULL;
    size_t n = 0;
    PlReading asked = {.syntax = p->syntax};
    Name errors = "error";
    bool cycles = false;
    if (!options(p, opts, &items, &n) ||
        !(pl_swi(p) ? swi_read_options(p, items, n, &asked, &errors, &cycles)
                    : iso_read_options(p, items, n)))
        return false;
    Vars vars = {0};
    Term *value = pl_read_with(p, &s->input, &vars, &asked);
    while (p->error && strcmp(errors, "error") && has(p->error, "error", 2) &&
           has(arg(p->error, 0), "syntax_error", 1)) {
        if (strcmp(errors, "quiet"))
            pl_diagnostic(p, &s->input);
        p->error = NULL;
        vars.len = 0;
        if (strcmp(errors, "dec10"))
            break;
        value = pl_read_with(p, &s->input, &vars, &asked);
    }
    if (!value && !p->error && !s->input.error_line) {
        s->past = true;
        value = atom(p, "end_of_file");
    }
    bool ok = value && (!cycles || solved(p, &value)) && unify(p, result, value);
    for (size_t i = 0; ok && i < n; i++) {
        Name name;
        Term *v = swi_option(p, items[i], &name), *answer = NULL;
        bool all = !strcmp(name, "variables"), once = !strcmp(name, "singletons");
        if (all || !strcmp(name, "variable_names") || (once && !has(v, "warning", 0))) {
            answer = nil(p);
            for (size_t j = vars.len; j; j--) {
                Variable x = vars.items[j - 1];
                if (all)
                    answer = cons(p, x.var, answer);
                else if (strcmp(x.name, "_") && (!once || x.uses == 1))
                    answer = cons(p, binary(p, "=", atom(p, x.name), x.var), answer);
            }
        } else if (!strcmp(name, "subterm_positions"))
            answer = asked.place;
        else if (!strcmp(name, "term_position"))
            answer = pl_position(p, asked.at);
        else if (!strcmp(name, "comments"))
            answer = asked.found;
        else if (!strcmp(name, "quasi_quotations"))
            answer = nil(p);
        ok = !answer || unify(p, v, answer);
    }
    pl_drop(vars.items);
    return ok;
}
/* The names that write_term/2 gives to variables. SWI checks each pair
 * before it looks at the rest of the list. */
static bool variable_names(Pl *p, Term *option, Vars *names) {
    Term *list = arg(option, pl_arity(option) - 1), *end = pl_list_tail(list, NULL, pl_swi(p));
    if (!end && !pl_swi(p))
        return pl_domain(p, "write_option", option);
    if (pl_swi(p) ? !end && !pl_acyclic(p, list) : pl_tag(end) == VARIABLE)
        return pl_items(p, list, false, NULL, NULL);
    *names = (Vars){.items = pl_raw(p->heap, sizeof(Variable))};
    for (; pl_is_cell(p, list); list = arg(list, 1)) {
        Term *item = arg(list, 0);
        bool pair = has(item, "=", 2);
        Term *name = pair ? arg(item, 0) : item;
        if (pl_tag(name) == VARIABLE)
            return pl_instantiation(p);
        if (!pair || !is_atom(name))
            return !pl_swi(p) ? pl_domain(p, "write_option", option)
                              : pl_type(p, pair ? "atom" : "variable_assignment", name);
        if (pl_swi(p) && !pl_variable_name(p, pl_name(name)))
            return pl_domain(p, "variable_name", name);
        if (pl_tag(arg(item, 1)) != VARIABLE)
            continue;
        if (names->len == names->cap) {
            size_t cap = names->cap ? 2 * names->cap : 8;
            Variable *grown = pl_raw(p->heap, cap * sizeof(Variable));
            memcpy(grown, names->items, names->len * sizeof(Variable));
            names->items = grown;
            names->cap = cap;
        }
        names->items[names->len++] = (Variable){pl_name(name), arg(item, 1), 0};
    }
    return pl_is_nil(p, list) || pl_type(p, "list", list);
}
static bool iso_write_options(Pl *p, Term *list, PlStyle *style, Vars *names) {
    Term **items = NULL;
    size_t n = 0;
    if (!options(p, list, &items, &n))
        return false;
    for (size_t i = 0; i < n; i++) {
        Term *o = items[i];
        if (has(o, "variable_names", 1)) {
            if (!variable_names(p, o, names))
                return false;
            style->names = names;
            continue;
        }
        bool *field = has(o, "quoted", 1)       ? &style->quoted
                      : has(o, "ignore_ops", 1) ? &style->ignore_ops
                      : has(o, "numbervars", 1) ? &style->numbervars
                                                : NULL;
        if (field && pl_tag(arg(o, 0)) == VARIABLE)
            return pl_instantiation(p);
        if (!field || !boolean(arg(o, 0)))
            return pl_domain(p, "write_option", o);
        *field = has(arg(o, 0), "true", 0);
    }
    style->plain_braces = style->ignore_ops;
    return true;
}
static bool swi_write_options(Pl *p, Term *list, PlStyle *style, Vars *names, bool *hook) {
    static const struct {
        Name name;
        size_t field;
        bool off;
    } switches[] = {{"quoted", offsetof(PlStyle, quoted)},
                    {"ignore_ops", offsetof(PlStyle, ignore_ops)},
                    {"numbervars", offsetof(PlStyle, numbervars)},
                    {"dotlists", offsetof(PlStyle, dotlists)},
                    {"no_lists", offsetof(PlStyle, no_lists)},
                    {"brace_terms", offsetof(PlStyle, plain_braces), true},
                    {"character_escapes", offsetof(PlStyle, literal), true},
                    {"character_escapes_unicode", offsetof(PlStyle, unicode)},
                    {"quote_non_ascii", offsetof(PlStyle, ascii)},
                    {"cycles", offsetof(PlStyle, no_cycles), true},
                    {"partial", offsetof(PlStyle, partial)},
                    {"portray", offsetof(PlStyle, portray)},
                    {"$portrayed", offsetof(PlStyle, portrayed)},
                    {"fullstop", offsetof(PlStyle, full_stop)},
                    {"nl", offsetof(PlStyle, new_line)}};
    static const struct {
        Name name, values, domain;
    } choices[] = {{"spacing", "standard next_argument", "spacing"},
                   {"attributes", "ignore dots write portray", NULL},
                   {"blobs", "portray", NULL},
                   {"module", NULL, NULL},
                   {"float_format", NULL, NULL}};
    Term **items = NULL;
    size_t n = 0;
    if (!options(p, list, &items, &n))
        return false;
    bool braces = false;
    for (size_t i = 0; i < n; i++) {
        Name name;
        Term *v = swi_option(p, items[i], &name);
        if (!v)
            return false;
        for (size_t k = 0; k < sizeof(switches) / sizeof(*switches); k++) {
            bool on;
            if (strcmp(name, switches[k].name))
                continue;
            if (!switch_value(p, v, &on))
                return false;
            *(bool *)((char *)style + switches[k].field) = on != switches[k].off;
            braces |= switches[k].field == offsetof(PlStyle, plain_braces);
        }
        for (size_t k = 0; k < sizeof(choices) / sizeof(*choices); k++) {
            if (strcmp(name, choices[k].name))
                continue;
            if (!is_atom(v))
                return pl_type(p, "atom", v);
            if (choices[k].values && !pl_one_of(choices[k].values, pl_name(v)))
                return choices[k].domain ? pl_domain(p, choices[k].domain, v)
                                         : pl_domain(p, "write_option", list);
            if (!strcmp(name, "spacing"))
                style->spaced = *pl_name(v) == 'n';
            else if (!strcmp(name, "float_format"))
                style->float_format = pl_name(v);
        }
        if (!strcmp(name, "priority")) {
            if (!small_integer(p, v))
                return false;
            if (pl_i64(v) < 0 || pl_i64(v) > 1200)
                return pl_domain(p, "operator_priority", v);
            style->priority = (int)pl_i64(v);
        } else if (!strcmp(name, "max_depth")) {
            if (!small_integer(p, v))
                return false;
            style->depth = pl_i64(v);
        } else if (!strcmp(name, "max_text")) {
            if (!small_integer(p, v))
                return false;
            style->longest = pl_i64(v) < 0 ? 0 : (size_t)pl_i64(v) + 1;
        } else if (!strcmp(name, "truncated")) {
            bool on;
            if (pl_tag(v) != VARIABLE && !switch_value(p, v, &on))
                return false;
            style->truncated = v;
        } else if (!strcmp(name, "variable_names")) {
            if (!variable_names(p, items[i], names))
                return false;
            style->names = names;
        } else if (!strcmp(name, "portray_goal"))
            *hook = true;
    }
    if (!braces)
        style->plain_braces = style->ignore_ops;
    return true;
}
/* Has the program defined portray/1? */
bool pl_portrays(Pl *p) {
    Pred *hook = pl_pred(p, intern(p, "portray"), 1, false);
    return hook && hook->all.count;
}
/* Write with the options of write_term/2. HOOK tells that they ask for a goal
 * and nothing was written. */
bool pl_write_with(Pl *p, PlText *out, Term *value, Term *opts, bool *hook) {
    Vars names = {0};
    PlStyle style = pl_flagged(p, (PlStyle){.priority = 1200, .unicode = true});
    if (!swi_write_options(p, opts, &style, &names, hook))
        return false;
    *hook = *hook || (style.portray && pl_portrays(p));
    return !*hook && pl_write(p, out, NULL, value, &style);
}
static bool output_term(Pl *p, Term *ref, Term *value, Term *opts, PlStyle style, Term *told) {
    Vars names = {0};
    bool hook = false;
    style = pl_flagged(p, style);
    if (pl_swi(p) && !swi_write_options(p, opts, &style, &names, &hook))
        return false;
    Stream *s = pl_select_stream(p, ref, false, 0);
    if (!s || (!pl_swi(p) && opts && !iso_write_options(p, opts, &style, &names)))
        return false;
    if (told)
        style.truncated = told;
    if (!style.portrayed && (hook || (style.portray && pl_portrays(p)))) {
        p->handed_on = s->at.column + 1;
        return false;
    }
    /* The plain operations bind nothing. */
    if (style.truncated && !told) {
        p->handed_on = s->at.column + 1;
        return false;
    }
    PlText text = {0};
    return finish_text(p, s, &text, pl_write(p, &text, s, value, &style));
}
/* The width of a term is the column its text ends in. */
static bool written_length(Pl *p, Term *value, Term *length, Term *opts) {
    PlStyle style = pl_flagged(p, (PlStyle){.priority = 1200, .unicode = true});
    Vars names = {0};
    bool hook;
    int64_t most = INT64_MAX;
    Term **items;
    size_t n;
    if (!swi_write_options(p, opts, &style, &names, &hook) || !options(p, opts, &items, &n))
        return false;
    for (size_t i = 0; i < n; i++) {
        Name name;
        Term *v = swi_option(p, items[i], &name);
        if (strcmp(name, "max_length"))
            continue;
        if (!small_integer(p, v))
            return false;
        most = pl_i64(v);
    }
    style.new_line = style.full_stop = false;
    PlText text = {0};
    PlPosition at = {0};
    bool ok = pl_write(p, &text, NULL, value, &style);
    pl_advance(&at, text.bytes, text.len);
    pl_drop(text.bytes);
    return ok && (int64_t)at.column <= most && unify(p, length, integer(p, (int64_t)at.column));
}
static bool formatted_output(Pl *p, Term *dest, Term *format, Term *values) {
    bool memory = dest && sink(dest);
    Stream *s = memory ? NULL : output_target(p, dest);
    if (!s && !memory)
        return false;
    while (has(values, ":", 2))
        values = arg(values, 1);
    PlText text = {0};
    bool ok = pl_format(p, &text, s ? s->at : (PlPosition){0}, s ? &s->locale : NULL, format, values,
                        &p->handed_on);
    if (s && !p->handed_on)
        return finish_text(p, s, &text, ok);
    ok = ok && deliver(p, dest, text.bytes, text.len);
    pl_drop(text.bytes);
    return ok;
}
static bool spaces(Pl *p, Term *ref, Term *count) {
    Term *n = variable(p);
    if (!pl_compute(p, n, count))
        return false;
    n = deref(n);
    if (pl_tag(n) == PL_BIGINT)
        return pl_error(p, "evaluation_error", "int_overflow", NULL);
    if (pl_tag(n) != INTEGER)
        return pl_type(p, "integer_expression", n);
    Stream *s = pl_select_stream(p, ref, false, 0);
    if (!s)
        return false;
    char blanks[64];
    memset(blanks, ' ', sizeof(blanks));
    for (int64_t left = pl_i64(n); left > 0; left -= sizeof(blanks))
        if (!put_bytes(p, s, blanks, left < 64 ? (size_t)left : 64))
            return false;
    return true;
}
/* How far a stream has come: lines and characters of a line, characters
 * and bytes in all. */
static bool stream_count(Pl *p, Term *ref, Name what, Term *count) {
    Stream *s = lookup(p, ref, "stream");
    if (!s)
        return false;
    bool input = !strcmp(s->mode, "read");
    uint64_t n = !strcmp(what, "line_count")        ? (input ? s->input.line : s->at.line + 1)
                 : !strcmp(what, "line_position")   ? (input ? s->input.column : s->at.column)
                 : !strcmp(what, "character_count") ? (input ? s->input.characters : s->at.characters)
                                                    : (input ? s->input.consumed : s->written);
    return unify(p, count, integer(p, (int64_t)n));
}

bool pl_io(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *x = pl_arity(t) ? arg(t, 0) : NULL, *y = pl_arity(t) > 1 ? arg(t, 1) : NULL;
    *found = true;
    if (pl_swi(p) && has(t, "open_string", 2))
        return open_string(p, x, y);
    if (pl_swi(p) && has(t, "read_string", 3))
        return read_string(p, x, y, arg(t, 2));
    if (pl_swi(p) && has(t, "read_string", 5))
        return read_field(p, t);
    if (pl_swi(p) && has(t, "peek_string", 3))
        return peek_string(p, x, y, arg(t, 2));
    if (pl_swi(p) && (has(t, "read_pending_codes", 3) || has(t, "read_pending_chars", 3)))
        return read_pending(p, t, has(t, "read_pending_codes", 3));
    if (pl_swi(p) && has(t, "fill_buffer", 1))
        return fill_buffer(p, x);
    if (pl_swi(p) && (has(t, "copy_stream_data", 2) || has(t, "copy_stream_data", 3)))
        return copy_data(p, t);
    if (pl_swi(p) && has(t, "open_null_stream", 1))
        return open_null_stream(p, x);
    if (pl_swi(p) && has(t, "set_end_of_stream", 1))
        return end_stream(p, x);
    if (pl_swi(p) && has(t, "prompt", 2)) {
        if (!unify(p, x, atom(p, p->prompt)))
            return false;
        y = deref(y);
        if (is_atom(y))
            p->prompt = pl_name(y);
        return is_atom(y) || pl_type(p, "atom", y);
    }
    if (pl_swi(p) && has(t, "prompt1", 1)) {
        if (pl_tag(x) == VARIABLE && p->next_prompt)
            return unify(p, x, atom(p, p->next_prompt));
        Name text = pl_text_of(p, x, 0, "string");
        if (text)
            p->next_prompt = intern(p, text);
        return text;
    }
    if (pl_swi(p) && has(t, "is_stream", 1))
        return lookup(p, x, NULL) != NULL;
    if (pl_swi(p) && (has(t, "line_count", 2) || has(t, "line_position", 2) ||
                      has(t, "character_count", 2) || has(t, "byte_count", 2)))
        return stream_count(p, x, pl_name(t), y);
    if (pl_swi(p) && (has(t, "tab", 1) || has(t, "tab", 2)))
        return spaces(p, y ? x : NULL, y ? y : x);
    if (pl_swi(p) && has(t, "set_stream", 2))
        return set_stream(p, x, y);
    if (pl_swi(p) && has(t, "seek", 4))
        return seek_stream(p, t);
    if (pl_swi(p) && has(t, "write_length", 3))
        return written_length(p, x, y, arg(t, 2));
    if (pl_swi(p) && has(t, "fast_term_serialized", 2))
        return pl_record(p, x, y, NULL, pl_tag(y) != VARIABLE);
    if (pl_swi(p) && (has(t, "fast_read", 2) || has(t, "fast_write", 2))) {
        bool read = has(t, "fast_read", 2);
        Stream *s = pl_select_stream(p, x, read, 1);
        if (!s || (read && !readable(p, s, x)))
            return false;
        if (read && pl_peek(&s->input, 0) == EOF) {
            if (ferror(s->file))
                return pl_error(p, "system_error", NULL, NULL);
            s->past = true;
            return unify(p, y, atom(p, "end_of_file"));
        }
        return pl_record(p, y, NULL, s, read);
    }
    if (pl_swi(p) && has(t, "term_to_atom", 2)) {
        if (pl_tag(y) != VARIABLE)
            return pl_read_term_text(p, y, x, variable(p));
        return formatted_output(p, unary(p, "atom", y), atom(p, "~q"), cons(p, x, nil(p)));
    }
    if (pl_swi(p) && has(t, "format", 1))
        return formatted_output(p, NULL, x, nil(p));
    if (pl_swi(p) && has(t, "format", 2))
        return formatted_output(p, NULL, x, y);
    if (pl_swi(p) && has(t, "format", 3))
        return formatted_output(p, x, y, arg(t, 2));
    if (has(t, "open", 3) || has(t, "open", 4))
        return open_file(p, t);
    if (has(t, "close", 1) || has(t, "close", 2))
        return close_file(p, t);
    if (has(t, "current_input", 1) || has(t, "current_output", 1)) {
        if (pl_tag(x) != VARIABLE && !stream_term(p, x))
            return pl_domain(p, "stream", x);
        return unify(p, x, handle(p, has(t, "current_input", 1) ? p->in : p->out));
    }
    if (has(t, "set_input", 1) || has(t, "set_output", 1)) {
        bool input = has(t, "set_input", 1);
        Stream *s = pl_select_stream(p, x, input, -1);
        if (!s)
            return false;
        if (input)
            p->in = s;
        else
            p->out = s;
        return true;
    }
    if (has(t, "stream_property", 2))
        return properties(p, g, x, y);
    if (has(t, "set_stream_position", 2))
        return set_position(p, x, y);
    if (has(t, "at_end_of_stream", 0) || has(t, "at_end_of_stream", 1)) {
        /* ISO 8.11.8.5 tests the property of any open stream. */
        Stream *s = x && p->strict ? lookup(p, x, "stream_or_alias")
                                   : pl_select_stream(p, x, true, -1);
        return s && at_end(s);
    }
    if (has(t, "flush_output", 0) || has(t, "flush_output", 1)) {
        Stream *s = pl_select_stream(p, x, false, -1);
        return s && (!fflush(s->file) || pl_error(p, "system_error", NULL, NULL));
    }
    if (has(t, "nl", 0) || has(t, "nl", 1)) {
        Stream *s = pl_select_stream(p, x, false, 0);
        return s && put_bytes(p, s, "\n", 1);
    }
    if (pl_arity(t) == 1 || pl_arity(t) == 2) {
        if (!strcmp(pl_name(t), "read"))
            return input_term(p, y ? x : NULL, y ? y : x, NULL);
        static const struct {
            Name name;
            PlStyle style;
        } writers[] = {
            {"write", {.numbervars = true, .priority = 1200}},
            {"writeq", {.quoted = true, .numbervars = true, .priority = 1200}},
            {"print",
             {.quoted = true, .numbervars = true, .portray = true, .unicode = true, .priority = 1200}},
            {"writeln", {.numbervars = true, .new_line = true, .priority = 1200}}};
        if (!strcmp(pl_name(t), "write_canonical")) {
            PlStyle style = pl_canonical_style;
            style.ascii = style.letters = pl_swi(p);
            return output_term(p, y ? x : NULL, y ? y : x, NULL, style, NULL);
        }
        for (size_t i = 0; i < (pl_swi(p) ? 4 : 2); i++)
            if (!strcmp(pl_name(t), writers[i].name))
                return output_term(p, y ? x : NULL, y ? y : x, NULL, writers[i].style, NULL);
        if (!strncmp(pl_name(t), "peek_", 5) || !strncmp(pl_name(t), "put_", 4) ||
            !strncmp(pl_name(t), "get_", 4)) {
            Name suffix = strchr(pl_name(t), '_') + 1;
            if (!strcmp(suffix, "char") || !strcmp(suffix, "code") || !strcmp(suffix, "byte"))
                return character_io(p, t, !strncmp(pl_name(t), "put", 3),
                                    !strncmp(pl_name(t), "peek", 4), !strcmp(suffix, "byte"),
                                    !strcmp(suffix, "code"));
        }
    }
    if (pl_arity(t) == 2 || pl_arity(t) == 3) {
        Term *stream = pl_arity(t) == 3 ? x : NULL, *v = stream ? y : x,
             *o = stream ? arg(t, 2) : y;
        if (!strcmp(pl_name(t), "read_term"))
            return input_term(p, stream, v, o);
        if (!strcmp(pl_name(t), "write_term"))
            return output_term(p, stream, v, o, (PlStyle){.priority = 1200, .unicode = pl_swi(p)},
                               NULL);
    }
    if (pl_swi(p) && has(t, "$write_term", 4))
        return output_term(p, x, y, arg(t, 2), (PlStyle){.priority = 1200, .unicode = true},
                           arg(t, 3));
    *found = false;
    return false;
}
