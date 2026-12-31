#define _GNU_SOURCE
#include "streams.h"
#include "pipe_output.h"
#include "../open_memstream_v1.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <sys/stat.h>
#include <unistd.h>

/* What a program has in place of a stream, or of a pair: one to read from and
 * one to write to. It can outlive them. */
typedef struct PlHandle {
    PlOpaque is;
    Stream *stream;           /* NULL when it is closed */
    struct PlHandle *ends[2]; /* of a pair */
} Handle;
static void handle_release(void *x) {
    Handle *h = x;
    if (!pl_opaque_let_go(h))
        return;
    for (unsigned i = 0; i < 2; i++)
        if (h->ends[i])
            handle_release(h->ends[i]);
    free(h);
}
static size_t handle_display(const void *x, char *out, size_t cap) {
    const Handle *h = x;
    if (!h->ends[0])
        return (size_t)snprintf(out, cap, "<stream>(0x%" PRIx64 ")", h->is.id);
    return (size_t)snprintf(out, cap, "<stream>(0x%" PRIx64 ",0x%" PRIx64 ")", h->ends[0]->is.id,
                            h->ends[1]->is.id);
}
static Atom *handle_inspect(const void *x, Arena *arena) {
    (void)x;
    return atom_symbol(arena, "PrologStream");
}
/* Two pairs of the same streams are the same. So a pair is known by its ends. */
static const PlOpaque *handle_end(const Handle *h, unsigned i) {
    return h->ends[0] ? &h->ends[i]->is : i ? NULL : &h->is;
}
static int handle_order(const void *x, const void *y) {
    int order = pl_opaque_order(handle_end(x, 0), handle_end(y, 0));
    const PlOpaque *a = handle_end(x, 1), *b = handle_end(y, 1);
    return order ? order : a && b ? pl_opaque_order(a, b) : !!a - !!b;
}
static bool handle_equal(const void *x, const void *y) {
    return !handle_order(x, y);
}
static uint64_t handle_hash(const void *x) {
    const PlOpaque *second = handle_end(x, 1);
    uint64_t first = pl_opaque_hash(handle_end(x, 0));
    return second ? first * UINT64_C(0xbf58476d1ce4e5b9) + pl_opaque_hash(second) : first;
}
static size_t handle_bytes(const void *x) {
    (void)x;
    return sizeof(Handle);
}
static const CettaStructuralClass handle_type = {"PrologStream",
                                                 pl_opaque_retain,
                                                 handle_release,
                                                 handle_equal,
                                                 handle_order,
                                                 handle_hash,
                                                 handle_display,
                                                 handle_inspect,
                                                 handle_bytes};
bool pl_is_stream(const Atom *a) {
    return atom_is_structural(a) && cetta_structural_class(a->ground.ptr) == &handle_type;
}
Atom *pl_stream_atom(Pl *p, Arena *arena, Stream *s) {
    (void)p;
    Atom *a = atom_structural(arena, s->handle);
    if (!a)
        pl_exhausted();
    return a;
}
Term *pl_stream_term(Pl *p, Stream *s) {
    return pl_owned_leaf(p, pl_stream_atom(p, p->heap, s));
}
Term *pl_stream_label(Pl *p, Stream *s) {
    for (size_t i = 0; i < p->n_aliases; i++)
        if (p->aliases[i].stream == s) {
            SymbolId name = p->aliases[i].name;
            return pl_swi(p) && name == p->lists.nil ? nil(p) : atom(p, pl_symbol_spelling(p, name));
        }
    return pl_stream_term(p, s);
}
int pl_descriptor(const Stream *s) {
    return s->file ? fileno(s->file) : -1;
}
bool pl_is_terminal(const Stream *s) {
    return s->tty ? *s->tty == 't' : isatty(pl_descriptor(s));
}

/* The streams of a terminal go on where the last one of them was. */
Stream *pl_placed(Stream *s) {
    Stream *group = s->group;
    if (group && group->last_used != s) {
        s->input.at = group->last_used->input.at;
        group->last_used = s;
    }
    return s;
}
/* S has a place of its own from now on, and the others keep theirs. */
static void leave_group(Pl *p, Stream *s) {
    Stream *group = pl_placed(s)->group, *first = NULL;
    s->group = NULL;
    for (Stream *t = group ? p->streams : NULL; t; t = t->next)
        if (t->group == group) {
            if (!first)
                (first = t)->last_used = t;
            t->group = first;
            t->input.at = s->input.at;
        }
}

/* One of the usual names can move to a stream of the program, and when that is
 * closed it goes back to that of the host. */
static const char *const usual_names[PL_USUAL] = {
    [PL_USER_INPUT] = "user_input", [PL_USER_OUTPUT] = "user_output", [PL_USER_ERROR] = "user_error"};
static int usual(Pl *p, SymbolId name) {
    int k = PL_USUAL;
    while (k-- && strcmp(symbol_bytes(p->symbols, name), usual_names[k]))
        ;
    return k;
}
static void follow(Pl *p, int k, Stream *s) {
    p->user[k] = s;
    if (k != PL_USER_ERROR)
        return;
    FILE *file = s->reads ? NULL : s->file ? s->file : s->input.copy ? s->input.copy->file : NULL;
    if (!file && !p->nowhere)
        p->nowhere = fopen("/dev/null", "we");
    p->err = file ? file : p->nowhere ? p->nowhere : p->usual[k]->file;
}
void pl_retain_ports(PlPorts *s) {
    if (s->in)
        pl_opaque_retain(s->in);
    if (s->out)
        pl_opaque_retain(s->out);
    for (unsigned i = 0; i < PL_USUAL; ++i)
        if (s->user[i])
            pl_opaque_retain(s->user[i]);
}
void pl_release_ports(PlPorts *s) {
    if (s->in)
        handle_release(s->in);
    if (s->out)
        handle_release(s->out);
    for (unsigned i = 0; i < PL_USUAL; ++i)
        if (s->user[i])
            handle_release(s->user[i]);
    *s = (PlPorts){0};
}

PlPorts pl_capture_ports(const Pl *p, bool standard) {
    PlPorts s = {0};
    for (unsigned k = 0; k < PL_USUAL; ++k)
        s.user[k] = p->user[k]->handle;
    s.in = standard ? s.user[PL_USER_INPUT] : p->in->handle;
    s.out = standard ? s.user[PL_USER_OUTPUT] : p->out->handle;
    pl_retain_ports(&s);
    return s;
}
static Stream *opened(Handle *h, Stream *fallback) {
    return h && h->stream ? h->stream : fallback;
}

void pl_exchange_ports(Pl *p, PlPorts *s, bool save) {
    PlPorts current = save ? pl_capture_ports(p, false) : (PlPorts){0};
    for (int k = 0; k < PL_USUAL; ++k) {
        Stream *next = opened(s->user[k], p->usual[k]);
        if (next != p->user[k]) {
            for (size_t i = 0; i < p->n_aliases; ++i)
                if (usual(p, p->aliases[i].name) == k) {
                    p->aliases[i].stream = next;
                    break;
                }
            follow(p, k, next);
        }
    }
    p->in = opened(s->in, p->user[PL_USER_INPUT]);
    p->out = opened(s->out, p->user[PL_USER_OUTPUT]);
    pl_release_ports(s);
    *s = current;
}

static void forget_name(Pl *p, size_t i) {
    memmove(p->aliases + i, p->aliases + i + 1, (--p->n_aliases - i) * sizeof(*p->aliases));
}
/* A name moves from the stream that had it. */
static void name_stream(Pl *p, Stream *s, SymbolId name) {
    int k = usual(p, name);
    size_t i = 0;
    while (i < p->n_aliases && p->aliases[i].name != name)
        i++;
    if (k >= 0 && i < p->n_aliases)
        p->aliases[i].stream = s;
    else {
        if (i < p->n_aliases)
            forget_name(p, i);
        PUSH(p->aliases, p->n_aliases, p->alias_cap, ((PlAlias){name, s}));
    }
    if (k >= 0)
        follow(p, k, s);
}
/* What V says as a name. In SWI-Prolog the empty list can be one, too. */
static SymbolId name_of(Pl *p, const Atom *v) {
    return v->kind == ATOM_SYMBOL            ? atom_symbol_current_id(v)
           : cetta_term_is_nil(v, p->lists) ? p->lists.nil
                                             : SYMBOL_ID_NONE;
}
Atom *pl_name_atom(Pl *p, SymbolId name) {
    return pl_swi(p) && name == p->lists.nil ? pl_atom_list(p, NULL, 0, NULL)
                                             : atom_symbol_canonical(name);
}
/* Two names stand for whatever stream is current. */
static Stream **current(Pl *p, const Atom *v) {
    return !pl_swi(p)                         ? NULL
           : pl_has(v, "current_output", 0) ? &p->out
           : pl_has(v, "current_input", 0)  ? &p->in
                                             : NULL;
}
static const Handle *pair(const Atom *v) {
    const Handle *h = pl_is_stream(v) ? v->ground.ptr : NULL;
    return h && h->ends[0] ? h : NULL;
}
/* The stream that X stands for. Of a pair it is the end that can be read, or
 * the one that can be written. */
static Stream *find(Pl *p, Atom *x, bool reads, Name domain) {
    Atom *v = pl_value(p, x);
    SymbolId name = name_of(p, v);
    if (name != SYMBOL_ID_NONE) {
        for (size_t i = 0; i < p->n_aliases; i++)
            if (p->aliases[i].name == name)
                return pl_placed(p->aliases[i].stream);
        if (current(p, v))
            return pl_placed(*current(p, v));
    } else if (pl_is_stream(v)) {
        const Handle *h = pair(v) ? pair(v)->ends[!reads] : v->ground.ptr;
        if (h->is.space == pl_space_identity(p) && h->stream)
            return pl_placed(h->stream);
    } else {
        if (domain && v->kind == ATOM_VAR)
            pl_instantiation(p);
        else if (domain)
            pl_atom_domain(p, domain, x);
        return NULL;
    }
    if (domain)
        pl_atom_existence(p, "stream", x);
    return NULL;
}
Stream *pl_find_stream(Pl *p, Atom *x, Name domain) {
    return find(p, x, true, domain);
}
/* A place in a pair of streams does not tell in which of them it is. */
static bool ambiguous(Pl *p, Atom *x) {
    return pl_atom_type(p, "stream", x) || pl_because(p, "operation is ambiguous on a stream pair");
}
/* A flag says whether that is an error of the first argument, or a warning, after which
 * the end that is read is meant. True if the call is to go no further. */
static bool meets_pair(Pl *p, const PlCall *call) {
    Atom *x = call->args[0];
    if (!pair(pl_value(p, x)))
        return false;
    if (p->pairs_refused)
        return !ambiguous(p, x);
    return !call->goal->asked &&
           pl_run_before(p, call, pl_term(p, "print_message", pl_symbol_atom(p, "warning"),
                                          pl_term(p, "ambiguous_stream_pair", x)));
}
/* For implicit streams the strict profile uses the target names
 * from 7.10.2.5. Explicit aliases and handles stay as supplied. */
Atom *pl_stream_culprit(Pl *p, Atom *x, bool input) {
    if (x)
        return x;
    return p->strict ? pl_symbol_atom(p, input ? "current_input_stream" : "current_output_stream")
                     : pl_stream_atom(p, &p->scratch, input ? p->in : p->out);
}
bool pl_io_error(Pl *p, Atom *source, Name operation, int why) {
    if (p->error)
        return false;
    if (!pl_swi(p))
        return pl_error(p, "system_error", NULL, NULL);
    pl_fault(p, binary(p, why == ETIMEDOUT ? "timeout_error" : "io_error", atom(p, operation),
                       pl_fault_culprit(p, source)));
    return why != ETIMEDOUT &&
           pl_because(p, why == EILSEQ ? "Encoding cannot represent character" : strerror(why));
}
bool pl_stream_error(Pl *p, Stream *s, Name operation, int why) {
    if (why == ETIMEDOUT && pl_swi(p) && !p->error)
        return pl_fault(p, binary(p, "timeout_error", atom(p, operation), pl_stream_label(p, s)));
    return pl_io_error(p, pl_stream_atom(p, &p->scratch, s), operation, why);
}
/* In the SWI profile bytes are welcome where a character is one byte, and
 * characters on a binary stream, unless a flag asks for more or for less. */
static bool wrong_type(const Pl *p, const Stream *s, bool bytes) {
    if (s->binary == bytes || (pl_swi(p) && *p->type_check == 'f'))
        return false;
    return !pl_swi(p) || *p->type_check == 't' || (bytes && s->input.encoding != PL_LATIN_1);
}
Stream *pl_select_stream(Pl *p, Atom *x, bool input, int binary) {
    Stream *s = x ? find(p, x, input, "stream_or_alias") : pl_placed(input ? p->in : p->out);
    if (!s)
        return NULL;
    Name operation = input ? "input" : "output";
    if (input != s->reads) {
        pl_atom_permission(p, !pl_swi(p) ? operation : input ? "read" : "write", "stream",
                           pl_stream_culprit(p, x, input));
        if (pl_swi(p))
            pl_because(p, "requested stream has wrong mode");
        return NULL;
    }
    if (binary >= 0 && wrong_type(p, s, binary)) {
        pl_atom_permission(p, operation, s->binary ? "binary_stream" : "text_stream",
                           pl_stream_culprit(p, x, input));
        return NULL;
    }
    return s;
}
Stream *pl_output_stream(Pl *p, Atom *x) {
    const Atom *v = x ? pl_value(p, x) : NULL;
    if (v && v->kind != ATOM_VAR && name_of(p, v) == SYMBOL_ID_NONE && !pl_is_stream(v)) {
        pl_atom_type(p, "output", x);
        return NULL;
    }
    return pl_select_stream(p, x, false, 0);
}

static bool is_reset(const Stream *s) {
    return !strcmp(s->eof_action, "reset");
}
/* The input may go on where it has ended. */
static void go_on(Stream *s) {
    Input *in = &s->input;
    while (in->buffered && in->look[in->buffered - 1].code == EOF)
        in->buffered--;
    s->end = PL_GOES_ON;
    s->buffer.ended = false;
    s->buffer.failed = 0;
    if (s->file && !in->direct)
        clearerr(s->file);
}
/* A text has ended. What is typed next is no part of it. */
void pl_end_text(Stream *s) {
    if (is_reset(s))
        go_on(s);
}
bool pl_begin_reading(Pl *p, Stream *s, Atom *x, bool takes) {
    pl_note_start(p, &pl_placed(s)->input);
    if (s->end == PL_GOES_ON)
        return true;
    if (is_reset(s))
        go_on(s);
    if (strcmp(s->eof_action, "error") || (!takes && s->end == PL_AT_END))
        return true;
    s->end = PL_PAST_END;
    return pl_atom_permission(p, "input", "past_end_of_stream", pl_stream_culprit(p, x, true));
}
/* In SWI-Prolog the first read that finds nothing is at the end, and the next
 * one past it. With ISO the first one is already past it. */
bool pl_end_reading(Pl *p, Stream *s, bool takes) {
    int why = s->buffer.failed;
    if (why == EINTR) {
        if (s->buffer.heeding && (p->run.worker || p->workers))
            p->run.interrupted_input = s;
        pl_give_back(&s->input);
        go_on(s);
        p->run.interrupted = true;
        return false;
    }
    if (why || (pl_swi(p) && is_reset(s)))
        go_on(s);
    else if (takes)
        s->end = !pl_swi(p) || s->end != PL_GOES_ON ? PL_PAST_END : PL_AT_END;
    return !why || pl_stream_error(p, s, "read", why);
}

/* The byte where a program reads or writes next. */
static int64_t tell(Stream *s) {
    Input *in = &s->input;
    if (!s->file || !(s->unplaced || s->group))
        return (int64_t)in->at.bytes;
    if (!s->reads)
        return ftello(s->file);
    pl_reread(in, in->encoding, in->newline);
    off_t at = in->direct ? lseek(fileno(s->file), 0, SEEK_CUR) : ftello(s->file);
    return at - (int64_t)(s->buffer.held - in->taken);
}
/* Go on at the byte AT, if the stream can. Output that goes nowhere can. */
static bool place(Stream *s, int64_t at) {
    Input *in = &s->input;
    PlBuffer *b = &s->buffer;
    off_t to = (off_t)at;
    if (to != at || (s->file && !s->reposition))
        return false;
    if (!s->file && s->reads && (uint64_t)at > b->room)
        return false;
    if (s->file && (in->direct ? lseek(fileno(s->file), to, SEEK_SET) < 0
                               : fseeko(s->file, to, SEEK_SET) != 0))
        return false;
    b->held = in->taken = s->file || !s->reads ? 0 : (size_t)at;
    in->buffered = in->part = 0;
    in->at.bytes = (uint64_t)at;
    go_on(s);
    return true;
}
static bool not_placed(Pl *p, Atom *x) {
    return pl_atom_permission(p, "reposition", "stream", x);
}

/* What a new stream needs is there before its file is opened: its record, room
 * for a name, and its handle. Nothing can stop it then. */
static void reserve(Pl *p) {
    if (!p->free_streams)
        p->free_streams = pl_alloc(&p->db, sizeof(Stream));
    if (p->n_aliases == p->alias_cap)
        p->aliases = pl_grow(p->aliases, &p->alias_cap, sizeof(*p->aliases), false);
}
static Atom *new_handle(Pl *p, Arena *arena) {
    return pl_opaque_atom(p, arena, &handle_type, sizeof(Handle), p->stream_id + 1);
}
/* From now on programs find the stream. */
static void appear(Pl *p, const Atom *handle, Stream *s) {
    Handle *h = handle->ground.ptr;
    pl_opaque_retain(h);
    h->stream = s;
    s->handle = h;
    s->id = p->stream_id = h->is.id;
    if (s->file && !s->reads && pl_swi(p)) {
        struct stat st;
        if (!fstat(fileno(s->file), &st) && S_ISFIFO(st.st_mode))
            s->pipe_writer = p;
    }
    s->input.file = s->file;
    s->input.origin = s->path;
    s->input.at.line = 1;
    s->input.buffer = &s->buffer;
    s->next = p->streams;
    p->streams = s;
}
/* Its names are free again, and its handle stands for nothing. */
static void vanish(Pl *p, Stream *s) {
    leave_group(p, s);
    for (Stream *t = p->streams; t; t = t->next)
        if (t->input.copy == s)
            t->input.copy = NULL;
    if (p->protocol == s)
        p->protocol = NULL;
    for (size_t i = p->n_aliases; i--;) {
        PlAlias *a = &p->aliases[i];
        int k = a->stream == s ? usual(p, a->name) : -1;
        if (k >= 0)
            follow(p, k, a->stream = p->usual[k]);
        else if (a->stream == s)
            forget_name(p, i);
    }
    if (p->in == s)
        p->in = p->user[PL_USER_INPUT];
    if (p->out == s)
        p->out = p->user[PL_USER_OUTPUT];
    Stream **link = &p->streams;
    while (*link != s)
        link = &(*link)->next;
    *link = s->next;
    s->handle->stream = NULL;
    handle_release(s->handle);
    s->handle = NULL;
}
static Stream *publish(Pl *p, const Atom *handle, Stream value) {
    Stream *s = p->free_streams;
    p->free_streams = s->next;
    *s = value;
    if (s->reads && !s->unicode_atoms)
        s->unicode_atoms = p->unicode_atoms;
    if (pl_swi(p) && !s->standard && !s->locale.point)
        s->locale = *pl_locale(p);
    appear(p, handle, s);
    p->opening = NULL;
    return s;
}
static int close_file(Stream *s) {
    if (s->pipe_writer && !s->pipe_writer->exclusive_writer)
        return cetta_pipe_output(s->file, CETTA_PIPE_CLOSE, NULL, 0);
    errno = 0;
    return !s->file || !fclose(s->file) ? 0 : errno ? errno : EIO;
}
int pl_close_stream(Pl *p, Stream *s) {
    if (p->io_waits && s->file)
        pl_io_closed(p, fileno(s->file));
    vanish(p, s);
    int why = close_file(s);
    free(s->buffer.bytes);
    *s = (Stream){.next = p->free_streams};
    p->free_streams = s;
    return why;
}
void pl_free_streams(Pl *p) {
    pl_lay_keys_aside(p);
    for (Stream *s = p->streams; s; s = s->next) {
        s->handle->stream = NULL;
        handle_release(s->handle);
        free(s->buffer.bytes);
        if (s->file && !s->standard)
            close_file(s);
    }
    p->streams = NULL;
    free(p->aliases);
    if (p->nowhere)
        fclose(p->nowhere);
}

/* The atom V, as it is spelled, or NULL with an error. */
Name pl_word(Pl *p, Atom *v) {
    SymbolId name = name_of(p, v);
    if (name != SYMBOL_ID_NONE)
        return pl_symbol_spelling(p, name);
    pl_atom_type(p, "atom", v);
    return NULL;
}
static Name one_of(Pl *p, Atom *v, Name domain, const char *values) {
    Name w = pl_word(p, v);
    if (!w || pl_one_of(values, w))
        return w;
    pl_atom_domain(p, domain, v);
    return NULL;
}
static const struct {
    Name name, shown;
    PlEncoding encoding;
} encodings[] = {{"utf8", "utf8", PL_UTF_8},
                 {"UTF-8", "utf8", PL_UTF_8},
                 {"text", "text", PL_UTF_8},
                 {"octet", "octet", PL_LATIN_1},
                 {"iso_latin_1", "iso_latin_1", PL_LATIN_1},
                 {"ISO-8859-1", "iso_latin_1", PL_LATIN_1},
                 {"ascii", "ascii", PL_ASCII},
                 {"utf16be", "utf16be", PL_UTF_16BE},
                 {"UTF-16BE", "utf16be", PL_UTF_16BE},
                 {"unicode_be", "utf16be", PL_UTF_16BE},
                 {"utf16le", "utf16le", PL_UTF_16LE},
                 {"UTF-16LE", "utf16le", PL_UTF_16LE},
                 {"unicode_le", "utf16le", PL_UTF_16LE},
                 {"wchar_t", "wchar_t", PL_WIDE}};
bool pl_stream_encoding(Pl *p, Stream *s, Atom *v) {
    Name w = pl_word(p, v);
    for (size_t i = 0; w && i < sizeof(encodings) / sizeof(*encodings); i++)
        if (!strcmp(w, encodings[i].name)) {
            s->encoding = encodings[i].shown;
            pl_reread(&s->input, encodings[i].encoding, s->input.newline);
            return true;
        }
    return w && pl_atom_domain(p, "encoding", v);
}
static bool set_newline(Pl *p, Stream *s, Atom *v) {
    Name w = one_of(p, v, "newline", s->reads ? "posix dos detect" : "posix dos");
    if (w)
        pl_reread(&s->input, s->input.encoding,
                  *w == 'p' ? PL_POSIX : !strcmp(w, "dos") ? PL_DOS : PL_DETECT);
    return w;
}
/* Each byte of a binary stream is a character. */
static void of_bytes(Stream *s) {
    s->binary = true;
    s->encoding = "octet";
    pl_reread(&s->input, PL_LATIN_1, PL_POSIX);
}
/* A file can start with a mark that tells its encoding. */
static const struct {
    const char *bytes;
    unsigned count;
    Name encoding;
    PlEncoding known;
} marks[] = {{"\xef\xbb\xbf", 3, "utf8", PL_UTF_8},
             {"\xfe\xff", 2, "utf16be", PL_UTF_16BE},
             {"\xff\xfe", 2, "utf16le", PL_UTF_16LE}};
static bool can_have_mark(const Stream *s) {
    PlEncoding e = s->input.encoding;
    return !s->binary && (e == PL_UTF_8 || e == PL_UTF_16BE || e == PL_UTF_16LE);
}
static void find_mark(Stream *s) {
    Input *in = &s->input;
    PlBuffer *b = in->buffer = &s->buffer;
    in->file = s->file;
    while (b->held < 3 && pl_refill(in))
        ;
    for (unsigned i = 0; i < sizeof(marks) / sizeof(*marks); i++)
        if (b->held >= marks[i].count && !memcmp(b->bytes, marks[i].bytes, marks[i].count)) {
            s->bom = true;
            s->encoding = marks[i].encoding;
            pl_reread(in, marks[i].known, in->newline);
            in->taken = in->at.bytes = marks[i].count;
            return;
        }
}
static void write_mark(Stream *s) {
    pl_transmit(s, marks[0].bytes, marks[0].count);
    s->input.at.column = 0;
    s->bom = true;
}
static bool is_regular(int fd) {
    struct stat status;
    return fd >= 0 && !fstat(fd, &status) && S_ISREG(status.st_mode);
}

/* The host's streams are read and written with stdio, as the host itself does. */
Stream *pl_standard_stream(Pl *p, FILE *file, Name alias, Name mode) {
    bool swi = pl_swi(p), reads = *mode == 'r';
    reserve(p);
    SymbolId name = pl_name_symbol(p, intern(p, alias));
    Stream *s = publish(p, new_handle(p, &p->scratch),
                        (Stream){.file = file,
                                 .mode = swi && !reads ? "write" : mode,
                                 .eof_action = swi && !reads ? "eof_code" : "reset",
                                 .encoding = "utf8",
                                 .reads = reads,
                                 .standard = true,
                                 .remains = true,
                                 .reposition = swi && is_regular(fileno(file)),
                                 .lacking = swi && !reads ? "unicode" : NULL,
                                 .buffer = {.block = PL_BLOCK, .line_ended = true,
                                            .terminal = reads ? p : NULL}});
    p->usual[usual(p, name)] = s;
    name_stream(p, s, name);
    if (swi) {
        /* What is typed appears between what is written. */
        s->input.at.line = 0;
        s->group = p->usual[PL_USER_INPUT];
        s->group->last_used = s;
    }
    return s;
}
/* While a program is loaded, its file is a stream like any other. */
Stream *pl_source_stream(Pl *p, FILE *file, Name text, Name path) {
    p->opening = file;
    pl_locale(p);
    reserve(p);
    Atom *handle = new_handle(p, &p->scratch);
    Stream s = {.file = file, .path = path, .mode = "read", .eof_action = "eof_code",
                .encoding = "utf8", .reads = true, .reposition = !file || is_regular(fileno(file)),
                .input.direct = true, .buffer.block = PL_BLOCK};
    if (!file) {
        size_t n = s.buffer.room = strlen(text);
        if (!(s.buffer.bytes = malloc(n + 1)))
            pl_exhausted();
        memcpy(s.buffer.bytes, text, n);
    } else if (s.reposition)
        find_mark(&s);
    return publish(p, handle, s);
}
bool pl_whole_options(Pl *p, Atom *list) {
    PlListWalk walk = pl_walk_list(list);
    PlListPart part;
    Atom *item;
    bool open = false;
    while ((part = pl_next_item(p, &walk, &item)) == PL_ITEM)
        open |= pl_is_open(p, item);
    if (part == PL_NO_LIST)
        return pl_atom_type(p, "list", list);
    return (part == PL_LIST_END && !open) || pl_instantiation(p);
}
static bool uninstantiation(Pl *p, Atom *x) {
    return pl_uninstantiation(p, pl_fault_culprit(p, x));
}
/* What open/3,4 is asked for. */
typedef struct {
    Stream stream;
    Atom *alias, *placed; /* the options that give a name, or ask for positions */
    Atom *named;
    int mark;     /* whether to look for a byte order mark or to write one, -1 if not said */
    short lock;   /* F_RDLCK, F_WRLCK, or F_UNLCK for none */
    bool hurries; /* and does not wait for the lock */
    bool command;
    mode_t rights;
} Opening;
static bool iso_open_options(Pl *p, Atom *list, Opening *o) {
    enum { ALIAS, TYPE, REPOSITION, END, KNOWN };
    static const struct {
        Name name, values;
    } known[] = {{"alias", NULL}, {"type", "text binary"}, {"reposition", "true false"},
                 {"eof_action", "error eof_code reset"}};
    PlListWalk walk = pl_walk_list(list);
    Atom *option;
    if (!pl_whole_options(p, list))
        return false;
    while (pl_next_item(p, &walk, &option) == PL_ITEM) {
        Atom *t = pl_value(p, option), *v = NULL;
        unsigned k = 0;
        while (k < KNOWN && !pl_has(t, known[k].name, 1))
            k++;
        if (k < KNOWN && (v = pl_part(p, t, 0))->kind == ATOM_VAR)
            return pl_instantiation(p);
        Name w = v && v->kind == ATOM_SYMBOL ? pl_symbol_spelling(p, atom_symbol_current_id(v)) : NULL;
        if (!w || (known[k].values && !pl_one_of(known[k].values, w)))
            return pl_atom_domain(p, "stream_option", option);
        switch (k) {
        case ALIAS: o->alias = option, o->named = v; break;
        case TYPE: o->stream.binary = *w == 'b'; break;
        case REPOSITION:
            o->stream.reposition = *w == 't';
            o->placed = *w == 't' ? option : NULL;
            break;
        case END: o->stream.eof_action = w; break;
        }
    }
    return true;
}
/* create(List) says what may be done with a file that this makes. */
static bool read_rights(Pl *p, Atom *list, mode_t *rights) {
    static const struct {
        Name name;
        mode_t mode;
    } known[] = {{"read", 0444}, {"write", 0666}, {"execute", 0111}, {"default", 0666}, {"all", 0777}};
    PlListWalk walk = pl_walk_list(list);
    PlListPart part;
    Atom *item;
    *rights = 0;
    while ((part = pl_next_item(p, &walk, &item)) == PL_ITEM)
        for (size_t i = 0; i < sizeof(known) / sizeof(*known); i++)
            if (pl_has(pl_value(p, item), known[i].name, 0))
                *rights |= known[i].mode;
    return part == PL_LIST_END || pl_atom_type(p, "list", part == PL_LIST_OPEN ? walk.rest : list);
}
static bool swi_open_options(Pl *p, Atom *list, Opening *o) {
    enum { ALIAS, TYPE, ENCODING, END, NEWLINE, BUFFER, LOCK, WAIT, MARK, ABORT, LOCALE, CREATE,
           REPOSITION, ATOM_POLICY, KNOWN };
    static const char *const names[KNOWN] = {
        [ALIAS] = "alias", [TYPE] = "type", [ENCODING] = "encoding", [END] = "eof_action",
        [NEWLINE] = "newline", [BUFFER] = "buffer", [LOCK] = "lock", [WAIT] = "wait",
        [MARK] = "bom", [ABORT] = "close_on_abort", [LOCALE] = "locale", [CREATE] = "create",
        [REPOSITION] = "reposition", [ATOM_POLICY] = "unicode_atoms"};
    Stream *s = &o->stream;
    PlListWalk walk = pl_walk_list(list);
    Atom *option, *encoding = NULL;
    Name name, w;
    for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));) {
        bool ok = true, on = true;
        unsigned k = 0;
        while (k < KNOWN && strcmp(name, names[k]))
            k++;
        switch (k) {
        case ALIAS:
            ok = pl_word(p, v);
            o->named = v;
            o->alias = ok ? pl_term(p, "alias", v) : NULL;
            break;
        case TYPE:
            w = pl_word(p, v);
            ok = w && (pl_one_of("text binary", w) ||
                       pl_atom_domain(p, "stream_option", pl_term(p, "type", v)));
            s->binary = ok && *w == 'b';
            break;
        case ENCODING:
            ok = pl_stream_encoding(p, s, v);
            encoding = v;
            break;
        case END:
            /* At an output this makes no difference. */
            w = s->reads ? one_of(p, v, name, "error eof_code reset") : pl_word(p, v);
            if (w && s->reads)
                s->eof_action = w;
            ok = w;
            break;
        case NEWLINE: ok = set_newline(p, s, v); break;
        case ATOM_POLICY:
            w = one_of(p, v, name, "accept reject error nfc");
            ok = w && pl_unicode_policy(p, w);
            if (ok)
                s->unicode_atoms = w;
            break;
        case BUFFER:
            /* An input is read by blocks of its own, whatever this says. */
            w = s->reads ? pl_word(p, v) : one_of(p, v, name, "full line false");
            if (w && !s->reads)
                s->buffering = w;
            ok = w;
            break;
        case LOCK:
            w = one_of(p, v, name, "none read shared write exclusive");
            ok = w;
            if (w)
                o->lock = *w == 'n' ? F_UNLCK : *w == 'r' || *w == 's' ? F_RDLCK : F_WRLCK;
            break;
        case WAIT:
            ok = pl_switch(p, v, &on);
            o->hurries = !on;
            break;
        case MARK:
            ok = pl_switch(p, v, &on);
            o->mark = on;
            break;
        case ABORT:
            ok = pl_switch(p, v, &on);
            s->remains = !on;
            break;
        case LOCALE: ok = pl_read_locale(p, v, &s->locale); break;
        case CREATE: ok = read_rights(p, v, &o->rights); break;
        case REPOSITION: ok = pl_switch(p, v, &on); break;
        }
        if (!ok)
            return false;
    }
    if (p->error || !s->binary)
        return !p->error;
    if (encoding && strcmp(s->encoding, "octet"))
        return pl_atom_domain(p, "encoding", encoding) ||
               pl_because(p, "type(binary) implies encoding(octet)");
    of_bytes(s);
    return true;
}
/* These read the arguments in the order in which each language looks at them.
 * The result is the path, in the scratch space. */
static Name iso_arguments(Pl *p, const PlCall *call, Opening *o) {
    Atom *path = pl_value(p, call->args[0]), *mode = pl_value(p, call->args[1]);
    if (path->kind == ATOM_VAR || mode->kind == ATOM_VAR) {
        pl_instantiation(p);
        return NULL;
    }
    Name file = path->kind == ATOM_SYMBOL ? pl_system_text(p, path, 0, NULL) : NULL;
    if (!file) {
        pl_atom_domain(p, "source_sink", call->args[0]);
        return NULL;
    }
    if (!pl_word(p, mode) || (!pl_is_open(p, call->args[2]) && !uninstantiation(p, call->args[2])))
        return NULL;
    o->stream.mode = one_of(p, mode, "io_mode", "read write append");
    if (!o->stream.mode ||
        (call->signature->arity == 4 && !iso_open_options(p, call->args[3], o)))
        return NULL;
    if (o->stream.binary)
        of_bytes(&o->stream);
    return file;
}
static Name swi_arguments(Pl *p, const PlCall *call, Opening *o) {
    if (call->signature->arity == 4 && !swi_open_options(p, call->args[3], o))
        return NULL;
    o->stream.mode = one_of(p, pl_value(p, call->args[1]), "io_mode", "read write append update");
    if (!o->stream.mode)
        return NULL;
    if (o->alias && pl_find_stream(p, o->named, NULL)) {
        pl_atom_permission(p, "open", "source_sink", o->alias);
        return NULL;
    }
    pl_locale(p);
    Atom *source = pl_value(p, call->args[0]);
    if (pl_has(source, "pipe", 1)) {
        o->command = true;
        if (*o->stream.mode != 'r' && *o->stream.mode != 'w') {
            pl_atom_existence(p, "source_sink", source);
            return NULL;
        }
        return pl_system_text(p, pl_part(p, source, 0), PL_TEXT_LIST, "atom");
    }
    return pl_system_text(p, call->args[0], PL_TEXT_LIST, "string");
}
/* The file is not to be opened after all, for the reason that errno has. */
static void withdraw(Pl *p) {
    int why = errno;
    if (p->opening)
        fclose(p->opening);
    p->opening = NULL;
    errno = why;
}
static bool refused(Pl *p, Atom *path) {
    withdraw(p);
    if (pl_swi(p))
        return pl_refused(p, "open", "source_sink", path);
    if (errno == ENOENT)
        return pl_atom_existence(p, "source_sink", path);
    if (errno == EMFILE || errno == ENFILE)
        return pl_error(p, "resource_error", "open_streams", NULL);
    return pl_atom_permission(p, "open", "source_sink", path);
}
static bool take_lock(Pl *p, const Opening *o, int fd, Atom *path) {
    struct flock lock = {.l_type = o->lock, .l_whence = SEEK_SET};
    int result;
    do
        result = fcntl(fd, o->hurries ? F_SETLK : F_SETLKW, &lock);
    while (result < 0 && errno == EINTR);
    /* Only the one that has the lock may cut off what was there. */
    if (!result && (*o->stream.mode != 'w' || !ftruncate(fd, 0)))
        return true;
    withdraw(p);
    int why = errno;
    if (why == EAGAIN || why == EACCES)
        pl_atom_permission(p, "lock", "source_sink", path);
    else
        pl_atom_existence(p, "source_sink", path);
    return pl_because(p, strerror(why));
}
static Name buffering(const Stream *s) {
    return s->buffering                                ? s->buffering
           : s->file && s->standard && s->file == stderr ? "false"
           : s->standard                              ? "line"
                                                       : "full";
}
void pl_set_buffering(const Stream *s) {
    Name how = buffering(s);
    if (s->file && !s->reads)
        setvbuf(s->file, NULL, !strcmp(how, "full") ? _IOFBF : *how == 'l' ? _IOLBF : _IONBF, 0);
}
/* Open the file. Everything else that the system can refuse is asked here. */
static bool open_file(Pl *p, Opening *o, Name file, Atom *path) {
    Stream *s = &o->stream;
    bool swi = pl_swi(p), append = *s->mode == 'a', write = *s->mode == 'w';
    if (o->command) {
        if (!pl_command_pipe(p, file, path, s))
            return false;
        s->reposition = false;
        s->input.direct = s->reads;
        if (s->buffering)
            pl_set_buffering(s);
        if (write && o->mark == 1 && can_have_mark(s))
            write_mark(s);
        return true;
    }
    int flags = O_CLOEXEC | (s->reads ? O_RDONLY : O_WRONLY | O_CREAT), fd;
    if (write && o->lock == F_UNLCK)
        flags |= O_TRUNC;
    /* With ISO a new position holds for the output that follows. */
    if (append && swi)
        flags |= O_APPEND;
    do
        fd = open(file, flags, o->rights);
    while (fd < 0 && errno == EINTR);
    if (fd < 0)
        return refused(p, path);
    if (!(s->file = fdopen(fd, s->reads ? "rb" : "wb"))) {
        close(fd);
        pl_exhausted();
    }
    p->opening = s->file;
    struct stat status;
    if (!swi && !fstat(fd, &status) && S_ISDIR(status.st_mode)) {
        errno = EISDIR;
        return refused(p, path);
    }
    if (o->lock != F_UNLCK && !take_lock(p, o, fd, path))
        return false;
    if (swi)
        s->reposition = is_regular(fd);
    else {
        off_t at = lseek(fd, 0, append ? SEEK_END : SEEK_CUR);
        if (at < 0 && o->placed) {
            withdraw(p);
            return pl_atom_permission(p, "open", "source_sink", o->placed);
        }
        s->reposition &= at >= 0;
        s->input.at.bytes = at > 0 ? (uint64_t)at : 0;
    }
    s->input.direct = s->reads;
    if (s->buffering)
        pl_set_buffering(s);
    if (!swi || !can_have_mark(s))
        return true;
    if (s->reads ? o->mark && s->reposition : o->mark == 1 && write)
        s->reads ? find_mark(s) : write_mark(s);
    return true;
}
bool pl_open_file(Pl *p, const PlCall *call) {
    bool swi = pl_swi(p);
    Opening o = {.stream = {.eof_action = swi ? "eof_code" : "error", .encoding = "utf8",
                            .reads = pl_has(pl_value(p, call->args[1]), "read", 0),
                            .reposition = true, .buffer.block = PL_BLOCK},
                 .mark = -1, .lock = F_UNLCK, .rights = 0666};
    Name file = swi ? swi_arguments(p, call, &o) : iso_arguments(p, call, &o);
    if (!file)
        return false;
    if (!o.command && pl_route_iri(p, call, file))
        return true;
    if (!swi && o.alias && pl_find_stream(p, o.named, NULL))
        return pl_atom_permission(p, "open", "source_sink", o.alias);
    o.stream.path = o.command ? NULL : intern(p, file);
    reserve(p);
    /* SWI-Prolog answers with the name of a stream that has one. */
    Atom *handle = new_handle(p, &p->run.scan->terms), *answer = swi && o.named ? o.named : handle;
    if (answer == handle && !pl_is_open(p, call->args[2]))
        return uninstantiation(p, call->args[2]);
    if (!meet(p, call->args[2], answer) || !open_file(p, &o, file, call->args[0]))
        return false;
    Stream *s = publish(p, handle, o.stream);
    if (o.named)
        name_stream(p, s, name_of(p, o.named));
    return true;
}
/* The stream owns its text, across backtracking and collections. */
static bool open_string(Pl *p, const PlCall *call) {
    CettaText text;
    if (!pl_argument_text(p, call->args[0], PL_TEXT_LIST, "string", &text))
        return false;
    if (!pl_is_open(p, call->args[1]))
        return uninstantiation(p, call->args[1]);
    pl_locale(p);
    reserve(p);
    Atom *handle = new_handle(p, &p->run.scan->terms);
    if (!meet(p, call->args[1], handle))
        return false;
    char *bytes = malloc(text.len + 1);
    if (!bytes)
        pl_exhausted();
    /* Characters of one byte are kept as such, so that positions count them. */
    size_t n = 0;
    bool narrow = !call->signature->variant, plain = true;
    for (size_t i = 0; narrow && i < text.len; n++) {
        uint32_t c = (unsigned char)text.bytes[i], width = 1;
        if (c >= 0x80) {
            plain = false;
            narrow = c < 0xc4;
            c = (c & 3) << 6 | (text.bytes[i + 1] & 0x3f);
            width = 2;
        }
        bytes[n] = (char)c;
        i += width;
    }
    if (!narrow)
        memcpy(bytes, text.bytes, n = text.len);
    Stream s = {.mode = "read", .eof_action = "eof_code", .reads = true, .reposition = true,
                .encoding = narrow ? "iso_latin_1" : "utf8",
                .buffer = {.bytes = bytes, .room = n, .block = PL_BLOCK}};
    if (narrow && !plain)
        pl_reread(&s.input, PL_LATIN_1, PL_POSIX);
    publish(p, handle, s);
    return true;
}
static bool open_null_stream(Pl *p, const PlCall *call) {
    if (!pl_is_open(p, call->args[0]))
        return uninstantiation(p, call->args[0]);
    pl_locale(p);
    reserve(p);
    Atom *handle = new_handle(p, &p->run.scan->terms);
    if (!meet(p, call->args[0], handle))
        return false;
    publish(p, handle, (Stream){.mode = "write", .eof_action = "eof_code", .encoding = "utf8",
                                .buffering = "false", .buffer.block = PL_BLOCK});
    return true;
}
/* Prepare both outputs before opening either descriptor. From pipe2
 * until publication nothing calls the allocator of the query. */
static bool open_pipe(Pl *p, const PlCall *call) {
    pl_locale(p);
    reserve(p);
    if (!p->free_streams->next)
        p->free_streams->next = pl_alloc(&p->db, sizeof(Stream));
    if (p->stream_id > UINT64_MAX - 2)
        pl_exhausted();
    Atom *handles[2];
    for (unsigned i = 0; i < 2; ++i) {
        if (!pl_is_open(p, call->args[i]))
            return uninstantiation(p, call->args[i]);
        handles[i] = pl_opaque_atom(p, &p->run.scan->terms, &handle_type,
                                    sizeof(Handle), p->stream_id + i + 1);
        if (!meet(p, call->args[i], handles[i]))
            return false;
    }
    int fd[2];
    if (pipe2(fd, O_CLOEXEC))
        return pl_error(p, "resource_error", "open_streams", NULL);
    FILE *in = fdopen(fd[0], "rb"), *out = in ? fdopen(fd[1], "wb") : NULL;
    if (!out) {
        if (in)
            fclose(in);
        else
            close(fd[0]);
        close(fd[1]);
        pl_exhausted();
    }
    publish(p, handles[0], (Stream){.file = in, .mode = "read", .reads = true, .input.direct = true,
                                   .eof_action = "eof_code", .encoding = "utf8", .buffer.block = PL_BLOCK});
    publish(p, handles[1], (Stream){.file = out, .mode = "write", .eof_action = "eof_code",
                                   .encoding = "utf8", .buffer.block = PL_BLOCK});
    return true;
}
static bool close_options(Pl *p, Atom *list, bool *force) {
    PlListWalk walk = pl_walk_list(list);
    Atom *option;
    if (pl_swi(p)) {
        Name name;
        for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));)
            if (!strcmp(name, "force") && !pl_switch(p, v, force))
                return false;
        return !p->error;
    }
    if (!pl_whole_options(p, list))
        return false;
    while (pl_next_item(p, &walk, &option) == PL_ITEM) {
        Atom *t = pl_value(p, option), *v = pl_has(t, "force", 1) ? pl_part(p, t, 0) : NULL;
        if (v && v->kind == ATOM_VAR)
            return pl_instantiation(p);
        if (!v || (!pl_has(v, "true", 0) && !pl_has(v, "false", 0)))
            return pl_atom_domain(p, "close_option", option);
        *force = pl_has(v, "true", 0);
    }
    return true;
}
static bool close_one(Pl *p, const PlCall *call, Stream *s, Atom *x, bool force) {
    /* A stream of the host only sends its text on. */
    if (s->standard)
        return s->reads || (force ? !s->file || !fflush(s->file) || true : pl_flush(p, s));
    uint64_t id = s->id;
    int why = pl_close_stream(p, s);
    if (p->processes)
        pl_pipe_closed(p, why && !force ? NULL : call, id);
    return !why || force || pl_io_error(p, x, "write", why);
}
bool pl_close_file(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *list = call->signature->arity == 2 ? call->args[1] : NULL;
    bool force = false, swi = pl_swi(p);
    if (swi && list && !close_options(p, list, &force))
        return false;
    const Handle *both = pair(pl_value(p, x));
    if (both) {
        bool good = true;
        for (unsigned end = 2; end--;) {
            Stream *s = find(p, x, !end, NULL);
            good &= !s || close_one(p, call, s, x, force);
        }
        return good;
    }
    /* One that is closed already can be closed by force. */
    bool closed = force && pl_is_stream(pl_value(p, x));
    Stream *s = pl_find_stream(p, x, closed ? NULL : "stream_or_alias");
    if (!s && !closed && swi && pl_is_stream(pl_value(p, x)))
        return pl_because(p, "already closed");
    if (!s)
        return closed;
    if (!swi && list && !close_options(p, list, &force))
        return false;
    return close_one(p, call, s, pl_stream_atom(p, &p->scratch, s), force);
}

/* Whether an input is at its end, as far as this can be told without waiting. */
static bool at_end(Stream *s) {
    const Input *in = &s->input;
    if (s->end == PL_PAST_END)
        return true;
    if (in->buffered)
        return in->look[0].code == EOF;
    int fd = pl_descriptor(s);
    /* A read on an idle terminal or an open, empty pipe could block.
     * On hangup, stdio can still contain unread bytes. */
    struct pollfd ready = {.fd = fd, .events = POLLIN};
    if (in->taken == s->buffer.held && fd >= 0 && !is_regular(fd) &&
        (poll(&ready, 1, 0) != 1 || !(ready.revents & (POLLIN | POLLHUP))))
        return false;
    return pl_peek(&s->input, 0) == EOF && !s->buffer.failed;
}
bool pl_at_end_of_stream(Pl *p, const PlCall *call) {
    Atom *x = call->signature->arity ? call->args[0] : NULL;
    /* ISO 8.11.8.5 tests the property of any open stream. */
    Stream *s = x && p->strict ? pl_find_stream(p, x, "stream_or_alias")
                               : pl_select_stream(p, x, true, -1);
    if (!s || !pl_swi(p))
        return s && s->reads && at_end(s);
    if (!pl_begin_reading(p, s, x, false) || pl_peek(&s->input, 0) != EOF)
        return false;
    bool goes_on = is_reset(s) || s->end != PL_GOES_ON;
    if (!pl_end_reading(p, s, false))
        return false;
    if (!goes_on)
        s->end = PL_AT_END;
    return true;
}

static Atom *truth(Pl *p, bool on) {
    return pl_symbol_atom(p, on ? "true" : "false");
}
static Atom *position(Pl *p, Stream *s) {
    const PlPosition *at = &pl_placed(s)->input.at;
    if (pl_swi(p)) {
        uint64_t n[4] = {at->characters, at->line, at->column, at->bytes};
        Atom *parts[4];
        for (unsigned i = 0; i < 4; i++)
            parts[i] = pl_integer_atom(p, (int64_t)n[i]);
        return pl_term_of(p, "$stream_position", parts, 4);
    }
    Atom *offset = pl_integer_atom(p, (int64_t)at->bytes);
    if (s->end == PL_PAST_END)
        offset = pl_term(p, "$past", offset);
    return pl_term(p, "$position", pl_integer_atom(p, (int64_t)s->id), offset);
}
enum { MODE, WAY, TYPE, END_ACTION, REPOSITION, END, FILE_NAME, ALIAS, POSITION, ISO_PROPERTIES,
       DESCRIPTOR = ISO_PROPERTIES, BUFFER, ENCODING, NEWLINE, MARK, TERMINAL, ERROR, ABORT, LOCALE,
       LACKING, WRITE_ERRORS, TIMEOUT, BUFFER_SIZE, WRONG_INPUT, UNICODE, LINKS, INHERITED,
       PROPERTIES };
static const Name properties[PROPERTIES] = {
    [MODE] = "mode", [WAY] = NULL, [TYPE] = "type", [END_ACTION] = "eof_action",
    [REPOSITION] = "reposition", [END] = "end_of_stream", [FILE_NAME] = "file_name",
    [ALIAS] = "alias", [POSITION] = "position", [DESCRIPTOR] = "file_no", [BUFFER] = "buffer",
    [ENCODING] = "encoding", [NEWLINE] = "newline", [MARK] = "bom", [TERMINAL] = "tty",
    [ERROR] = "error", [ABORT] = "close_on_abort", [LOCALE] = "locale",
    [LACKING] = "representation_errors", [WRITE_ERRORS] = "write_errors", [TIMEOUT] = "timeout",
    [BUFFER_SIZE] = "buffer_size", [WRONG_INPUT] = "encoding_errors", [UNICODE] = "unicode_atoms",
    [LINKS] = "nlink", [INHERITED] = "close_on_exec"};
/* What the stream has as this property, NULL for nothing. */
static Atom *property(Pl *p, Stream *s, unsigned k) {
    int fd = pl_descriptor(s);
    struct stat status;
    switch (k) {
    case MODE: return pl_symbol_atom(p, s->mode);
    case TYPE: return pl_symbol_atom(p, s->binary ? "binary" : "text");
    case END_ACTION: return pl_symbol_atom(p, s->eof_action);
    case REPOSITION: return truth(p, s->reposition);
    case END:
        if (pl_swi(p) && !s->reads)
            return NULL;
        return pl_symbol_atom(p, s->end == PL_PAST_END ? "past"
                                 : (pl_swi(p) ? s->end == PL_AT_END : s->reads && at_end(s)) ? "at"
                                                                                             : "not");
    case FILE_NAME: return s->path ? pl_symbol_atom(p, s->path) : NULL;
    case POSITION: return s->unplaced ? NULL : position(p, s);
    case DESCRIPTOR: return fd < 0 ? NULL : pl_integer_atom(p, fd);
    case BUFFER: return pl_symbol_atom(p, buffering(s));
    case ENCODING: return pl_symbol_atom(p, s->encoding);
    case NEWLINE: return pl_symbol_atom(p, s->input.newline == PL_DOS ? "dos" : "posix");
    case MARK: return s->bom ? truth(p, true) : NULL;
    case TERMINAL: return (s->tty ? *s->tty == 't' : isatty(fd)) ? truth(p, true) : NULL;
    case ERROR: return truth(p, false);
    case ABORT: return truth(p, !s->remains);
    case LOCALE: return pl_locale_atom(p, s->locale.point ? &s->locale : pl_locale(p));
    case LACKING: return pl_symbol_atom(p, s->lacking ? s->lacking : "error");
    case WRITE_ERRORS: return pl_symbol_atom(p, s->tolerant ? "ignore" : "error");
    case TIMEOUT:
        return s->buffer.limited ? pl_float_atom(p, s->buffer.patience)
                                 : pl_symbol_atom(p, "infinite");
    case BUFFER_SIZE:
        return strcmp(buffering(s), "false")
                   ? pl_integer_atom(p, s->buffer_size ? s->buffer_size : PL_BLOCK) : NULL;
    case WRONG_INPUT:
        return s->reads ? pl_symbol_atom(p, s->input.exact ? "error" : "warning") : NULL;
    case UNICODE: return pl_symbol_atom(p, s->unicode_atoms ? s->unicode_atoms : "accept");
    case LINKS:
        return fd >= 0 && !fstat(fd, &status) ? pl_integer_atom(p, (int64_t)status.st_nlink) : NULL;
    case INHERITED: return fd < 0 ? NULL : truth(p, fcntl(fd, F_GETFD) & FD_CLOEXEC);
    default: return NULL;
    }
}
bool pl_stream_property(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *given = pl_value(p, x), *wanted = pl_value(p, call->args[1]);
    bool all = given->kind == ATOM_VAR;
    if (!all && !pl_swi(p) && !pl_is_stream(given))
        return pl_atom_domain(p, "stream", x);
    unsigned first = 0, end = pl_swi(p) ? PROPERTIES : ISO_PROPERTIES;
    if (wanted->kind != ATOM_VAR) {
        while (first < end && !(first == WAY ? pl_has(wanted, "input", 0) || pl_has(wanted, "output", 0)
                                             : pl_has(wanted, properties[first], 1)))
            first++;
        if (first == end)
            return !pl_swi(p) && pl_atom_domain(p, "stream_property", call->args[1]);
        end = first + 1;
    }
    /* In the strict profile a previously issued handle is a valid
     * pattern, but a closed stream has no current properties. */
    Stream *s = all ? p->streams : pl_find_stream(p, x, p->strict ? NULL : "stream");
    if (!s)
        return false;
    /* A program can ask for a stream by the name of the current one. */
    Stream **now = first == ALIAS && end == first + 1 ? current(p, pl_part(p, wanted, 0)) : NULL;
    if (now)
        return (all || s == *now) && meet(p, x, all ? pl_stream_atom(p, &p->run.scan->terms, *now) : x);
    PlAnswers found = {0};
    for (; s; s = all ? s->next : NULL) {
        Atom *handle = all ? pl_stream_atom(p, &p->run.scan->terms, s) : NULL;
        for (unsigned k = first; k < end; k++)
            if (k == WAY)
                pl_answer(p, call, &found, handle, pl_symbol_atom(p, s->reads ? "input" : "output"),
                          NULL);
            else if (k == ALIAS) {
                for (size_t i = 0; i < p->n_aliases; i++)
                    if (p->aliases[i].stream == s)
                        pl_answer(p, call, &found, handle,
                                  pl_term(p, properties[k], pl_name_atom(p, p->aliases[i].name)), NULL);
            } else {
                Atom *value = property(p, s, k);
                if (value)
                    pl_answer(p, call, &found, handle, pl_term(p, properties[k], value), NULL);
            }
    }
    return pl_answers(p, call, &found);
}
bool pl_set_stream_position(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *at = pl_value(p, call->args[1]);
    Stream *s = pl_find_stream(p, x, "stream_or_alias");
    if (!s)
        return false;
    if (at->kind == ATOM_VAR)
        return pl_instantiation(p);
    int64_t n[4] = {0};
    bool past = false, good;
    if (pl_swi(p)) {
        good = pl_has(at, "$stream_position", 4);
        for (unsigned i = 0; good && i < 4; i++) {
            const Atom *part = pl_part(p, at, i);
            good = pl_is_int64(part) && part->ground.ival >= 0;
            n[i] = good ? part->ground.ival : 0;
        }
    } else {
        good = pl_has(at, "$position", 2);
        const Atom *id = good ? pl_part(p, at, 0) : NULL, *offset = good ? pl_part(p, at, 1) : NULL;
        past = good && s->reads && pl_has(offset, "$past", 1);
        if (past)
            offset = pl_part(p, offset, 0);
        good = good && pl_is_int64(id) && (uint64_t)id->ground.ival == s->id && pl_is_int64(offset) &&
               offset->ground.ival >= 0;
        n[3] = good ? offset->ground.ival : 0;
    }
    if (!good)
        return pl_atom_domain(p, "stream_position", call->args[1]);
    if (!place(s, n[3]))
        return not_placed(p, x);
    if (pl_swi(p)) {
        s->input.at.characters = (uint64_t)n[0];
        s->input.at.line = (uint64_t)n[1];
        s->input.at.column = (uint64_t)n[2];
    }
    if (past)
        s->end = PL_PAST_END;
    return true;
}
/* The byte after the last one. */
static bool find_end(Stream *s, int64_t *end) {
    struct stat status;
    if (!s->file) {
        *end = (int64_t)s->buffer.room;
        return s->reads;
    }
    if (!s->reads)
        fflush(s->file);
    if (fstat(fileno(s->file), &status))
        return false;
    *end = (int64_t)status.st_size;
    return true;
}
/* seek(+Stream, +Offset, +From, -Place) counts the units of the encoding. */
static bool seek_stream(Pl *p, const PlCall *call) {
    if (meets_pair(p, call))
        return !p->error;
    Name from = one_of(p, pl_value(p, call->args[2]), "seek_method", "bof current eof");
    if (!from)
        return false;
    const Atom *offset = pl_value(p, call->args[1]);
    if (!pl_is_int64(offset))
        return offset->kind == ATOM_VAR ? pl_instantiation(p) : pl_atom_domain(p, "integer", call->args[1]);
    Stream *s = pl_find_stream(p, call->args[0], "stream_or_alias");
    if (!s)
        return false;
    int64_t base = 0, by = offset->ground.ival;
    int unit = (int)pl_unit_width(s->input.encoding);
    bool text = !s->file && s->reads, good = true;
    if (*from == 'c')
        base = tell(s);
    else if (*from == 'e') {
        good = find_end(s, &base);
        /* In a text of the program the offset is taken from the end. */
        by = text ? by == INT64_MIN ? INT64_MAX : -by : by;
    }
    good = good && by <= INT64_MAX / 8 && by >= -(INT64_MAX / 8) && base + by * unit >= 0;
    int64_t at = good ? base + by * unit : 0;
    if (!good || (text && (uint64_t)at > s->buffer.room))
        return pl_atom_domain(p, "position", call->args[1]) || pl_because(p, "offset out of range");
    if (!place(s, at))
        return not_placed(p, call->args[0]);
    s->input.at.characters = (uint64_t)(at / unit);
    return meet(p, call->args[3], pl_integer_atom(p, at / unit));
}
/* Cut the file off where the stream is. */
static bool set_end_of_stream(Pl *p, const PlCall *call) {
    Stream *s = find(p, call->args[0], false, "stream");
    if (!s || !(s = pl_select_stream(p, call->args[0], false, -1)))
        return false;
    int fd = pl_descriptor(s);
    return (fd >= 0 && !fflush(s->file) && !ftruncate(fd, (off_t)tell(s))) ||
           pl_atom_permission(p, "set_end_of_stream", "stream", call->args[0]);
}

/* set_stream(+Stream, +Attribute) */
enum { TO_ALIAS, TO_BUFFER, TO_BUFFER_SIZE, TO_END_ACTION, TO_ENCODING, TO_TYPE, TO_FILE_NAME,
       TO_COLUMN, TO_NEWLINE, TO_TERMINAL, TO_TIMEOUT, TO_LACKING, TO_WRITE_ERRORS, TO_WRONG_INPUT,
       TO_UNICODE, TO_ABORT, TO_INHERITED, TO_PLACED, TO_LOCALE, ATTRIBUTES };
static const char *const attributes[ATTRIBUTES] = {
    [TO_ALIAS] = "alias", [TO_BUFFER] = "buffer", [TO_BUFFER_SIZE] = "buffer_size",
    [TO_END_ACTION] = "eof_action", [TO_ENCODING] = "encoding", [TO_TYPE] = "type",
    [TO_FILE_NAME] = "file_name", [TO_COLUMN] = "line_position", [TO_NEWLINE] = "newline",
    [TO_TERMINAL] = "tty", [TO_TIMEOUT] = "timeout", [TO_LACKING] = "representation_errors",
    [TO_WRITE_ERRORS] = "write_errors", [TO_WRONG_INPUT] = "encoding_errors",
    [TO_UNICODE] = "unicode_atoms", [TO_ABORT] = "close_on_abort",
    [TO_INHERITED] = "close_on_exec", [TO_PLACED] = "record_position", [TO_LOCALE] = "locale"};
static bool name_anew(Pl *p, Stream *s, Atom *v) {
    if (!pl_word(p, v))
        return false;
    if (current(p, v))
        *current(p, v) = s;
    else
        name_stream(p, s, name_of(p, v));
    return true;
}
static bool set_patience(Pl *p, Stream *s, Atom *v) {
    double seconds = 0;
    bool forever = pl_has(v, "infinite", 0);
    if (!forever && !pl_float_argument(p, v, "float", &seconds))
        return false;
    s->buffer.limited = !forever;
    s->buffer.patience = seconds < 0 ? 0 : seconds;
    return true;
}
static bool set_inherited(Pl *p, Stream *s, Atom *x, bool closed) {
    int fd = pl_descriptor(s), flags = fd < 0 ? -1 : fcntl(fd, F_GETFD);
    return (flags >= 0 &&
            !fcntl(fd, F_SETFD, closed ? flags | FD_CLOEXEC : flags & ~FD_CLOEXEC)) ||
           pl_atom_permission(p, "close_on_exec", "stream", x);
}
static bool set_attribute(Pl *p, Stream *s, Atom *x, Atom *attribute, Name name, unsigned k) {
    Atom *v = pl_part(p, attribute, 0);
    int64_t n;
    Name w;
    bool on, text = !s->file && s->reads;
    switch (k) {
    case TO_ALIAS: return name_anew(p, s, v);
    case TO_BUFFER:
        if (!(w = one_of(p, v, name, "full line false")))
            return false;
        s->buffering = w;
        pl_set_buffering(s);
        return true;
    case TO_BUFFER_SIZE:
        if (!pl_int_argument(p, v, &n) || (n < 1 && !pl_atom_domain(p, "not_less_than_one", v)))
            return false;
        s->buffer_size = n < UINT_MAX ? (unsigned)n : UINT_MAX;
        return true;
    case TO_END_ACTION:
        if (s->reads && (w = one_of(p, v, name, "error eof_code reset")))
            s->eof_action = w;
        return !p->error;
    case TO_ENCODING:
        if (text && pl_has(v, "octet", 0))
            return pl_atom_permission(p, "encoding", "stream", x);
        return pl_stream_encoding(p, s, v);
    case TO_TYPE:
        if (!(w = one_of(p, v, name, "text binary")))
            return false;
        if (*w == 'b' && text)
            return pl_atom_permission(p, "encoding", "stream", x);
        if (*w == 'b')
            of_bytes(s);
        else if (s->binary) {
            s->binary = false;
            s->encoding = "utf8";
            pl_reread(&s->input, PL_UTF_8, s->input.newline);
        }
        return true;
    case TO_FILE_NAME: {
        Name path = pl_system_text(p, v, 0, "string");
        if (path)
            s->path = s->input.origin = intern(p, path);
        return path;
    }
    case TO_COLUMN:
        if (!pl_int_argument(p, v, &n))
            return false;
        s->input.at.column = (uint64_t)n;
        return true;
    case TO_NEWLINE: return set_newline(p, s, v);
    case TO_TERMINAL:
        if (pl_switch(p, v, &on))
            s->tty = on ? "true" : "false";
        return !p->error;
    case TO_TIMEOUT: return set_patience(p, s, v);
    case TO_LACKING:
        if (!s->reads && (w = one_of(p, v, name, "error prolog xml unicode")))
            s->lacking = *w == 'e' ? NULL : w;
        return !p->error;
    case TO_WRITE_ERRORS:
        if (!s->reads && (w = one_of(p, v, name, "error ignore")))
            s->tolerant = *w == 'i';
        return !p->error;
    case TO_WRONG_INPUT:
        if (s->reads && (w = one_of(p, v, name, "error warning")))
            s->input.exact = *w == 'e';
        return !p->error;
    case TO_UNICODE:
        if (s->reads && (w = one_of(p, v, name, "accept reject nfc error")) &&
            pl_unicode_policy(p, w))
            s->unicode_atoms = w;
        return !p->error;
    case TO_ABORT:
        if (pl_switch(p, v, &on))
            s->remains = !on;
        return !p->error;
    case TO_INHERITED: return pl_switch(p, v, &on) && set_inherited(p, s, x, on);
    case TO_PLACED: {
        if (!pl_switch(p, v, &on))
            return false;
        /* An output that shares the place of the terminal gets one of its own. */
        bool apart = s->unplaced || (s->group && !s->reads);
        if (!on || apart)
            leave_group(p, s);
        if (on && apart)
            s->input.at = (PlPosition){.line = 1};
        s->unplaced = !on;
        return true;
    }
    case TO_LOCALE: return pl_read_locale(p, v, &s->locale);
    default: return false;
    }
}
static bool set_stream(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *attribute = pl_value(p, call->args[1]);
    unsigned arity = 0, k = 0;
    Name name = attribute->kind == ATOM_EXPR ? pl_called(p, attribute, &arity) : NULL;
    if (!name || arity != 1)
        return pl_atom_type(p, "stream_attribute", call->args[1]);
    while (k < ATTRIBUTES && strcmp(name, attributes[k]))
        k++;
    if (k == ATTRIBUTES)
        return pl_atom_domain(p, "stream_attribute", call->args[1]);
    const Handle *both = pair(pl_value(p, x));
    if (both && (k == TO_ALIAS || k == TO_COLUMN))
        return ambiguous(p, x);
    Stream *s = both ? NULL : pl_find_stream(p, x, "stream_or_alias");
    if (!both)
        return s && set_attribute(p, s, x, attribute, name, k);
    if (!find(p, x, true, NULL) && !find(p, x, false, NULL))
        return pl_atom_existence(p, "stream", x);
    for (unsigned end = 0; end < 2; end++)
        if ((s = find(p, x, !end, NULL)) && !set_attribute(p, s, x, attribute, name, k))
            return false;
    return true;
}
static bool is_stream(Pl *p, const PlCall *call) {
    return pl_find_stream(p, call->args[0], NULL);
}
/* '$stream_handle'(+Term): it stands for a stream, which can be closed. */
static bool is_handle(Pl *p, const PlCall *call) {
    return pl_is_stream(pl_value(p, call->args[0]));
}
bool pl_current_stream(Pl *p, const PlCall *call) {
    const Atom *v = pl_value(p, call->args[0]);
    if (v->kind != ATOM_VAR && !pl_is_stream(v))
        return pl_atom_domain(p, "stream", call->args[0]);
    return meet(p, call->args[0], pl_stream_atom(p, &p->run.scan->terms,
                                                 call->signature->variant ? p->in : p->out));
}
bool pl_set_current_stream(Pl *p, const PlCall *call) {
    bool input = call->signature->variant;
    Stream *s = pl_select_stream(p, call->args[0], input, -1);
    if (s)
        *(input ? &p->in : &p->out) = s;
    return s;
}
/* How far a stream has come. */
enum { LINES, COLUMN, CHARACTERS, BYTES };
static bool stream_count(Pl *p, const PlCall *call) {
    if (meets_pair(p, call))
        return !p->error;
    Stream *s = pl_find_stream(p, call->args[0], "stream");
    if (!s)
        return false;
    if (s->unplaced)
        return pl_atom_permission(p, "property", "position", call->args[0]);
    const PlPosition *at = &s->input.at;
    uint64_t n = 0;
    switch (call->signature->variant) {
    case LINES: n = at->line; break;
    case COLUMN: n = at->column; break;
    case CHARACTERS: n = at->characters; break;
    case BYTES: n = at->bytes; break;
    }
    return meet(p, call->args[1], pl_integer_atom(p, (int64_t)n));
}
/* stream_pair(?Pair, ?Input, ?Output) */
static bool stream_pair(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *v = pl_value(p, x);
    if (v->kind == ATOM_VAR) {
        const Stream *in = pl_select_stream(p, call->args[1], true, -1);
        const Stream *out = in ? pl_select_stream(p, call->args[2], false, -1) : NULL;
        if (!out)
            return false;
        Atom *both = new_handle(p, &p->run.scan->terms);
        Handle *h = both->ground.ptr;
        p->stream_id = h->is.id;
        pl_opaque_retain(h->ends[0] = in->handle);
        pl_opaque_retain(h->ends[1] = out->handle);
        return meet(p, x, both);
    }
    if (name_of(p, v) == SYMBOL_ID_NONE && !pl_is_stream(v))
        return pl_atom_type(p, "stream_pair", x);
    if (!pair(v) && !pl_find_stream(p, x, "stream"))
        return false;
    for (unsigned end = 0; end < 2; end++) {
        Stream *s = find(p, x, !end, NULL);
        Atom *y = call->args[1 + end];
        if (s && s->reads == !end &&
            !meet(p, y, pair(v) ? pl_stream_atom(p, &p->run.scan->terms, s) : x))
            return p->error || pl_is_open(p, y)
                       ? false
                       : pl_uninstantiation(p, pl_fault_culprit(p, y));
    }
    return true;
}
/* set_prolog_IO(+Input, +Output, +Error): they serve as those of a terminal. */
static bool set_prolog_io(Pl *p, const PlCall *call) {
    Stream *given[PL_USUAL];
    for (unsigned k = 0; k < PL_USUAL; k++)
        if (!find(p, call->args[k], k == PL_USER_INPUT, "stream") ||
            !(given[k] = pl_select_stream(p, call->args[k], k == PL_USER_INPUT, -1)))
            return false;
    Stream *in = given[PL_USER_INPUT], *out = given[PL_USER_OUTPUT];
    if (given[PL_USER_ERROR] == out) {
        reserve(p);
        given[PL_USER_ERROR] = publish(p, new_handle(p, &p->scratch),
                                       (Stream){.input.copy = out,
                                                .mode = "write",
                                                .eof_action = "eof_code",
                                                .encoding = "utf8",
                                                .buffer.block = PL_BLOCK});
    }
    /* Errors do not wait until a line is full. */
    given[PL_USER_ERROR]->buffering = "false";
    pl_set_buffering(given[PL_USER_ERROR]);
    out->buffering = "line";
    pl_set_buffering(out);
    for (unsigned k = 0; k < PL_USUAL; k++) {
        leave_group(p, given[k]);
        name_stream(p, given[k], pl_name_symbol(p, intern(p, usual_names[k])));
    }
    Stream *first = NULL;
    for (unsigned k = 0; k < PL_USUAL; k++)
        if (!given[k]->unplaced) {
            if (!first)
                first = given[k];
            given[k]->group = first;
            first->last_used = first;
        }
    if (!in->standard) {
        in->interactive = true;
        in->buffer.terminal = p;
    }
    p->in = in;
    p->out = out;
    return true;
}

/* set_system_IO(+Input, +Output, +Error): the descriptors 0 to 2 of the process become
 * theirs, also for libraries and for the processes that it starts. All change or none. */
static bool set_system_io(Pl *p, const PlCall *call) {
    Stream *given[PL_USUAL], *typed = p->usual[PL_USER_INPUT];
    for (unsigned k = 0; k < PL_USUAL; k++) {
        if (!find(p, call->args[k], k == PL_USER_INPUT, "stream") ||
            !(given[k] = pl_select_stream(p, call->args[k], k == PL_USER_INPUT, -1)))
            return false;
        if (pl_descriptor(given[k]) < 0)
            return pl_atom_domain(p, "file_stream", call->args[k]);
    }
    if (!pl_may_change_process(p, "set_system_IO", "stream", call->args[0]))
        return false;
    fflush(NULL);
    /* Whoever reads next goes on behind what the program has taken. */
    if (given[PL_USER_INPUT]->reposition)
        (void)place(given[PL_USER_INPUT], tell(given[PL_USER_INPUT]));
    /* One of the streams may have one of these descriptors itself. So each is copied first. */
    int to[PL_USUAL], before[PL_USUAL], why = 0;
    for (int k = 0; k < PL_USUAL; k++) {
        to[k] = fcntl(pl_descriptor(given[k]), F_DUPFD_CLOEXEC, PL_USUAL);
        why = to[k] < 0 && !why ? errno : why;
        before[k] = fcntl(k, F_DUPFD_CLOEXEC, PL_USUAL);
    }
    int done = 0;
    for (; !why && done < PL_USUAL; done++)
        why = dup2(to[done], done) < 0 ? errno : 0;
    for (int k = 0; k < PL_USUAL; k++) {
        if (why && k < done && before[k] >= 0)
            (void)dup2(before[k], k);
        if (to[k] >= 0)
            close(to[k]);
        if (before[k] >= 0)
            close(before[k]);
    }
    if (why)
        return pl_io_error(p, call->args[0], "set_system_IO", why);
    /* What was read ahead came from the former input. */
    if (typed != given[PL_USER_INPUT] && pl_descriptor(typed) == PL_USER_INPUT) {
        typed->input.buffered = typed->input.part = 0;
        typed->buffer.held = typed->input.taken = 0;
        go_on(typed);
    }
    if (given[PL_USER_ERROR] != given[PL_USER_OUTPUT]) {
        given[PL_USER_ERROR]->buffering = "false";
        pl_set_buffering(given[PL_USER_ERROR]);
    }
    given[PL_USER_OUTPUT]->buffering = "line";
    pl_set_buffering(given[PL_USER_OUTPUT]);
    return true;
}

/* Output can go to a term such as atom(A), which receives its text. */
static const struct {
    Name name;
    unsigned arity;
} sinks[] = {{"atom", 1}, {"string", 1}, {"codes", 1}, {"codes", 2}, {"chars", 1}, {"chars", 2}};
enum { SINKS = sizeof(sinks) / sizeof(*sinks) };
static unsigned sink(const Atom *form) {
    unsigned i = 0;
    while (i < SINKS && !pl_has(form, sinks[i].name, sinks[i].arity))
        i++;
    return i;
}
static bool deliver(Pl *p, const Atom *form, unsigned i, const char *bytes, size_t n) {
    CettaText text = {.bytes = n ? bytes : "", .len = n};
    Atom *value = i < 2 ? pl_text_atom(p, i == 1, text.bytes, n)
                        : pl_text_list(p, text, i < 4,
                                       sinks[i].arity == 2 ? form->expr.elems[2] : NULL);
    return value && meet(p, form->expr.elems[1], value);
}
/* Gives finished text to a stream, or to the argument of a term such as
 * atom(A), and drops it. Unfinished text is only dropped. */
bool pl_hand_over(Pl *p, Atom *dest, PlText *text, bool ok) {
    const Atom *form = pl_value(p, dest);
    unsigned i = sink(form);
    Stream *s = ok && i == SINKS ? pl_output_stream(p, dest) : NULL;
    if (s)
        return pl_finish_text(p, s, text, true);
    ok = ok && i < SINKS && deliver(p, form, i, text->bytes, text->len);
    pl_drop(text->bytes);
    return ok;
}
/* The scope exit owns the buffer until the first success, failure,
 * exception or cancellation. A stream can be closed and its record used
 * again while the goal runs, so verify the saved identity before restoring
 * it. The stream writes to the address of DATA, so none of this moves. */
struct PlOutput {
    Handle *saved;
    Stream stream;
    char *data;
    size_t size;
};
bool pl_begin_output(Pl *p, Atom *dest, Goal *marker, struct PlOutput **slot) {
    bool collects = sink(pl_value(p, dest)) < SINKS;
    Stream *out = collects ? NULL : pl_output_stream(p, dest);
    Atom *handle = collects ? new_handle(p, &p->run.scan->terms) : NULL;
    if (!collects && !out)
        return false;
    pl_choice(p, marker);
    struct PlOutput *capture = calloc(1, sizeof(*capture));
    FILE *file = capture && collects ? cetta_open_memstream_v1(&capture->data, &capture->size, NULL) : NULL;
    if (!capture || (collects && !file)) {
        free(capture);
        --p->run.depth;
        pl_exhausted();
    }
    if (collects) {
        out = &capture->stream;
        *out = (Stream){.file = file, .mode = "write", .eof_action = "eof_code", .encoding = "utf8",
                        .standard = true, .buffer.block = PL_BLOCK};
        appear(p, handle, out);
    }
    capture->saved = p->out->handle;
    pl_opaque_retain(capture->saved);
    *slot = capture;
    p->out = out;
    return true;
}
bool pl_collected(Pl *p, struct PlOutput *capture, Atom *dest) {
    FILE *file = capture->stream.file;
    if (!file)
        return true;
    /* Only want of memory stops a stream in memory. */
    if (fflush(file) || ferror(file))
        pl_exhausted();
    const Atom *form = pl_value(p, dest);
    return deliver(p, form, sink(form), capture->data, capture->size);
}
void pl_end_output(Pl *p, struct PlOutput *capture) {
    Stream *out = &capture->stream;
    if (out->file) {
        vanish(p, out);
        fclose(out->file);
        free(capture->data);
    }
    p->out = opened(capture->saved, p->user[PL_USER_OUTPUT]);
    handle_release(capture->saved);
    free(capture);
}

const PlSignature pl_stream_operations[] = {
    {"is_stream", 1, PL_COMMAND, .holds = is_stream},
    {"$stream_handle", 1, PL_COMMAND, .holds = is_handle},
    {"set_stream", 2, PL_COMMAND, .holds = set_stream},
    {"seek", 4, PL_COMMAND, .holds = seek_stream},
    {"set_end_of_stream", 1, PL_COMMAND, .holds = set_end_of_stream},
    {"open_string", 2, PL_COMMAND, .holds = open_string},
    {"$open_quotation", 2, PL_COMMAND, .holds = open_string, .variant = 1},
    {"open_null_stream", 1, PL_COMMAND, .holds = open_null_stream},
    {"$pipe", 2, PL_COMMAND, .holds = open_pipe},
    {"line_count", 2, PL_COMMAND, .holds = stream_count, .variant = LINES},
    {"line_position", 2, PL_COMMAND, .holds = stream_count, .variant = COLUMN},
    {"character_count", 2, PL_COMMAND, .holds = stream_count, .variant = CHARACTERS},
    {"byte_count", 2, PL_COMMAND, .holds = stream_count, .variant = BYTES},
    {"stream_pair", 3, PL_COMMAND, .holds = stream_pair},
    {"set_prolog_IO", 3, PL_COMMAND, .holds = set_prolog_io},
    {"set_system_IO", 3, PL_COMMAND, .holds = set_system_io},
    {0}};
