#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <sys/stat.h>
#include <unistd.h>

static Term *handle(Pl *p, Stream *s) {
    return unary(p, "$stream", integer(p, s->id));
}
static bool stream_term(Pl *p, Term *x) {
    return has(x, "$stream", 1) && pl_tag(arg(x, 0)) == INTEGER && pl_i64(arg(x, 0)) > 0 &&
           pl_i64(arg(x, 0)) <= p->stream_id;
}
static Stream *lookup(Pl *p, Term *x, bool report) {
    if (is_atom(x)) {
        for (Stream *s = p->streams; s; s = s->next)
            if (s->file && s->alias == pl_name(x))
                return s;
    } else if (stream_term(p, x)) {
        for (Stream *s = p->streams; s; s = s->next)
            if (s->file && s->id == pl_i64(arg(x, 0)))
                return s;
    } else {
        if (report) {
            if (pl_tag(x) == VARIABLE)
                pl_instantiation(p);
            else
                pl_domain(p, "stream_or_alias", x);
        }
        return NULL;
    }
    if (report)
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
Stream *pl_select_stream(Pl *p, Term *x, bool input, int binary) {
    Stream *s = x ? lookup(p, x, true) : (input ? p->in : p->out);
    if (!s)
        return NULL;
    Name operation = input ? "input" : "output";
    if (input != (strcmp(s->mode, "read") == 0)) {
        pl_permission(p, operation, "stream", target(p, x, input));
        return NULL;
    }
    if (binary >= 0 && binary != s->binary) {
        pl_permission(p, operation, s->binary ? "binary_stream" : "text_stream",
                      target(p, x, input));
        return NULL;
    }
    return s;
}
/* The scope exit owns the buffer until the first success, failure,
 * exception or cancellation. Stream descriptors may be reused while
 * the goal runs, so verify the saved identity before restoring it. */
struct PlOutput {
    Stream *saved, stream;
    unsigned saved_id;
    char *data;
    size_t size;
};

bool pl_begin_output(Pl *p, Term *dest, Goal *marker, struct PlOutput **slot) {
    struct PlOutput *capture = pl_alloc(p->heap, sizeof(*capture));
    Stream *out = &capture->stream;
    bool memory = has(dest, "string", 1) || has(dest, "atom", 1) || has(dest, "codes", 1) ||
                  has(dest, "chars", 1) || has(dest, "codes", 2) || has(dest, "chars", 2);
    if (memory) {
        out->mode = intern(p, "write");
        out->eof_action = intern(p, "eof_code");
        out->standard = true;
    } else if (!(out = pl_select_stream(p, dest, false, 0)))
        return false;
    capture->saved = p->out;
    capture->saved_id = p->out->id;
    *slot = capture;
    pl_choice(p, marker);
    if (memory) {
        out->file = open_memstream(&capture->data, &capture->size);
        if (!out->file) {
            --p->run.depth;
            pl_exhausted();
        }
        out->id = ++p->stream_id;
        out->next = p->streams;
        p->streams = out;
    }
    p->out = out;
    return true;
}

bool pl_end_output(Pl *p, struct PlOutput *capture, Term *dest, bool success) {
    Stream *saved = capture->saved, *out = &capture->stream;
    p->out = saved->file && saved->id == capture->saved_id ? saved : p->user_out;
    if (!out->file)
        return true;
    Stream **link = &p->streams;
    while (*link != out)
        link = &(*link)->next;
    *link = out->next;
    bool ok = !ferror(out->file);
    if (fclose(out->file))
        ok = false;
    out->file = NULL;
    Atom *value = success && ok ? atom_string_n(p->heap, capture->data, capture->size) : NULL;
    free(capture->data);
    if (!success)
        return true;
    if (!ok)
        return pl_error(p, "system_error", NULL, NULL);
    Term *result = pl_owned_leaf(p, value);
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

static bool options(Pl *p, Term *list, Term ***items, size_t *n) {
    *n = 0;
    if (!list)
        return true;
    if (!pl_items(p, list, false, items, n))
        return false;
    for (size_t i = 0; i < *n; i++)
        if (pl_tag((*items)[i]) == VARIABLE)
            return pl_instantiation(p);
    return true;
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

/* An append stream starts at the end. An explicit reposition is still
 * effective for subsequent output, unlike a descriptor with O_APPEND. */
static FILE *open_append(Name path) {
    int fd = open(path, O_WRONLY | O_CREAT, 0666);
    if (fd < 0)
        return NULL;
    FILE *file = fdopen(fd, "wb");
    if (file && (seek(file, 0, SEEK_END) == 0 || errno == ESPIPE))
        return file;
    int error = errno;
    if (file)
        fclose(file);
    else
        close(fd);
    errno = error;
    return NULL;
}
static bool publish_stream(Pl *p, Term *ref, Stream value) {
    p->opening = value.file;
    value.id = p->stream_id + 1;
    value.next = p->streams;
    value.input = (Input){.file = value.file, .origin = value.path, .line = 1};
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

static bool open_file(Pl *p, Term *call) {
    Term *path = arg(call, 0), *mode = arg(call, 1), *ref = arg(call, 2);
    if (pl_tag(path) == VARIABLE || pl_tag(mode) == VARIABLE)
        return pl_instantiation(p);
    if (!file_name(path))
        return pl_domain(p, "source_sink", path);
    if (!is_atom(mode))
        return pl_type(p, "atom", mode);
    if (pl_tag(ref) != VARIABLE)
        return pl_uninstantiation(p, ref);
    const char *how = has(mode, "read", 0)     ? "rb"
                      : has(mode, "write", 0)  ? "wb"
                      : has(mode, "append", 0) ? "ab"
                                               : NULL;
    if (!how)
        return pl_domain(p, "io_mode", mode);
    Term **opts = NULL;
    size_t n;
    if (!options(p, pl_arity(call) == 4 ? arg(call, 3) : NULL, &opts, &n))
        return false;
    Name alias = NULL, eof = intern(p, "error");
    bool binary = false, reposition = true;
    Term *position_option = NULL;
    for (size_t i = 0; i < n; i++) {
        Term *o = opts[i], *v = pl_arity(o) == 1 ? arg(o, 0) : NULL;
        if (!v)
            return pl_domain(p, "stream_option", o);
        if (pl_tag(v) == VARIABLE && (has(o, "alias", 1) || has(o, "type", 1) ||
                                      has(o, "reposition", 1) || has(o, "eof_action", 1)))
            return pl_instantiation(p);
        if (has(o, "alias", 1) && is_atom(v)) {
            if (lookup(p, v, false))
                return pl_permission(p, "open", "source_sink", o);
            alias = pl_name(v);
        } else if (has(o, "type", 1) && (has(v, "text", 0) || has(v, "binary", 0)))
            binary = has(v, "binary", 0);
        else if (has(o, "reposition", 1) && boolean(v)) {
            reposition = has(v, "true", 0);
            position_option = o;
        } else if (has(o, "eof_action", 1) &&
                   (has(v, "error", 0) || has(v, "reset", 0) || has(v, "eof_code", 0)))
            eof = pl_name(v);
        else
            return pl_domain(p, "stream_option", o);
    }
    if (p->stream_id == UINT_MAX)
        return pl_error(p, "resource_error", "open_streams", NULL);
    FILE *f = how[0] == 'a' ? open_append(pl_name(path)) : fopen(pl_name(path), how);
    if (!f) {
        if (errno == ENOENT)
            return pl_error(p, "existence_error", "source_sink", path);
        if (errno == EMFILE || errno == ENFILE)
            return pl_error(p, "resource_error", "open_streams", NULL);
        return pl_permission(p, "open", "source_sink", path);
    }
    struct stat status;
    if (fstat(fileno(f), &status) == 0 && S_ISDIR(status.st_mode)) {
        fclose(f);
        return pl_permission(p, "open", "source_sink", path);
    }
    if (reposition && position(f) < 0) {
        if (position_option) {
            fclose(f);
            return pl_permission(p, "open", "source_sink", position_option);
        }
        reposition = false;
    }
    return publish_stream(p, ref, (Stream){.file = f, .path = pl_name(path), .alias = alias,
                                          .mode = pl_name(mode), .eof_action = eof,
                                          .binary = binary, .reposition = reposition});
}
static bool close_file(Pl *p, Term *call) {
    Stream *s = lookup(p, arg(call, 0), true);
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
    if (s == p->in)
        p->in = p->user_in;
    if (s == p->out)
        p->out = p->user_out;
    int err = fclose(s->file);
    s->file = NULL;
    /* Enumeration snapshots own their property terms. Closed descriptors
     * can be reused immediately, while handle identities are never reused. */
    Stream **link = &p->streams;
    while (*link != s)
        link = &(*link)->next;
    *link = s->next;
    s->next = p->free_streams;
    p->free_streams = s;
    return !err || force || pl_error(p, "system_error", NULL, NULL);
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
static Term *property(Pl *p, Stream *s, int k) {
    switch (k) {
    case 0: return unary(p, "mode", atom(p, s->mode));
    case 1: return atom(p, !strcmp(s->mode, "read") ? "input" : "output");
    case 2: return unary(p, "type", atom(p, s->binary ? "binary" : "text"));
    case 3: return unary(p, "eof_action", atom(p, s->eof_action));
    case 4: return unary(p, "reposition", atom(p, s->reposition ? "true" : "false"));
    case 5: return unary(p, "end_of_stream", atom(p, s->past ? "past" : at_end(s) ? "at" : "not"));
    case 6: return s->path ? unary(p, "file_name", atom(p, s->path)) : NULL;
    case 7: return s->alias ? unary(p, "alias", atom(p, s->alias)) : NULL;
    case 8: {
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
    default: return NULL;
    }
}
static bool properties(Pl *p, Goal *g, Term *ref, Term *prop) {
    bool all = pl_tag(ref) == VARIABLE;
    if (!all && !stream_term(p, ref))
        return pl_domain(p, "stream", ref);
    static const Name fields[] = {"mode",          NULL,        "type",  "eof_action", "reposition",
                                  "end_of_stream", "file_name", "alias", "position"};
    unsigned start = 0, end = sizeof(fields) / sizeof(*fields);
    if (pl_tag(prop) != VARIABLE) {
        for (; start < end; start++)
            if (fields[start] ? has(prop, fields[start], 1)
                              : has(prop, "input", 0) || has(prop, "output", 0))
                break;
        if (start == end)
            return pl_domain(p, "stream_property", prop);
        end = start + 1;
    }
    /* In the strict profile a previously issued handle is a valid
     * pattern, but a closed stream has no current properties. */
    Stream *s = all ? p->streams : lookup(p, ref, !p->strict);
    if (!s)
        return false;
    Rows rows = {0};
    for (; s; s = all ? s->next : NULL) {
        Term *id = all ? handle(p, s) : ref;
        for (unsigned k = start; k < end; k++) {
            Term *value = property(p, s, k);
            if (!value || (pl_tag(prop) != VARIABLE && pl_name(prop) != pl_name(value)))
                continue;
            pl_add_row(p, &rows, id, value, NULL);
        }
    }
    return pl_rows(p, g, rows);
}
static bool set_position(Pl *p, Term *ref, Term *pos) {
    Stream *s = lookup(p, ref, true);
    if (!s)
        return false;
    if (pl_tag(pos) == VARIABLE)
        return pl_instantiation(p);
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
    s->past = past;
    s->input.buffered = 0;
    s->input.consumed = s->written = pl_i64(offset);
    return true;
}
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
        int c = byte ? (int)pl_i64(x) : pl_character(p, x, code);
        if (c < 0)
            return false;
        if (byte || !c) {
            if (fputc(c, s->file) != EOF)
                s->written++;
        } else {
            char chars[5];
            pl_utf8(chars, c);
            s->written += fwrite(chars, 1, strlen(chars), s->file);
        }
        return !ferror(s->file) || pl_error(p, "system_error", NULL, NULL);
    }
    if (pl_tag(x) != VARIABLE) {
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
        return unify(p, x, byte || code ? integer(p, -1) : atom(p, "end_of_file"));
    }
    unsigned len = 1;
    int c = byte ? value : pl_input_code(&s->input, 0, &len);
    if (!peek)
        for (unsigned i = 0; i < len; i++)
            pl_get(&s->input);
    if (c < 0)
        return pl_error(p, "representation_error", "character", NULL);
    if (byte || code)
        return unify(p, x, integer(p, c));
    char chars[5];
    pl_utf8(chars, c);
    return unify(p, x, atom(p, chars));
}
static bool read_string(Pl *p, Term *ref, Term *length, Term *out) {
    Stream *s = pl_select_stream(p, ref, true, 0);
    if (!s || !readable(p, s, ref))
        return false;
    size_t limit = SIZE_MAX, chars = 0;
    if (length && pl_tag(length) != VARIABLE) {
        if (pl_tag(length) != INTEGER)
            return pl_type(p, "integer", length);
        if (pl_i64(length) < 0)
            return pl_domain(p, "not_less_than_zero", length);
        limit = (size_t)pl_i64(length);
    }
    char *data = NULL;
    size_t n = 0, cap = 0;
    while (chars < limit) {
        int c = pl_peek(&s->input, 0);
        if (c == EOF) {
            if (ferror(s->file)) {
                pl_drop(data);
                return pl_error(p, "system_error", NULL, NULL);
            }
            if (!length && !n) {
                s->past = true;
                return unify(p, out, atom(p, "end_of_file"));
            }
            break;
        }
        if (!length && c == '\n') {
            pl_get(&s->input);
            if (n && data[n - 1] == '\r')
                --n;
            break;
        }
        unsigned width = 1;
        if (pl_input_code(&s->input, 0, &width) < 0) {
            pl_drop(data);
            return pl_error(p, "representation_error", "character", NULL);
        }
        while (width--)
            PUSH_TEMP(data, n, cap, (char)pl_get(&s->input));
        ++chars;
    }
    Atom *value = atom_string_n(p->heap, data ? data : "", n);
    pl_drop(data);
    return (!length || pl_tag(length) != VARIABLE || unify(p, length, integer(p, chars))) &&
           unify(p, out, pl_owned_leaf(p, value));
}
static bool input_term(Pl *p, Term *ref, Term *result, Term *opts) {
    Stream *s = pl_select_stream(p, ref, true, 0);
    if (!s || !readable(p, s, ref))
        return false;
    Term **items = NULL;
    size_t n = 0;
    if (!options(p, opts, &items, &n))
        return false;
    for (size_t i = 0; i < n; i++) {
        Term *t = items[i];
        if ((!has(t, "variables", 1) && !has(t, "variable_names", 1) && !has(t, "singletons", 1)) ||
            !pl_list_tail(arg(t, 0), NULL, pl_swi(p)))
            return pl_domain(p, "read_option", t);
    }
    Vars vars = {0};
    Term *value = pl_read(p, &s->input, &vars);
    if (!value && !p->error) {
        s->past = true;
        value = atom(p, "end_of_file");
    }
    bool ok = value && unify(p, result, value);
    for (size_t i = 0; ok && i < n; i++) {
        Term *t = items[i], *list = nil(p);
        for (size_t j = vars.len; j; j--) {
            Variable v = vars.items[j - 1];
            if (has(t, "variables", 1))
                list = cons(p, v.var, list);
            else if (strcmp(v.name, "_") && (!has(t, "singletons", 1) || v.uses == 1))
                list = cons(p, binary(p, "=", atom(p, v.name), v.var), list);
        }
        ok = unify(p, arg(t, 0), list);
    }
    pl_drop(vars.items);
    return ok;
}
static bool output_term(Pl *p, Term *ref, Term *value, Term *opts, bool quoted, bool canonical) {
    Stream *s = pl_select_stream(p, ref, false, 0);
    if (!s)
        return false;
    bool numbered = !opts && !canonical;
    Term **items = NULL;
    size_t n = 0;
    if (!options(p, opts, &items, &n))
        return false;
    Vars saved = p->run.vars, names = {0};
    for (size_t i = 0; i < n; i++) {
        Term *o = items[i];
        if (has(o, "variable_names", 1)) {
            Term **pairs;
            size_t len;
            if (!pl_list_tail(arg(o, 0), NULL, pl_swi(p)))
                return pl_domain(p, "write_option", o);
            if (!pl_items(p, arg(o, 0), false, &pairs, &len))
                return false;
            names.items = pl_raw(p->heap, (len + 1) * sizeof(Variable));
            names.len = 0;
            for (size_t j = 0; j < len; j++) {
                if (pl_tag(pairs[j]) == VARIABLE ||
                    (has(pairs[j], "=", 2) && pl_tag(arg(pairs[j], 0)) == VARIABLE))
                    return pl_instantiation(p);
                if (!has(pairs[j], "=", 2) || !is_atom(arg(pairs[j], 0)))
                    return pl_domain(p, "write_option", o);
                if (pl_tag(arg(pairs[j], 1)) == VARIABLE)
                    names.items[names.len++] =
                        (Variable){pl_name(arg(pairs[j], 0)), arg(pairs[j], 1), 0};
            }
            continue;
        }
        if ((has(o, "quoted", 1) || has(o, "ignore_ops", 1) || has(o, "numbervars", 1)) &&
            pl_tag(arg(o, 0)) == VARIABLE)
            return pl_instantiation(p);
        if (pl_arity(o) != 1 || !boolean(arg(o, 0)))
            return pl_domain(p, "write_option", o);
        bool enabled = has(arg(o, 0), "true", 0);
        if (has(o, "quoted", 1))
            quoted = enabled;
        else if (has(o, "ignore_ops", 1))
            canonical = enabled;
        else if (has(o, "numbervars", 1))
            numbered = enabled;
        else
            return pl_domain(p, "write_option", o);
    }
    p->run.vars = names;
    s->written += pl_write(p, s->file, value, quoted, canonical, numbered);
    p->run.vars = saved;
    return !ferror(s->file) || pl_error(p, "system_error", NULL, NULL);
}
static bool render(Pl *p, FILE *out, Term *format, Term *values) {
    Name text = pl_as_text(p, format);
    if (!text)
        return false;
    size_t n = 1, i = 0;
    Term **args = &values;
    if ((pl_is_cell(p, values) || pl_is_nil(p, values)) && !pl_items(p, values, false, &args, &n))
        return false;
    while (*text) {
        int ch = pl_code(&text);
        if (ch != '~') {
            char bytes[5];
            if (!pl_utf8(bytes, ch))
                return pl_error(p, "representation_error", "character", NULL);
            if (!ch)
                fputc(0, out);
            else
                fputs(bytes, out);
            continue;
        }
        int op = pl_code(&text);
        if (op == 'n' || op == '~') {
            fputc(op == 'n' ? '\n' : '~', out);
            continue;
        }
        if (i == n || op < 0)
            return pl_domain(p, "format", format);
        Term *t = args[i++];
        if (op == 's' && (pl_is_cell(p, t) || pl_is_nil(p, t))) {
            Term **codes;
            size_t len;
            if (!pl_items(p, t, false, &codes, &len))
                return false;
            for (size_t j = 0; j < len; ++j) {
                int c = pl_character(p, codes[j], !is_atom(codes[j]));
                if (c < 0)
                    return false;
                char bytes[5];
                if (!c)
                    fputc(0, out);
                else {
                    pl_utf8(bytes, (uint32_t)c);
                    fputs(bytes, out);
                }
            }
        } else if (op == 'w' || op == 'q' || op == 'k' || op == 'a' || op == 'd' || op == 's') {
            if (op == 'd' && pl_tag(t) != INTEGER && pl_tag(t) != PL_BIGINT)
                return pl_type(p, "integer", t);
            if (op == 's' && !is_atom(t) && pl_tag(t) != PL_TEXT_STRING)
                return pl_type(p, "text", t);
            if (op == 'a' && (pl_arity(t) || pl_tag(t) == VARIABLE))
                return pl_type(p, "atomic", t);
            pl_write(p, out, t, op == 'q' || op == 'k', op == 'k', true);
        } else
            return pl_domain(p, "format", format);
    }
    return i == n || pl_domain(p, "format", format);
}

/* Complete the observation before unification. A failed format or
 * allocation must not publish half an atom or leave a temporary stream. */
static bool formatted_output(Pl *p, Term *dest, Term *format, Term *args) {
    bool atom_dest = dest && has(dest, "atom", 1), string_dest = dest && has(dest, "string", 1);
    Stream *stream = atom_dest || string_dest ? NULL : pl_select_stream(p, dest, false, 0);
    if (!stream && !atom_dest && !string_dest)
        return false;
    struct Buffer {
        char *data;
        size_t len;
    } *buf = pl_alloc(p->heap, sizeof(*buf));
    FILE *out = open_memstream(&buf->data, &buf->len);
    if (!out)
        pl_exhausted();
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        fclose(out);
        free(buf->data);
        pl_exhausted();
    }
    bool ok = render(p, out, format, args);
    pl_leave(&guard);
    if (fclose(out) != 0)
        ok = false;
    if (ok && stream) {
        size_t written = fwrite(buf->data, 1, buf->len, stream->file);
        stream->written += written;
        ok = written == buf->len;
    }
    Atom *value = ok && !stream ? atom_string_n(p->heap, buf->data, buf->len) : NULL;
    free(buf->data);
    if (!ok)
        return p->error ? false : pl_error(p, "system_error", NULL, NULL);
    if (stream)
        return true;
    Term *result = pl_owned_leaf(p, value);
    if (atom_dest)
        result = atom(p, pl_string_spelling(p, result));
    return unify(p, arg(dest, 0), result);
}

bool pl_io(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *x = pl_arity(t) ? arg(t, 0) : NULL, *y = pl_arity(t) > 1 ? arg(t, 1) : NULL;
    *found = true;
    if (pl_swi(p) && (p->libraries & PL_READUTIL) && has(t, "read_line_to_string", 2))
        return read_string(p, x, NULL, y);
    if (pl_swi(p) && has(t, "open_string", 2))
        return open_string(p, x, y);
    if (pl_swi(p) && has(t, "read_string", 3))
        return read_string(p, x, y, arg(t, 2));
    if (pl_swi(p) && has(t, "is_stream", 1))
        return lookup(p, x, false) != NULL;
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
        Stream *s = x && p->strict ? lookup(p, x, true) : pl_select_stream(p, x, true, -1);
        return s && at_end(s);
    }
    if (has(t, "flush_output", 0) || has(t, "flush_output", 1)) {
        Stream *s = pl_select_stream(p, x, false, -1);
        return s && (!fflush(s->file) || pl_error(p, "system_error", NULL, NULL));
    }
    bool writeln = pl_swi(p) && (has(t, "writeln", 1) || has(t, "writeln", 2));
    if (has(t, "nl", 0) || has(t, "nl", 1) || writeln) {
        Stream *s = pl_select_stream(p, writeln && !y ? NULL : x, false, 0);
        if (!s)
            return false;
        if (writeln)
            s->written += pl_write(p, s->file, y ? y : x, false, false, true);
        if (fputc('\n', s->file) == EOF)
            return pl_error(p, "system_error", NULL, NULL);
        s->written++;
        return true;
    }
    if (pl_arity(t) == 1 || pl_arity(t) == 2) {
        if (!strcmp(pl_name(t), "read"))
            return input_term(p, y ? x : NULL, y ? y : x, NULL);
        if (!strcmp(pl_name(t), "write") || !strcmp(pl_name(t), "writeq") ||
            !strcmp(pl_name(t), "write_canonical"))
            return output_term(p, y ? x : NULL, y ? y : x, NULL, strcmp(pl_name(t), "write") != 0,
                               !strcmp(pl_name(t), "write_canonical"));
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
            return output_term(p, stream, v, o, false, false);
    }
    *found = false;
    return false;
}
