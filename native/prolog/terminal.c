#define _POSIX_C_SOURCE 200809L
#include "streams.h"
#include "host_terminal.h"
#include "utf8.h"
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <poll.h>

/* What a program says to whoever is at the terminal, and waits for. */

struct PlKeys {
    struct termios usual;
    bool singly;
};
static bool singly(const Pl *p) {
    return p->keys && p->keys->singly;
}

/* Ask on every call so a resize takes effect on the next line. */
static bool tty_size(Pl *p, const PlCall *call) {
    unsigned rows, columns;
    if (cetta_terminal_dimensions(pl_descriptor(p->usual[PL_USER_INPUT]), &rows, &columns))
        return meet(p, call->args[0], pl_integer_atom(p, rows)) &&
               meet(p, call->args[1], pl_integer_atom(p, columns));
    int why = errno;
    pl_error(p, "system_error", NULL, NULL);
    return pl_because(p, strerror(why));
}

static bool terminal_status(Pl *p, CettaTerminalStatus status, Name terminal) {
    switch (status) {
    case CETTA_TERMINAL_OK: return true;
    case CETTA_TERMINAL_ABSENT: return false;
    case CETTA_TERMINAL_MEMORY: pl_exhausted();
    case CETTA_TERMINAL_UNSUPPORTED:
        return pl_atom_existence(p, "library", pl_symbol_atom(p, "termcap"));
    case CETTA_TERMINAL_UNKNOWN:
        return terminal ? pl_atom_existence(p, "terminal", pl_symbol_atom(p, terminal))
                        : pl_atom_existence(p, "environment", pl_symbol_atom(p, "TERM"));
    default: return pl_error(p, "system_error", NULL, NULL);
    }
}

static bool tty_capability(Pl *p, const PlCall *call) {
    Name name = pl_word(p, pl_value(p, call->args[0]));
    Name type = name ? pl_word(p, pl_value(p, call->args[1])) : NULL;
    if (!type)
        return false;
    CettaTerminalKind kind;
    if (!strcmp(type, "number"))
        kind = CETTA_CAP_NUMBER;
    else if (!strcmp(type, "bool"))
        kind = CETTA_CAP_BOOL;
    else if (!strcmp(type, "string"))
        kind = CETTA_CAP_STRING;
    else
        return pl_atom_domain(p, "termcap_type", call->args[1]);
    Name terminal = getenv("TERM");
    CettaTerminalValue value;
    CettaTerminalStatus status = cetta_terminal_capability(&p->scratch, terminal, name, kind, &value);
    if (!terminal_status(p, status, terminal))
        return false;
    Atom *answer;
    if (kind == CETTA_CAP_NUMBER)
        answer = pl_integer_atom(p, value.number);
    else if (kind == CETTA_CAP_BOOL)
        answer = pl_symbol_atom(p, value.number ? "on" : "off");
    else {
        if (value.length > (SIZE_MAX - 1) / 2)
            pl_exhausted();
        uint8_t *text = pl_raw(&p->scratch, 2 * value.length + 1);
        size_t used = 0;
        for (size_t i = 0; i < value.length; ++i)
            used += cetta_utf8_encode(value.bytes[i], text + used);
        answer = pl_text_atom(p, false, (const char *)text, used);
    }
    return meet(p, call->args[2], answer);
}

/* Terminal controls go to user_output even inside with_output_to/2.
 * The host expands padding before the stream sees any bytes. */
static bool tty_control(Pl *p, const PlCall *call) {
    Name terminal = getenv("TERM");
    CettaTerminalStatus status;
    CettaTerminalValue value;
    int64_t x, y;
    if (call->signature->variant) {
        if (!pl_int_argument(p, call->args[0], &x) || !pl_int_argument(p, call->args[1], &y))
            return false;
        status = cetta_terminal_cursor(&p->scratch, terminal, (int)x, (int)y, &value);
        if (status == CETTA_TERMINAL_ABSENT)
            return pl_atom_existence(p, "terminal_capability", pl_symbol_atom(p, "cm"));
    } else {
        CettaText text;
        const uint8_t *bytes;
        size_t length;
        if (!pl_argument_text(p, call->args[0], PL_TEXT_NUMBER | PL_TEXT_LIST, "string", &text) ||
            !pl_text_octets(p, text, &bytes, &length))
            return false;
        if (memchr(bytes, 0, length))
            return pl_unrepresentable(p, "nul_terminated_string", call->args[0]);
        if (!pl_int_argument(p, call->args[1], &x))
            return false;
        status = cetta_terminal_expand(&p->scratch, terminal, (const char *)bytes, (int)x, &value);
    }
    if (!terminal_status(p, status, terminal))
        return false;
    return !value.length ||
           pl_put_raw(p, pl_placed(p->user[PL_USER_OUTPUT]), value.bytes, value.length);
}

void pl_ask(Pl *p, Input *in) {
    Stream *input = p->user[PL_USER_INPUT];
    if (in->buffer != &input->buffer)
        input = p->usual[PL_USER_INPUT];
    if (!input->interactive && !pl_is_terminal(input))
        return;
    Stream *out = pl_placed(p->user[PL_USER_OUTPUT]);
    if (!singly(p)) {
        /* A line that has begun gets no prompt but the one that is meant for it. */
        bool begun = out->input.at.column;
        Name text = p->next_prompt ? p->next_prompt : begun || !p->prompt ? "" : p->prompt;
        p->next_prompt = NULL;
        if (*text && begun && out->last != ' ')
            pl_transmit(out, " ", 1);
        pl_transmit(out, text, strlen(text));
    }
    if (in == &input->input)
        pl_placed(input);
    else if (input->group && input->group == out->group)
        in->at = out->input.at;
    while (!out->file && out->input.copy)
        out = out->input.copy;
    if (out->file)
        pl_flush(p, out);
}
static bool prompt(Pl *p, const PlCall *call) {
    if (!meet(p, call->args[0], pl_name_atom(p, pl_name_symbol(p, p->prompt))))
        return false;
    Name text = pl_word(p, pl_value(p, call->args[1]));
    if (text)
        p->prompt = text;
    return text;
}
/* prompt1(+Text) is about the next line only. */
static bool next_prompt(Pl *p, const PlCall *call) {
    if (pl_is_open(p, call->args[0]))
        return p->next_prompt && meet(p, call->args[0], pl_symbol_atom(p, p->next_prompt));
    Name text = pl_system_text(p, call->args[0], PL_TEXT_LIST | PL_TEXT_NUMBER, "string");
    if (text)
        p->next_prompt = intern(p, text);
    return text;
}

/* '$keys_singly'(+On, -Before): each key comes at once and is not shown. This is
 * so only at a terminal. */
static bool keys_singly(Pl *p, const PlCall *call) {
    bool on;
    if (!pl_switch(p, call->args[0], &on) ||
        !meet(p, call->args[1], pl_symbol_atom(p, singly(p) ? "true" : "false")))
        return false;
    if (!on)
        pl_lay_keys_aside(p);
    else if (!singly(p)) {
        int fd = pl_descriptor(p->usual[PL_USER_INPUT]);
        if (!p->keys)
            p->keys = pl_alloc(&p->db, sizeof(*p->keys));
        p->keys->singly = cetta_terminal_single_key(fd, &p->keys->usual);
    }
    return true;
}
void pl_lay_keys_aside(Pl *p) {
    if (singly(p))
        cetta_terminal_restore(pl_descriptor(p->usual[PL_USER_INPUT]), &p->keys->usual);
    if (p->keys)
        p->keys->singly = false;
}

/* '$protocol'(+Stream): the characters that are written for the user and that the
 * user types go to this stream as well. With [] this ends. It is about the
 * streams that are those of the user now. */
static bool protocol(Pl *p, const PlCall *call) {
    Atom *x = call->args[0];
    Stream *s = NULL;
    if (!cetta_term_is_nil(pl_value(p, x), p->lists) && !(s = pl_select_stream(p, x, false, 0)))
        return false;
    for (const Stream *to = s; to; to = to->input.copy)
        for (unsigned k = 0; k < PL_USUAL; k++)
            if (to == p->user[k])
                return pl_atom_permission(p, "protocol", "stream", x);
    for (Stream *t = p->protocol ? p->streams : NULL; t; t = t->next)
        if (t->input.copy == p->protocol)
            t->input.copy = NULL;
    p->protocol = s;
    for (unsigned k = 0; s && k < PL_USUAL; k++)
        p->user[k]->input.copy = s;
    return true;
}

/* The seconds that X allows. */
static bool patience(Pl *p, Atom *x, double *seconds) {
    *seconds = INFINITY;
    if (pl_has(pl_value(p, x), "infinite", 0))
        return true;
    return pl_float_argument(p, x, "float", seconds) &&
           (*seconds <= INT_MAX / 1000 || pl_unrepresentable(p, "timeout", x));
}
/* wait_for_input(+Streams, -Ready, +TimeOut): an integer among the streams is a
 * descriptor of the system. */
static bool ready_inputs(Pl *p, Atom *list, Atom *result, const PlCall *call, Goal *resume) {
    size_t n = 0, ready = 0;
    Atom *item;
    PlListPart part;
    PlListWalk walk = pl_walk_list(list);
    while ((part = pl_next_item(p, &walk, &item)) == PL_ITEM)
        n++;
    if (part != PL_LIST_END)
        return part == PL_LIST_OPEN ? pl_instantiation(p) : pl_atom_type(p, "list", list);
    struct pollfd *wanted = pl_alloc(&p->scratch, (n + 1) * sizeof(*wanted));
    Atom **items = pl_alloc(&p->scratch, (n + 1) * sizeof(*items));
    walk = pl_walk_list(list);
    for (size_t i = 0; pl_next_item(p, &walk, &item) == PL_ITEM; i++) {
        const Atom *v = pl_value(p, item);
        bool there = false;
        int fd = -1;
        if (pl_is_int64(v))
            fd = v->ground.ival >= 0 && v->ground.ival <= INT_MAX ? (int)v->ground.ival : -1;
        else {
            const Stream *s;
            if (!pl_find_stream(p, item, "stream") || !(s = pl_select_stream(p, item, true, -1)))
                return false;
            if ((fd = pl_descriptor(s)) < 0)
                return pl_atom_domain(p, "waitable_stream", item);
            there = s->input.buffered || s->input.taken < s->buffer.held || s->buffer.ended;
        }
        wanted[i] = (struct pollfd){.fd = there ? -1 : fd, .events = POLLIN};
        items[i] = there ? item : NULL;
        ready += there;
    }
    double end = pl_seconds();
    if (!ready) {
        if (resume)
            end = resume->work.deadline;
        else {
            double time;
            if (!patience(p, call->args[2], &time))
                return false;
            end += time;
        }
    }
    if (pl_wait_io(p, wanted, n, end) < 0) {
        if (resume)
            p->run.todo = resume;
        else {
            const Goal *g = call->goal;
            Goal *later = pl_goal(p, WAIT_INPUT, g->next, g->handler, g->cut);
            later->work.remaining = list;
            later->work.result = result;
            later->work.deadline = end;
            /* The call already registered this wait. Finish its step
             * before polling again, exactly as for an interrupted read. */
            p->run.asked = pl_goal(p, SUCCEED, later, g->handler, g->cut);
        }
        return true;
    }
    ready = 0;
    walk = pl_walk_list(list);
    for (size_t i = 0; pl_next_item(p, &walk, &item) == PL_ITEM; i++)
        if (items[i] || (wanted[i].revents & (POLLIN | POLLHUP | POLLERR)))
            items[ready++] = item;
    return meet(p, result, pl_atom_list(p, items, ready, NULL));
}

static bool wait_for_input(Pl *p, const PlCall *call) {
    return ready_inputs(p, call->args[0], call->args[1], call, NULL);
}

/* Retain a stream handle and the deadline of the missing bytes. A
 * signal may have done other work, or even closed this stream. Never
 * mistake the returned prefix of a partial term for fresh input. */
Goal *pl_resume_read(Pl *p, const Goal *g, Goal *next) {
    Stream *s = p->run.interrupted_input;
    if (!s)
        return next;
    p->run.interrupted_input = NULL;
    Goal *later = pl_goal(p, WAIT_INPUT, next, g->handler, g->cut);
    later->work.remaining = pl_stream_atom(p, &p->run.scan->terms, s);
    later->work.result = NULL;
    later->work.deadline = s->buffer.deadline;
    return later;
}

bool pl_input_step(Pl *p, Goal *g) {
    if (g->work.result) {
        p->context = "wait_for_input";
        p->context_arity = 3;
        ArenaMark before = arena_mark(&p->scratch);
        bool ok = ready_inputs(p, g->work.remaining, g->work.result, NULL, g);
        arena_reset(&p->scratch, before);
        return ok;
    }
    Stream *s = pl_select_stream(p, g->work.remaining, true, -1);
    if (!s)
        return false;
    if (s->buffer.ended)
        return true;
    struct pollfd read = {.fd = pl_descriptor(s), .events = POLLIN};
    int ready = pl_wait_io(p, &read, 1, g->work.deadline);
    if (ready < 0)
        p->run.todo = g;
    else if (!ready) {
        s->buffer.prompted = false;
        return pl_stream_error(p, s, "read", ETIMEDOUT);
    }
    return true;
}

const PlSignature pl_terminal_operations[] = {
    {"tty_size", 2, PL_COMMAND, .holds = tty_size},
    {"tty_get_capability", 3, PL_COMMAND, .holds = tty_capability},
    {"tty_goto", 2, PL_COMMAND, .holds = tty_control, .variant = 1},
    {"tty_put", 2, PL_COMMAND, .holds = tty_control},
    {"prompt", 2, PL_COMMAND, .holds = prompt},
    {"prompt1", 1, PL_COMMAND, .holds = next_prompt},
    {"$keys_singly", 2, PL_COMMAND, .holds = keys_singly},
    {"$protocol", 1, PL_COMMAND, .holds = protocol},
    {"wait_for_input", 3, PL_PAUSES, .holds = wait_for_input},
    {0}};
