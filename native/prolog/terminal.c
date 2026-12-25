#define _POSIX_C_SOURCE 200809L
#include "streams.h"
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <poll.h>
#include <termios.h>

/* What a program says to whoever is at the terminal, and waits for. */

struct PlKeys {
    struct termios usual;
    bool singly;
};
static bool singly(const Pl *p) {
    return p->keys && p->keys->singly;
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
        fflush(out->file);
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
        if (tcgetattr(fd, &p->keys->usual))
            return true;
        struct termios now = p->keys->usual;
        now.c_lflag &= ~(tcflag_t)(ICANON | ECHO);
        now.c_cc[VMIN] = 1;
        now.c_cc[VTIME] = 0;
        p->keys->singly = !tcsetattr(fd, TCSANOW, &now);
    }
    return true;
}
void pl_lay_keys_aside(Pl *p) {
    if (singly(p))
        tcsetattr(pl_descriptor(p->usual[PL_USER_INPUT]), TCSANOW, &p->keys->usual);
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
static bool wait_for_input(Pl *p, const PlCall *call) {
    size_t n = 0, ready = 0;
    Atom *item;
    PlListPart part;
    PlListWalk walk = pl_walk_list(call->args[0]);
    while ((part = pl_next_item(p, &walk, &item)) == PL_ITEM)
        n++;
    if (part != PL_LIST_END)
        return part == PL_LIST_OPEN ? pl_instantiation(p) : pl_atom_type(p, "list", call->args[0]);
    struct pollfd *wanted = pl_alloc(&p->scratch, (n + 1) * sizeof(*wanted));
    Atom **items = pl_alloc(&p->scratch, (n + 1) * sizeof(*items));
    walk = pl_walk_list(call->args[0]);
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
    double time = 0;
    if (!ready && !patience(p, call->args[2], &time))
        return false;
    double end = pl_seconds() + time;
    if (pl_wait(p, wanted, n, time) < 0) {
        Atom *left = isinf(time) ? call->args[2] : pl_float_atom(p, fmax(end - pl_seconds(), 0));
        return pl_replace_call(p, call, pl_term(p, "wait_for_input", call->args[0], call->args[1], left));
    }
    ready = 0;
    walk = pl_walk_list(call->args[0]);
    for (size_t i = 0; pl_next_item(p, &walk, &item) == PL_ITEM; i++)
        if (items[i] || (wanted[i].revents & (POLLIN | POLLHUP | POLLERR)))
            items[ready++] = item;
    return meet(p, call->args[1], pl_atom_list(p, items, ready, NULL));
}

const PlSignature pl_terminal_operations[] = {
    {"prompt", 2, PL_COMMAND, .holds = prompt},
    {"prompt1", 1, PL_COMMAND, .holds = next_prompt},
    {"$keys_singly", 2, PL_COMMAND, .holds = keys_singly},
    {"$protocol", 1, PL_COMMAND, .holds = protocol},
    {"wait_for_input", 3, PL_PAUSES, .holds = wait_for_input},
    {0}};
