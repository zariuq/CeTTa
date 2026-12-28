#define _POSIX_C_SOURCE 200809L
#include "atom.h"
#include "library_io.h"
#include "symbol.h"

#include <stdio.h>
#include <time.h>

/* Every submission has its own origin. Advance the clock only between
 * requests, including across a deadline and onto a tie. */
static _Thread_local long now_ms = -1;

int __real_clock_gettime(clockid_t clock, struct timespec *time);
int __wrap_clock_gettime(clockid_t clock, struct timespec *time) {
    if (clock != CLOCK_MONOTONIC || now_ms < 0)
        return __real_clock_gettime(clock, time);
    time->tv_sec = now_ms / 1000;
    time->tv_nsec = (now_ms % 1000) * 1000000L;
    return 0;
}

static bool idle(CettaIoRuntime *io, Arena *a, Atom *poll) {
    Atom *last = cetta_io_dispatch(io, NULL, a, poll, NULL, 0);
    return last && last->kind == ATOM_EXPR && last->expr.len == 1 &&
        atom_is_symbol(last->expr.elems[0], "io:idle");
}

static bool timer_order(CettaIoRuntime *io, Arena *a, long gap, const unsigned order[4]) {
    static const int delays[] = {150, 50, 200, 100};
    Atom *submit = atom_symbol(a, "__cetta_lib_io_submit");
    Atom *poll = atom_symbol(a, "__cetta_lib_io_poll");
    Atom *ids[4];
    long start = now_ms;
    for (unsigned i = 0; i < 4; ++i) {
        if (i == 3) now_ms += gap;
        Atom *timer = atom_expr2(a, atom_symbol(a, "timer:after"), atom_int(a, delays[i]));
        Atom *pending = cetta_io_dispatch(io, NULL, a, submit, &timer, 1);
        if (!pending || pending->kind != ATOM_EXPR || pending->expr.len != 2 ||
            !atom_is_symbol(pending->expr.elems[0], "io:pending"))
            return false;
        ids[i] = pending->expr.elems[1];
        for (unsigned j = 0; j < i; ++j)
            if (atom_eq(ids[j], ids[i])) return false;
    }
    if (gap != 49)
        now_ms = start + 300;
    for (unsigned i = 0; i < 4; ++i) {
        unsigned j = order[i];
        /* In one run visit both sides of each deadline. In the others
         * let the entire batch fall due before reading any event. */
        if (gap == 49) {
            long deadline = start + delays[j] + (j == 3 ? gap : 0);
            now_ms = deadline - 1;
            if (!idle(io, a, poll)) return false;
            now_ms = deadline;
        }
        Atom *fired = atom_expr2(a, atom_symbol(a, "timer:fired"), atom_int(a, delays[j]));
        Atom *want = atom_expr3(a, atom_symbol(a, "io:event"), ids[j], fired);
        Atom *got = cetta_io_dispatch(io, NULL, a, poll, NULL, 0);
        if (!got || !atom_eq(got, want)) return false;
    }
    return idle(io, a, poll);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    Arena arena;
    arena_init(&arena);
    CettaIoRuntime *io = cetta_io_runtime_new();
    now_ms = 0;
    /* At 50 ms the first and fourth deadlines coincide. The earlier
     * request wins the tie. At 70 ms it has the earlier deadline. */
    bool ok = io &&
        timer_order(io, &arena, 0, (unsigned[]){1, 3, 0, 2}) &&
        timer_order(io, &arena, 49, (unsigned[]){1, 3, 0, 2}) &&
        timer_order(io, &arena, 50, (unsigned[]){1, 0, 3, 2}) &&
        timer_order(io, &arena, 70, (unsigned[]){1, 0, 3, 2});
    now_ms = -1;
    cetta_io_runtime_free(io);
    arena_free(&arena);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    if (!ok) {
        fputs("FAIL: timer delivery by deadline and submission order\n", stderr);
        return 1;
    }
    puts("PASS: shuffled timers, unequal starts, deadline ties and single delivery");
    return 0;
}
