/* The text of an atom is whole, or the process ends. Each request for memory that printing makes is refused once here,
 * those of the C library as well: alone, and with all later ones. */
#include "tcalc/refused_requests.h"

#include <assert.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include "atom.h"
#include "symbol.h"

static size_t requests, refused_at = SIZE_MAX, refused_count;
static bool refuse(size_t bytes) { return bytes && ++requests >= refused_at && requests - refused_at < refused_count; }

/* The length counts too: a text of bytes may have a NUL in it. */
typedef char *Print(Arena *arena, Atom *atom, size_t *length);
static char *as_text(Arena *arena, Atom *atom, size_t *length) {
    char *text = atom_to_parseable_string(arena, atom);
    *length = text ? strlen(text) : 0;
    return text;
}
static char *as_petta(Arena *arena, Atom *atom, size_t *length) {
    char *text = atom_to_parseable_string_petta(arena, atom);
    *length = text ? strlen(text) : 0;
    return text;
}
static char *as_bytes(Arena *arena, Atom *atom, size_t *length) {
    return atom_to_source_bytes(arena, atom, false, length);
}

/* `parts` elements with names, numbers, strings and two variables, and the same number of brackets around them. */
static Atom *example(Arena *arena, uint32_t parts) {
    Atom **elements = malloc(parts * sizeof *elements);
    assert(elements);
    Atom *x = atom_var(arena, "x"), *y = atom_var(arena, "y");
    for (uint32_t i = 0; i < parts; ++i) {
        char name[32];
        snprintf(name, sizeof name, "part%u", i);
        elements[i] = i % 6 == 0 ? atom_symbol(arena, name) : i % 6 == 1 ? x : i % 6 == 2 ? y :
                      i % 6 == 3 ? atom_int(arena, (int64_t)i * i) : i % 6 == 4 ? atom_float(arena, i / 8.0) :
                      atom_string_n(arena, "a \"b\"\n\\ \0c", 10);
    }
    Atom *made = atom_expr(arena, elements, parts);
    for (uint32_t i = 0; i < parts; ++i) made = atom_expr(arena, &made, 1);
    free(elements);
    return made;
}

enum { WHOLE, WRONG, ENDED };
static void ended(int signal) {
    (void)signal;
    _exit(ENDED);
}

/* Print once more in a process of its own, and compare. */
static int printed_again(Print *print, Atom *atom, const char *expected, size_t length) {
    fflush(NULL);
    pid_t child = fork();
    assert(child >= 0);
    if (!child) {
        signal(SIGABRT, ended);
        if (!freopen("/dev/null", "w", stderr)) _exit(WRONG);
        Arena arena;
        arena_init_detached(&arena);
        size_t got = 0;
        requests = 0;
        char *text = print(&arena, atom, &got);
        refused_count = 0;
        _exit(text && got == length && !memcmp(text, expected, length) && !text[length] ? WHOLE : WRONG);
    }
    int status;
    assert(waitpid(child, &status, 0) == child && WIFEXITED(status));
    return WEXITSTATUS(status);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;

    static Print *const prints[] = {as_text, as_petta, as_bytes};
    static const uint32_t sizes[] = {1, 5000};
    size_t tries[3] = {0};
    for (size_t p = 0; p < sizeof prints / sizeof *prints; ++p)
        for (size_t s = 0; s < sizeof sizes / sizeof *sizes; ++s) {
            Arena arena;
            arena_init_detached(&arena);
            Atom *atom = example(&arena, sizes[s]);
            size_t length = 0;
            requests = 0;
            char *expected = prints[p](&arena, atom, &length);
            size_t made = requests;
            assert(expected && length >= sizes[s] && made);
            for (int all = 0; all < 2; ++all)
                for (size_t at = 1; at <= made; ++at) {
                    refused_at = at;
                    refused_count = all ? SIZE_MAX : 1;
                    int answer = printed_again(prints[p], atom, expected, length);
                    refused_at = SIZE_MAX;
                    ++tries[answer];
                    if (answer == WRONG)
                        printf("FAIL: request %zu of %zu refused, and the text is another one (print %zu, %u parts)\n",
                               at, made, p, sizes[s]);
                }
            arena_free(&arena);
        }
    symbol_table_free(&symbols);
    g_symbols = NULL;
    if (tries[WRONG]) return 1;
    assert(tries[WHOLE] && tries[ENDED]);
    printf("(AtomTextMemorySummary (whole %zu) (ended %zu))\n", tries[WHOLE], tries[ENDED]);
    return 0;
}
