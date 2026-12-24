/* tcalc_session_main PROGRAM COMMANDS [PROFILE]: the program is read once and
 * answers the forms of the second file one after the other. Each is handed over
 * as a text of its own, and its answer is written before the next one is read.
 * A record "#LENGTH, line end, text" hands over any text, also one that is no
 * form. An error is written to the answers, since it is one of them. The exit
 * status is the greatest of all commands. */
#include "tcalc_cli.h"
#include "tcalc_memory.h"

#include <stdlib.h>
#include <string.h>

static char *whole(const char *path, size_t *length) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    char *text = NULL;
    size_t capacity = 0, n = 0, got;
    do {
        if (capacity - n < 65536) {
            char *more = realloc(text, capacity = capacity ? 2 * capacity : 131072);
            if (!more) { free(text); fclose(f); return NULL; }
            text = more;
        }
        got = fread(text + n, 1, capacity - n - 1, f);
        n += got;
    } while (got);
    fclose(f);
    text[n] = 0;
    *length = n;
    return text;
}

/* The end of the form that begins at `at`. */
static size_t form_end(const char *text, size_t at, size_t length) {
    size_t depth = 0;
    for (; at < length; ++at) {
        char c = text[at];
        if (c == '"') {
            for (++at; at < length && text[at] != '"'; ++at) if (text[at] == '\\') ++at;
        } else if (c == ';') {
            while (at < length && text[at] != '\n') ++at;
        } else if (c == '(') ++depth;
        else if (c == ')' && --depth == 0) return at + 1;
    }
    return length;
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 4) return 2;
    size_t length, ncommands;
    char *program = whole(argv[1], &length), *commands = whole(argv[2], &ncommands);
    if (!program || !commands) return 1;
    int status;
    tc_out_of_memory_status(1);
    TcalcSession *session = tcalc_session_open(program, length, argc == 4 ? argv[3] : NULL, stdout, stdout, &status);
    free(program);
    if (!session) { free(commands); return status; }
    int worst = 0;
    for (size_t at = 0; at < ncommands;) {
        size_t end;
        if (commands[at] == '#') {
            char *rest;
            size_t size = (size_t)strtoull(commands + at + 1, &rest, 10);
            at = (size_t)(rest - commands) + 1;
            end = size <= ncommands - at ? at + size : ncommands;
        } else {
            if (commands[at] == ';') { while (at < ncommands && commands[at] != '\n') ++at; continue; }
            if (commands[at] != '(') { ++at; continue; }
            end = form_end(commands, at, ncommands);
        }
        char *one = malloc(end - at + 1);
        if (!one) { worst = 1; break; }
        memcpy(one, commands + at, end - at);
        one[end - at] = 0;
        status = tcalc_session_command(session, one, end - at, stdout, stdout);
        free(one);   /* a session keeps nothing of the text */
        if (status > worst) worst = status;
        fflush(stdout);
        at = end;
    }
    tcalc_session_close(session);
    free(commands);
    return worst;
}
