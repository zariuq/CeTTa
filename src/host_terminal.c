#define _POSIX_C_SOURCE 200809L
#include "host_terminal.h"
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <string.h>
#include <sys/ioctl.h>
#include <unistd.h>

bool cetta_terminal_dimensions(int fd, unsigned *rows, unsigned *columns) {
#ifdef TIOCGWINSZ
    struct winsize size;
    if (ioctl(fd, TIOCGWINSZ, &size))
        return false;
    *rows = size.ws_row;
    *columns = size.ws_col;
    return true;
#else
    (void)fd; (void)rows; (void)columns;
    errno = ENOTSUP;
    return false;
#endif
}

bool cetta_terminal_single_key(int fd, struct termios *saved) {
    if (tcgetattr(fd, saved))
        return false;
    struct termios now = *saved;
    now.c_lflag &= ~(tcflag_t)(ICANON | ECHO);
    now.c_cc[VMIN] = 1;
    now.c_cc[VTIME] = 0;
    return tcsetattr(fd, TCSANOW, &now) == 0;
}

bool cetta_terminal_restore(int fd, const struct termios *saved) {
    return tcsetattr(fd, TCSANOW, saved) == 0;
}

/* The optional ncurses provider supplies termcap spelling and padding.
 * setupterm reports failure to its caller without terminating the process.
 * Restore any previously active description before returning to the host. */
struct term;
typedef struct {
    struct term **current;
    int (*setup)(const char *, int, int *);
    struct term *(*select)(struct term *);
    int (*release)(struct term *);
    int (*flag)(const char *);
    int (*number)(const char *);
    char *(*string)(const char *, char **);
    char *(*cursor)(const char *, int, int);
    int (*expand)(const char *, int, int (*)(int));
} Termcap;

static Termcap api;
static pthread_once_t loaded = PTHREAD_ONCE_INIT;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

static void load_provider(void) {
    static const char *const libraries[] = {
#if defined(__APPLE__)
        "libncurses.dylib",
#else
        "libtinfo.so.6", "libncursesw.so.6", "libtinfo.so.5",
#endif
    };
    for (size_t i = 0; i < sizeof(libraries) / sizeof(*libraries); ++i) {
        void *lib = dlopen(libraries[i], RTLD_NOW | RTLD_LOCAL);
        if (!lib)
            continue;
        Termcap candidate = {
            .current = dlsym(lib, "cur_term"), .setup = dlsym(lib, "setupterm"),
            .select = dlsym(lib, "set_curterm"), .release = dlsym(lib, "del_curterm"),
            .flag = dlsym(lib, "tgetflag"), .number = dlsym(lib, "tgetnum"),
            .string = dlsym(lib, "tgetstr"), .cursor = dlsym(lib, "tgoto"),
            .expand = dlsym(lib, "tputs")
        };
        if (candidate.current && candidate.setup && candidate.select && candidate.release &&
            candidate.flag && candidate.number && candidate.string && candidate.cursor &&
            candidate.expand) {
            api = candidate;
            return;
        }
        dlclose(lib);
    }
}

typedef struct {
    Arena *arena;
    unsigned char *data;
    size_t length, capacity;
    bool failed;
} Buffer;

/* tputs passes no context. All calls are inside the same critical section. */
static Buffer *sink;

static int put(int byte) {
    if (sink->failed)
        return EOF;
    if (sink->length == sink->capacity) {
        size_t next = sink->capacity ? 2 * sink->capacity : 64;
        unsigned char *data = next > sink->capacity ? arena_try_alloc(sink->arena, next) : NULL;
        if (!data) {
            sink->failed = true;
            return EOF;
        }
        if (sink->length)
            memcpy(data, sink->data, sink->length);
        sink->data = data;
        sink->capacity = next;
    }
    sink->data[sink->length++] = (unsigned char)byte;
    return (unsigned char)byte;
}

static CettaTerminalStatus expand(Arena *pool, const char *text, int affected,
                                  CettaTerminalValue *value) {
    Buffer output = {.arena = pool};
    sink = &output;
    int status = api.expand(text, affected, put);
    sink = NULL;
    if (output.failed)
        return CETTA_TERMINAL_MEMORY;
    if (status < 0)
        return CETTA_TERMINAL_IO;
    value->bytes = output.data;
    value->length = output.length;
    return CETTA_TERMINAL_OK;
}

static CettaTerminalStatus lookup(Arena *pool, const char *name, CettaTerminalKind kind,
                                  CettaTerminalValue *value) {
    if (kind == CETTA_CAP_BOOL) {
        value->number = api.flag(name) > 0;
    } else if (kind == CETTA_CAP_NUMBER) {
        value->number = api.number(name);
        if (value->number < 0)
            return CETTA_TERMINAL_ABSENT;
    } else {
        const char *text = api.string(name, NULL);
        if (!text)
            return CETTA_TERMINAL_ABSENT;
        size_t length = strlen(text);
        unsigned char *copy = arena_try_alloc(pool, length + 1);
        if (!copy)
            return CETTA_TERMINAL_MEMORY;
        memcpy(copy, text, length + 1);
        value->bytes = copy;
        value->length = length;
    }
    return CETTA_TERMINAL_OK;
}

typedef enum { LOOKUP, CURSOR, EXPAND } Action;
static CettaTerminalStatus perform(Arena *pool, const char *terminal, Action action,
                                   const char *text, CettaTerminalKind kind, int x, int y,
                                   CettaTerminalValue *value) {
    *value = (CettaTerminalValue){0};
    pthread_once(&loaded, load_provider);
    if (!api.current)
        return CETTA_TERMINAL_UNSUPPORTED;
    pthread_mutex_lock(&lock);
    struct term *previous = *api.current;
    int reason = 0;
    bool ready = terminal && *terminal && !api.setup(terminal, STDOUT_FILENO, &reason);
    struct term *active = *api.current;
    CettaTerminalStatus status;
    if (action == EXPAND) {
        /* Literal text needs no cursor or terminal database entry. */
        status = expand(pool, text, x, value);
    } else if (!ready) {
        status = CETTA_TERMINAL_UNKNOWN;
    } else if (action == CURSOR) {
        const char *move = api.string("cm", NULL);
        const char *sequence = move ? api.cursor(move, x, y) : NULL;
        status = sequence ? expand(pool, sequence, 1, value) : CETTA_TERMINAL_ABSENT;
    } else {
        status = lookup(pool, text, kind, value);
    }
    if (active != previous) {
        if (previous)
            api.select(previous);
        if (active)
            api.release(active);
    }
    pthread_mutex_unlock(&lock);
    return status;
}

CettaTerminalStatus cetta_terminal_capability(Arena *pool, const char *terminal,
    const char *name, CettaTerminalKind kind, CettaTerminalValue *value) {
    return perform(pool, terminal, LOOKUP, name, kind, 0, 0, value);
}

CettaTerminalStatus cetta_terminal_cursor(Arena *pool, const char *terminal,
    int x, int y, CettaTerminalValue *value) {
    return perform(pool, terminal, CURSOR, NULL, CETTA_CAP_STRING, x, y, value);
}

CettaTerminalStatus cetta_terminal_expand(Arena *pool, const char *terminal,
    const char *text, int affected, CettaTerminalValue *value) {
    return perform(pool, terminal, EXPAND, text, CETTA_CAP_STRING, affected, 0, value);
}
