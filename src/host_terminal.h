#ifndef CETTA_HOST_TERMINAL_H
#define CETTA_HOST_TERMINAL_H

#include "atom.h"
#include <termios.h>

/* Terminal operations belong to the host. A language chooses its input
 * descriptor and where to send the expanded bytes. No language callback
 * runs while the terminal description is selected. */
bool cetta_terminal_dimensions(int fd, unsigned *rows, unsigned *columns);
bool cetta_terminal_single_key(int fd, struct termios *saved);
bool cetta_terminal_restore(int fd, const struct termios *saved);

typedef enum {
    CETTA_TERMINAL_OK,
    CETTA_TERMINAL_UNSUPPORTED,
    CETTA_TERMINAL_UNKNOWN,
    CETTA_TERMINAL_ABSENT,
    CETTA_TERMINAL_MEMORY,
    CETTA_TERMINAL_IO
} CettaTerminalStatus;

typedef enum {
    CETTA_CAP_NUMBER, CETTA_CAP_BOOL, CETTA_CAP_STRING
} CettaTerminalKind;

/* A returned byte sequence lives in the supplied arena. Its length
 * includes any padding bytes produced by the terminal library. */
typedef struct {
    const unsigned char *bytes;
    size_t length;
    int number;
} CettaTerminalValue;

CettaTerminalStatus cetta_terminal_capability(Arena *, const char *terminal,
    const char *name, CettaTerminalKind kind, CettaTerminalValue *);
CettaTerminalStatus cetta_terminal_cursor(Arena *, const char *terminal,
    int x, int y, CettaTerminalValue *);
CettaTerminalStatus cetta_terminal_expand(Arena *, const char *terminal,
    const char *text, int affected, CettaTerminalValue *);

#endif
