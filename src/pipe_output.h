#ifndef CETTA_PIPE_OUTPUT_H
#define CETTA_PIPE_OUTPUT_H

#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdbool.h>
#include <stdio.h>
#include <time.h>

/* A library cannot install a process-wide SIGPIPE disposition. Mask the
 * signal in this writer only. Leave a caller's pending signal alone. */
typedef enum {
    CETTA_PIPE_WRITE, CETTA_PIPE_WRITE_FLUSH, CETTA_PIPE_FLUSH, CETTA_PIPE_CLOSE
} CettaPipeAction;

static inline int cetta_pipe_output(FILE *file, CettaPipeAction action,
                                    const char *data, size_t length) {
    sigset_t blocked, previous, pending;
    sigemptyset(&blocked);
    sigaddset(&blocked, SIGPIPE);
    int error = pthread_sigmask(SIG_BLOCK, &blocked, &previous);
    if (error)
        return error;
    bool held = sigpending(&pending) != 0 || sigismember(&pending, SIGPIPE);
    errno = 0;
    if (action == CETTA_PIPE_CLOSE) {
        if (fclose(file))
            error = errno ? errno : EIO;
    } else if ((data && fwrite(data, 1, length, file) != length) ||
               (action != CETTA_PIPE_WRITE && fflush(file)) || ferror(file))
        error = errno ? errno : EIO;
    if (error == EPIPE && !held) {
        struct timespec now = {0};
        while (sigtimedwait(&blocked, NULL, &now) < 0 && errno == EINTR) {}
    }
    int restored = pthread_sigmask(SIG_SETMASK, &previous, NULL);
    return error ? error : restored;
}

#endif
