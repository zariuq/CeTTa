#define _GNU_SOURCE
#include "proof_worker.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

void proof_worker_close(ProofWorker *w, bool terminate) {
    if (w->input) {
        shutdown(fileno(w->input), SHUT_RDWR);
        fclose(w->input);
        w->input = NULL;
    }
    if (w->pid > 0) {
        if (terminate) kill(w->pid, SIGTERM);
        while (waitpid(w->pid, NULL, 0) < 0 && errno == EINTR) {}
        w->pid = 0;
    }
    free(w->line);
    w->line = NULL;
    w->capacity = 0;
}

static bool read_reply(ProofWorker *w) {
    ssize_t n = getline(&w->line, &w->capacity, w->input);
    if (n <= 0 || w->line[n-1] != '\n' || memchr(w->line, 0, (size_t)n)) return false;
    w->line[n-1] = 0;
    return true;
}

bool proof_worker_exchange(ProofWorker *w, const char *text, size_t length) {
    if (!w->input) return false;
    while (length) {
        ssize_t n = send(fileno(w->input), text, length, MSG_NOSIGNAL);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        text += n;
        length -= (size_t)n;
    }
    if (!length && read_reply(w)) return true;
    proof_worker_close(w, true);
    return false;
}

bool proof_worker_open(ProofWorker *w, const char *program, char *const argv[]) {
    int fd[2];
    if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, fd)) return false;
    for (size_t i = 0; i < 2; ++i) {
        if (fd[i] <= STDERR_FILENO) {
            int replacement = fcntl(fd[i], F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
            if (replacement < 0) { close(fd[0]); close(fd[1]); return false; }
            close(fd[i]);
            fd[i] = replacement;
        }
    }
    posix_spawn_file_actions_t act;
    if (posix_spawn_file_actions_init(&act)) { close(fd[0]); close(fd[1]); return false; }
    int e = posix_spawn_file_actions_adddup2(&act, fd[1], STDIN_FILENO);
    if (!e) e = posix_spawn_file_actions_adddup2(&act, fd[1], STDOUT_FILENO);
    if (!e) e = posix_spawn_file_actions_addclose(&act, fd[0]);
    if (!e) e = posix_spawn_file_actions_addclose(&act, fd[1]);
    pid_t pid;
    if (!e) e = posix_spawnp(&pid, program, &act, NULL, argv, environ);
    posix_spawn_file_actions_destroy(&act);
    close(fd[1]);
    if (e) { close(fd[0]); return false; }
    w->pid = pid;
    w->input = fdopen(fd[0], "r");
    if (!w->input) close(fd[0]);
    if (w->input && read_reply(w) && !strcmp(w->line, "READY 1")) return true;
    proof_worker_close(w, true);
    return false;
}
