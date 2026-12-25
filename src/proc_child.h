#ifndef CETTA_PROC_CHILD_H
#define CETTA_PROC_CHILD_H

/* Shared fork/exec child setup (from cetta-ours adb22e32). Call with signals
 * blocked. No allocation or inherited host callbacks here; descriptors may
 * alias standard streams. */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <signal.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/syscall.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif

enum {
    CETTA_PROC_CHILD_STDIO = 1, CETTA_PROC_CHILD_CWD = 2,
    CETTA_PROC_CHILD_EXEC = 3, CETTA_PROC_CHILD_FDS = 4,
    CETTA_PROC_CHILD_SIGNALS = 5, CETTA_PROC_CHILD_GROUP = 6
};

static inline int cetta_proc_child_cloexec(void) {
#if defined(SYS_close_range) && !defined(CETTA_PROC_NO_CLOSE_RANGE)
    if (!syscall(SYS_close_range, 3u, ~0u, 4u /* CLOSE_RANGE_CLOEXEC */)) return 0;
#endif
    /* Older kernels or syscall filters: enumerate the child's own, stable
     * descriptor table, not the concurrently changing parent's. getdents64
     * avoids libc directory allocation after fork. Refuse exec on failure;
     * a guessed upper bound can leak descriptors above a lowered rlimit. */
    int directory = open("/proc/self/fd", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (directory < 0) return -1;
    struct Entry {
        uint64_t ino;
        int64_t offset;
        unsigned short length;
        unsigned char type;
        char name[];
    };
    union { uint64_t align; unsigned char bytes[4096]; } buffer;
    int error = 0;
    for (;;) {
        long count = syscall(SYS_getdents64, directory, buffer.bytes, sizeof buffer.bytes);
        if (count < 0) { if (errno == EINTR) continue; error = errno; break; }
        if (!count) break;
        for (size_t at = 0; at < (size_t)count;) {
            struct Entry *entry = (struct Entry *)(void *)(buffer.bytes + at);
            size_t prefix = offsetof(struct Entry, name);
            if ((size_t)count - at <= prefix || entry->length <= prefix ||
                entry->length > (size_t)count - at) { error = EIO; break; }
            size_t i = 0, room = entry->length - prefix;
            unsigned fd = 0;
            while (i < room && entry->name[i] >= '0' && entry->name[i] <= '9') {
                unsigned digit = (unsigned)(entry->name[i++] - '0');
                if (fd > ((unsigned)INT_MAX - digit) / 10u) { error = EIO; break; }
                fd = fd * 10u + digit;
            }
            if (error) break;
            if (i && i < room && !entry->name[i] && fd >= 3u &&
                fcntl((int)fd, F_SETFD, FD_CLOEXEC) < 0) { error = errno; break; }
            at += entry->length;
        }
        if (error) break;
    }
    close(directory);
    if (error) { errno = error; return -1; }
    return 0;
}

static inline _Noreturn void cetta_proc_child_stop(int fd, int stage, int error) {
    int report[2] = {stage, error};
    ssize_t count;
    do count = write(fd, report, sizeof report); while (count < 0 && errno == EINTR);
    _exit(127);
}

/* The kernel kills this child with SIGKILL when the thread that forked it
 * ends: a caller forks from a thread that outlives the child, or from the
 * main thread, whose end is the engine's. A parent that ended before the
 * request took effect is caught by the check after it: the child stops
 * before exec. Without the request (other systems) nothing changes. */
static inline void cetta_proc_child_die_with_parent(pid_t parent, int report) {
#ifdef __linux__
    if (prctl(PR_SET_PDEATHSIG, SIGKILL))
        cetta_proc_child_stop(report, CETTA_PROC_CHILD_SIGNALS, errno);
    if (getppid() != parent)
        cetta_proc_child_stop(report, CETTA_PROC_CHILD_SIGNALS, ESRCH);
#else
    (void)parent; (void)report;
#endif
}

enum { CETTA_PROC_SAME_GROUP = 0, CETTA_PROC_NEW_GROUP = 1, CETTA_PROC_NEW_SESSION = 2 };

/* CETTA_PROC_NEW_GROUP puts the child in a process group of its own, so its
 * owner can signal the whole tree; CETTA_PROC_NEW_SESSION makes it lead a
 * session of its own as well, apart from the caller's terminal;
 * CETTA_PROC_SAME_GROUP keeps it in the caller's group, where it sees the
 * caller's terminal signals, as a plain fork does. */
static inline _Noreturn void cetta_proc_child_exec_group_fds(const char *program,
        char *const argv[], char *const env[], const char *cwd,
        int in, int out, int err, int report, int new_group,
        int pass3, int pass4) {
    int private_minimum = pass3 >= 0 || pass4 >= 0 ? 5 : 3;
    if (report < private_minimum) {
        int moved = fcntl(report, F_DUPFD_CLOEXEC, private_minimum);
        if (moved < 0) cetta_proc_child_stop(report, CETTA_PROC_CHILD_STDIO, errno);
        report = moved;
    }
    /* Preserve pass-through sources before either target can overwrite one.
     * The descriptor sweep below marks every source close-on-exec; dup2 then
     * publishes only the two explicitly requested descriptors. */
    if (pass3 >= 0 && pass3 < 5) {
        int moved = fcntl(pass3, F_DUPFD_CLOEXEC, 5);
        if (moved < 0) cetta_proc_child_stop(report, CETTA_PROC_CHILD_FDS, errno);
        pass3 = moved;
    }
    if (pass4 >= 0 && pass4 < 5) {
        int moved = fcntl(pass4, F_DUPFD_CLOEXEC, 5);
        if (moved < 0) cetta_proc_child_stop(report, CETTA_PROC_CHILD_FDS, errno);
        pass4 = moved;
    }
    if (new_group == CETTA_PROC_NEW_SESSION ? setsid() < 0 : new_group && setpgid(0, 0))
        cetta_proc_child_stop(report, CETTA_PROC_CHILD_GROUP, errno);
    struct sigaction standard = {.sa_handler = SIG_DFL};
    sigemptyset(&standard.sa_mask);
    for (int sig = 1; sig < NSIG; ++sig) {
        if (sig == SIGKILL || sig == SIGSTOP) continue;
        if (sigaction(sig, &standard, NULL) && errno != EINVAL)
            cetta_proc_child_stop(report, CETTA_PROC_CHILD_SIGNALS, errno);
    }
    /* Preserve every source before dup2 can replace a reused standard FD. */
    if (out < 3) out = fcntl(out, F_DUPFD_CLOEXEC, 3);
    if (err < 3) err = fcntl(err, F_DUPFD_CLOEXEC, 3);
    if (in < 0) in = open("/dev/null", O_RDONLY | O_CLOEXEC);
    if (in >= 0 && in < 3) in = fcntl(in, F_DUPFD_CLOEXEC, 3);
    if (in < 0 || out < 0 || err < 0 || dup2(in, 0) < 0 || dup2(out, 1) < 0 || dup2(err, 2) < 0 ||
        fcntl(0, F_SETFD, 0) < 0 || fcntl(1, F_SETFD, 0) < 0 || fcntl(2, F_SETFD, 0) < 0)
        cetta_proc_child_stop(report, CETTA_PROC_CHILD_STDIO, errno);
    if (cetta_proc_child_cloexec()) cetta_proc_child_stop(report, CETTA_PROC_CHILD_FDS, errno);
    if ((pass3 >= 0 &&
         (dup2(pass3, 3) < 0 || fcntl(3, F_SETFD, 0) < 0)) ||
        (pass4 >= 0 &&
         (dup2(pass4, 4) < 0 || fcntl(4, F_SETFD, 0) < 0))) {
        cetta_proc_child_stop(report, CETTA_PROC_CHILD_FDS, errno);
    }
    if (chdir(cwd)) cetta_proc_child_stop(report, CETTA_PROC_CHILD_CWD, errno);
    sigset_t empty;
    sigemptyset(&empty);
    if (sigprocmask(SIG_SETMASK, &empty, NULL))
        cetta_proc_child_stop(report, CETTA_PROC_CHILD_SIGNALS, errno);
    execve(program, argv, env);
    cetta_proc_child_stop(report, CETTA_PROC_CHILD_EXEC, errno);
}

static inline _Noreturn void cetta_proc_child_exec_group(const char *program,
        char *const argv[], char *const env[], const char *cwd,
        int in, int out, int err, int report, int new_group) {
    cetta_proc_child_exec_group_fds(
        program, argv, env, cwd, in, out, err, report, new_group, -1, -1);
}

static inline _Noreturn void cetta_proc_child_exec_scoped(const char *program,
        char *const argv[], char *const env[], const char *cwd,
        int in, int out, int err, int report, int owner, int receipt) {
    cetta_proc_child_exec_group_fds(
        program, argv, env, cwd, in, out, err, report, 1, owner, receipt);
}

static inline _Noreturn void cetta_proc_child_exec(const char *program,
        char *const argv[], char *const env[], const char *cwd,
        int in, int out, int err, int report) {
    cetta_proc_child_exec_group(program, argv, env, cwd, in, out, err, report, 1);
}

static inline bool cetta_proc_find_program(const char *name, char *out,
                                 size_t out_size) {
    if (strchr(name, '/')) {
        int n = snprintf(out, out_size, "%s", name);
        return n > 0 && (size_t)n < out_size && access(out, X_OK) == 0;
    }
    const char *path = getenv("PATH");
    if (!path || !*path)
        path = "/usr/local/bin:/usr/bin:/bin";
    for (const char *entry = path;;) {
        const char *colon = strchr(entry, ':');
        size_t length = colon ? (size_t)(colon - entry) : strlen(entry);
        int n = length
            ? snprintf(out, out_size, "%.*s/%s", (int)length, entry, name)
            : snprintf(out, out_size, "./%s", name);
        if (n > 0 && (size_t)n < out_size && access(out, X_OK) == 0)
            return true;
        if (!colon)
            return false;
        entry = colon + 1;
    }
}

/* The caller owns all descriptors and the child. An exec closes the
 * close-on-exec report descriptor. */
static inline pid_t cetta_proc_spawn_child(const char *program, char *const argv[],
        char *const env[], const char *cwd, int in, int out, int err, int report,
        int new_group) {
    sigset_t blocked, previous;
    sigfillset(&blocked);
    int rc = pthread_sigmask(SIG_SETMASK, &blocked, &previous);
    if (rc) { errno = rc; return -1; }
    pid_t pid = fork();
    if (pid == 0)
        cetta_proc_child_exec_group(program, argv, env, cwd ? cwd : ".",
                                    in, out, err, report, new_group);
    pthread_sigmask(SIG_SETMASK, &previous, NULL);
    return pid;
}

#endif
