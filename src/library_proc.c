#define _GNU_SOURCE
#include "shared_transition.h"
#include "library_proc.h"
#include "library_proc_run.h"
#include "library.h"
#include "eval.h"
#include "../native/process_scope_v1.h"
#include "proc_child.h"
#include "utf8.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <spawn.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;

#if defined(__GLIBC__)
#if __GLIBC_PREREQ(2, 34)
#define CETTA_PROC_HAS_SPAWN_ACTIONS 1
#endif
#endif

typedef struct {
    unsigned char *bytes;
    size_t kept, capacity;
    uint64_t observed, delivered;
    bool eof;
} ProcCapture;

typedef struct {
    pthread_t thread;
    pthread_mutex_t lock;
    pthread_cond_t changed;
    bool started, launched, done, consumed, cancel;
    int wake[2];
    char **argv, **env;
    char *cwd, *program;
    unsigned char *input;
    size_t input_len, input_written, limit;
    size_t input_size, input_offset, input_capacity;
    bool streaming, input_closed, input_ended;
    bool sensitive_env;
    uint64_t timeout_ms;
    int launch_error, host_error, wait_status;
    const char *launch_stage;
    bool waited, timed_out, cancelled, owned_tree;
    /* run: the tree is released when the command exits by itself. detached:
     * the child leads a session of its own and outlives its handle;
     * orphaned: its handle is gone and this job's thread frees it. */
    bool release_on_exit, detached, orphaned;
    bool caller_group;      /* (group caller): the child stays in the caller's group */
    ProcCapture output[2];
    /* Standard input, output and error: a pipe of the job's own (input
     * bytes, captured output), the caller's descriptor, or /dev/null. */
    enum { PROC_STDIO_PIPE, PROC_STDIO_INHERIT, PROC_STDIO_NULL } stdio[3];
} ProcJob;

static uint64_t monotonic_ms(void) {
    struct timespec value;
    clock_gettime(CLOCK_MONOTONIC, &value);
    return (uint64_t)value.tv_sec * 1000u + (uint64_t)value.tv_nsec / 1000000u;
}

static bool bytes_arg(Atom *value, const char **bytes, size_t *length) {
    if (!value || value->kind != ATOM_GROUNDED || value->ground.gkind != GV_STRING)
        return false;
    *bytes = value->ground.sval;
    *length = atom_string_len(value);
    return true;
}

static char *text_copy(Atom *value) {
    const char *bytes;
    size_t length;
    if (!bytes_arg(value, &bytes, &length) || memchr(bytes, 0, length)) {
        errno = EINVAL; return NULL;
    }
    return strndup(bytes, length);
}

static Atom *failed(Arena *arena, const char *kind, const char *message) {
    return atom_expr3(arena, atom_symbol(arena, "proc:failed"),
        atom_symbol(arena, kind), atom_string(arena, message));
}

static void free_vector(char **values) {
    if (!values) return;
    for (size_t i = 0; values[i]; i++) free(values[i]);
    free(values);
}

static bool cancelled(ProcJob *job) {
    pthread_mutex_lock(&job->lock);
    bool value = job->cancel;
    pthread_mutex_unlock(&job->lock);
    return value;
}

static void wake_job(ProcJob *job) {
    unsigned char wake = 1;
    ssize_t count;
    do count = write(job->wake[1], &wake, 1); while (count < 0 && errno == EINTR);
    /* A full nonblocking pipe is already a wakeup; polling also checks the
     * cancellation flag. No byte delivery is claimed by this notification. */
}

static int owned_pipe(int descriptors[2], int flags) {
    /* A closed standard descriptor may be reused transiently by pipe2.
     * Standard FILE writes take these same stream locks, so they cannot
     * accidentally publish into an internal pipe before it is relocated. */
    flockfile(stdout);
    flockfile(stderr);
    int status = pipe2(descriptors, flags);
    if (status) goto done;
    for (int i = 0; i < 2; i++) {
        if (descriptors[i] >= 3) continue;
        int moved = fcntl(descriptors[i], F_DUPFD_CLOEXEC, 3);
        if (moved < 0) { status = -1; goto failed; }
        close(descriptors[i]); descriptors[i] = moved;
    }
    goto done;
failed: {
    int saved_error = errno;
    for (int i = 0; i < 2; i++) {
        close(descriptors[i]); descriptors[i] = -1;
    }
    errno = saved_error;
}
done: {
    int saved_error = errno;
    funlockfile(stderr);
    funlockfile(stdout);
    errno = saved_error;
    return status;
}
}

static void free_job(ProcJob *job) {
    for (int i = 0; i < 2; i++) {
        if (job->wake[i] >= 0) close(job->wake[i]);
        free(job->output[i].bytes);
    }
    free_vector(job->argv);
    if (job->sensitive_env && job->env) for (size_t i = 0; job->env[i]; ++i) {
        volatile unsigned char *at = (volatile unsigned char *)job->env[i];
        while (*at) *at++ = 0;
    }
    free_vector(job->env);
    free(job->cwd); free(job->program); free(job->input);
    pthread_cond_destroy(&job->changed);
    pthread_mutex_destroy(&job->lock);
    free(job);
}

static void stop_job(void *resource) {
    ProcJob *job = resource;
    if (!job) return;
    if (job->started) {
        pthread_mutex_lock(&job->lock);
        if (job->detached && !job->done) {
            /* A detached child outlives its handle: the job's thread goes on
             * reaping it, and frees the job once it has. */
            pthread_t thread = job->thread;
            job->orphaned = true;
            pthread_mutex_unlock(&job->lock);
            pthread_detach(thread);
            return;
        }
        if (!job->detached) job->cancel = true;
        pthread_mutex_unlock(&job->lock);
        wake_job(job);
        pthread_join(job->thread, NULL);
    }
    free_job(job);
}

static bool capture(ProcJob *job, ProcCapture *out, const unsigned char *bytes, size_t size) {
    if (size > INT64_MAX - out->observed) return false;
    out->observed += size;
    size_t keep = size;
    if (job->limit && keep > job->limit - out->kept) keep = job->limit - out->kept;
    if (keep > SIZE_MAX - out->kept) return false;
    size_t needed = out->kept + keep;
    if (needed > UINT32_MAX) return false; /* Atom strings have a 32-bit length. */
    if (needed > out->capacity) {
        size_t capacity = out->capacity ? out->capacity : 4096u;
        while (capacity < needed && capacity <= SIZE_MAX / 2u) capacity *= 2u;
        if (capacity < needed) capacity = needed;
        if (job->streaming && capacity > job->limit) capacity = job->limit;
        unsigned char *next = realloc(out->bytes, capacity);
        if (!next) return false;
        out->bytes = next; out->capacity = capacity;
    }
    if (keep) memcpy(out->bytes + out->kept, bytes, keep);
    out->kept = needed;
    return true;
}

static void drain(ProcJob *job, int *fd, ProcCapture *out) {
    unsigned char bytes[16384];
    /* Bound each turn so an unending writer cannot starve deadline checks. */
    for (unsigned turn = 0; turn < 16u && *fd >= 0; turn++) {
        /* Streaming readers consume under this same lock. A full queue
         * stops reading the pipe: it must never silently discard a reply. */
        if (job->streaming) pthread_mutex_lock(&job->lock);
        size_t room = sizeof bytes;
        if (job->streaming && room > job->limit - out->kept)
            room = job->limit - out->kept;
        if (!room) { pthread_mutex_unlock(&job->lock); return; }
        ssize_t size = read(*fd, bytes, room);
        int error = errno;
        if (size > 0) {
            if (!capture(job, out, bytes, (size_t)size)) job->host_error = ENOMEM;
        } else if (!size) {
            out->eof = true; close(*fd); *fd = -1;
        } else if (error != EINTR && error != EAGAIN && error != EWOULDBLOCK) {
            job->host_error = error; close(*fd); *fd = -1;
        }
        if (job->streaming) {
            if (size >= 0) pthread_cond_broadcast(&job->changed);
            pthread_mutex_unlock(&job->lock);
        }
        if (job->host_error || (size < 0 && error != EINTR)) return;
    }
}

static void kill_owned(pid_t pid) {
    /* Process-group membership is the guarantee; descendants may leave it. */
    (void)kill(-pid, SIGKILL);
    (void)kill(pid, SIGKILL);
}

static void *execute(void *resource) {
    ProcJob *job = resource;
    int input[2] = {-1,-1}, output[2][2] = {{-1,-1},{-1,-1}};
    int owner[2] = {-1,-1}, receipt[2] = {-1,-1};
    int report[2] = {-1,-1};
    int null_device = -1;
    pid_t pid = -1;
    if (cancelled(job)) { job->cancelled = true; goto finish; }
    if ((job->stdio[0] == PROC_STDIO_PIPE && owned_pipe(input, O_CLOEXEC)) ||
        (job->stdio[1] == PROC_STDIO_PIPE && owned_pipe(output[0], O_CLOEXEC)) ||
        (job->stdio[2] == PROC_STDIO_PIPE && owned_pipe(output[1], O_CLOEXEC))) {
        job->launch_error = errno; job->launch_stage = "pipe"; goto finish;
    }
    if ((job->stdio[1] == PROC_STDIO_NULL || job->stdio[2] == PROC_STDIO_NULL) &&
        (null_device = open("/dev/null", O_WRONLY | O_CLOEXEC)) < 0) {
        job->launch_error = errno; job->launch_stage = "null-device"; goto finish;
    }
    /* The child's standard descriptors, and its process group: its own unless
     * (group caller) keeps it in the caller's, as a foreground job that reads
     * the caller's terminal must be; a background group reading the terminal
     * is stopped by it. A detached child leads a session of its own. */
    int in = job->stdio[0] == PROC_STDIO_INHERIT ? STDIN_FILENO : input[0];
    int out = job->stdio[1] == PROC_STDIO_PIPE ? output[0][1]
        : job->stdio[1] == PROC_STDIO_INHERIT ? STDOUT_FILENO : null_device;
    int err = job->stdio[2] == PROC_STDIO_PIPE ? output[1][1]
        : job->stdio[2] == PROC_STDIO_INHERIT ? STDERR_FILENO : null_device;
    int new_group = job->detached ? 2 : !job->caller_group;
    if (job->owned_tree &&
        (owned_pipe(owner, O_CLOEXEC) ||
         owned_pipe(receipt, O_CLOEXEC | O_NONBLOCK))) {
        job->launch_error = errno; job->launch_stage = "scope-pipe"; goto finish;
    }
#if defined(CETTA_PROC_HAS_SPAWN_ACTIONS) && !defined(CETTA_PROC_FORK_SPAWN)
    posix_spawn_file_actions_t actions;
    posix_spawnattr_t attributes;
    int error = posix_spawn_file_actions_init(&actions);
    if (error) { job->launch_error = error; job->launch_stage = "spawn-actions"; goto finish; }
    error = posix_spawnattr_init(&attributes);
    if (error) {
        posix_spawn_file_actions_destroy(&actions);
        job->launch_error = error; job->launch_stage = "spawn-attributes"; goto finish;
    }
    sigset_t empty, defaults;
    sigemptyset(&empty); sigfillset(&defaults);
#define SPAWN_STEP(operation) do { if (!error) error = (operation); } while (0)
    SPAWN_STEP(posix_spawnattr_setflags(&attributes,
        (new_group == 2 ? POSIX_SPAWN_SETSID : new_group ? POSIX_SPAWN_SETPGROUP : 0) |
        POSIX_SPAWN_SETSIGMASK | POSIX_SPAWN_SETSIGDEF));
    if (new_group == 1) SPAWN_STEP(posix_spawnattr_setpgroup(&attributes, 0));
    SPAWN_STEP(posix_spawnattr_setsigmask(&attributes, &empty));
    SPAWN_STEP(posix_spawnattr_setsigdefault(&attributes, &defaults));
    SPAWN_STEP(posix_spawn_file_actions_addchdir_np(&actions, job->cwd));
    /* An inherited descriptor is already in place. */
    if (in != STDIN_FILENO) SPAWN_STEP(posix_spawn_file_actions_adddup2(&actions, in, STDIN_FILENO));
    if (out != STDOUT_FILENO) SPAWN_STEP(posix_spawn_file_actions_adddup2(&actions, out, STDOUT_FILENO));
    if (err != STDERR_FILENO) SPAWN_STEP(posix_spawn_file_actions_adddup2(&actions, err, STDERR_FILENO));
    if (job->owned_tree) {
        SPAWN_STEP(posix_spawn_file_actions_adddup2(&actions, owner[0], 3));
        SPAWN_STEP(posix_spawn_file_actions_adddup2(&actions, receipt[1], 4));
    }
    SPAWN_STEP(posix_spawn_file_actions_addclosefrom_np(&actions, job->owned_tree ? 5 : 3));
    SPAWN_STEP(posix_spawn(&pid, job->program, &actions, &attributes, job->argv, job->env));
#undef SPAWN_STEP
    posix_spawnattr_destroy(&attributes);
    posix_spawn_file_actions_destroy(&actions);
    if (error) { job->launch_error = error; job->launch_stage = "spawn"; goto finish; }
    if (job->owned_tree) {
        close(owner[0]); owner[0] = -1;
        close(receipt[1]); receipt[1] = -1;
    }
#else
    /* Reuse the owned fork/exec setup where spawn actions are unavailable,
     * without enumerating a concurrently changing parent FD table. */
    if (owned_pipe(report, O_CLOEXEC | O_NONBLOCK)) {
        job->launch_error = errno; job->launch_stage = "pipe"; goto finish;
    }
    sigset_t blocked, previous;
    sigfillset(&blocked);
    int error = pthread_sigmask(SIG_SETMASK, &blocked, &previous);
    if (error) { job->launch_error = error; job->launch_stage = "spawn-signals"; goto finish; }
    pid = fork();
    if (!pid) {
        if (job->owned_tree) {
            cetta_proc_child_exec_group_fds(
                job->program, job->argv, job->env, job->cwd,
                in, out, err, report[1], new_group, owner[0], receipt[1]);
        }
        cetta_proc_child_exec_group(
            job->program, job->argv, job->env, job->cwd,
            in, out, err, report[1], new_group);
    }
    int fork_error = errno;
    (void)pthread_sigmask(SIG_SETMASK, &previous, NULL);
    if (pid < 0) { job->launch_error = fork_error; job->launch_stage = "fork"; goto finish; }
    close(report[1]); report[1] = -1;
    if (job->owned_tree) {
        close(owner[0]); owner[0] = -1;
        close(receipt[1]); receipt[1] = -1;
    }
#endif
    pthread_mutex_lock(&job->lock);
    job->launched = true;
    pthread_cond_broadcast(&job->changed);
    pthread_mutex_unlock(&job->lock);
    if (input[0] >= 0) { close(input[0]); input[0] = -1; }
    for (int i = 0; i < 2; i++) if (output[i][1] >= 0) { close(output[i][1]); output[i][1] = -1; }
    if (null_device >= 0) { close(null_device); null_device = -1; }
    if (input[1] >= 0 && fcntl(input[1], F_SETFL, O_NONBLOCK) < 0) job->host_error = errno;
    for (int i = 0; i < 2; i++)
        if (output[i][0] >= 0 && fcntl(output[i][0], F_SETFL, O_NONBLOCK) < 0) job->host_error = errno;
    /* SIGPIPE is blocked only in this owner; child defaults were restored. */
    sigset_t broken;
    sigemptyset(&broken); sigaddset(&broken, SIGPIPE);
    pthread_sigmask(SIG_BLOCK, &broken, NULL);
    bool child_exited = false;
    /* Child exit wakes the loop at once, as in library_proc_run.c. Without
     * a pidfd, the 20 ms tick still bounds the wait, as before. */
    int exited_fd = -1;
#ifdef SYS_pidfd_open
    exited_fd = (int)syscall(SYS_pidfd_open, pid, 0);
#endif
    uint64_t started = monotonic_ms();
    while (!child_exited || output[0][0] >= 0 || output[1][0] >= 0) {
        if (cancelled(job)) { job->cancelled = true; break; }
        if (job->timeout_ms && monotonic_ms() - started >= job->timeout_ms) { job->timed_out = true; break; }
        if (job->host_error) break;
        pthread_mutex_lock(&job->lock);
        bool input_ready = job->input_offset < job->input_size;
        if (input[1] >= 0 && !input_ready && job->input_closed) {
            close(input[1]); input[1] = -1; job->input_ended = true;
        }
        int readable[2];
        for (int i = 0; i < 2; i++)
            readable[i] = job->streaming && job->output[i].kept == job->limit ? -1 : output[i][0];
        pthread_mutex_unlock(&job->lock);
        struct pollfd fds[5] = {{job->wake[0], POLLIN, 0},
            {input_ready ? input[1] : -1, POLLOUT, 0},
            {readable[0], POLLIN, 0}, {readable[1], POLLIN, 0},
            {child_exited ? -1 : exited_fd, POLLIN, 0}};
        /* A pidfd reports the exit and the wakeup pipe a cancellation, so
         * without a deadline nothing needs a tick; a detached child may live
         * for days. */
        int ready = poll(fds, 5, exited_fd >= 0 && !job->timeout_ms ? -1 : 20);
        if (ready < 0 && errno != EINTR) { job->host_error = errno; break; }
        if (fds[0].revents & POLLIN) {
            unsigned char notifications[64];
            while (read(job->wake[0], notifications, sizeof notifications) > 0) {}
        }
        if (input[1] >= 0 && (fds[1].revents & (POLLOUT | POLLHUP | POLLERR))) {
            pthread_mutex_lock(&job->lock);
            size_t remaining = job->input_size - job->input_offset;
            if (remaining > 16384u) remaining = 16384u;
            ssize_t count = write(input[1], job->input + job->input_offset, remaining);
            if (count > 0) {
                job->input_offset += (size_t)count;
                job->input_written += (size_t)count;
                if (job->input_offset == job->input_size)
                    job->input_offset = job->input_size = 0;
            }
            else if (count < 0 && errno != EINTR && errno != EAGAIN) {
                if (errno != EPIPE) job->host_error = errno;
                close(input[1]); input[1] = -1; job->input_ended = true;
            }
            pthread_mutex_unlock(&job->lock);
        }
        for (int i = 0; i < 2; i++) if (output[i][0] >= 0) drain(job, &output[i][0], &job->output[i]);
        if (!child_exited) {
            /* Observe without reaping: the child's PID remains reserved
             * while its group may still own capture writers. A deadline
             * must never signal a numerically reused, unrelated PID. */
            siginfo_t observation = {0};
            int observed = waitid(P_PID, (id_t)pid, &observation, WEXITED | WNOHANG | WNOWAIT);
            if (!observed && observation.si_pid == pid) child_exited = true;
            else if (observed < 0 && errno != EINTR) { job->host_error = errno; break; }
        }
    }
    if (exited_fd >= 0) close(exited_fd);
    if (job->owned_tree) {
        /* Pipe revocation covers parent death too, including death before
         * the supervisor starts. No parent-PID or startup-signal race. */
        close(owner[1]); owner[1] = -1;
    } else if (job->cancelled || job->timed_out || job->host_error) kill_owned(pid);
    if (!job->waited) {
        pid_t waited;
        do waited = waitpid(pid, &job->wait_status, 0); while (waited < 0 && errno == EINTR);
        job->waited = waited == pid;
        if (!job->waited && !job->host_error) job->host_error = errno;
    }
    if (report[0] >= 0 && job->waited) {
        /* Read only after reaping, never wait for EOF: another concurrent
         * fork may have inherited a writer. The child's report is atomic. */
        int stopped[2];
        ssize_t count;
        do count = read(report[0], stopped, sizeof stopped); while (count < 0 && errno == EINTR);
        if (count == (ssize_t)sizeof stopped) {
            job->launch_error = stopped[1]; job->launch_stage = "spawn";
        } else if ((count < 0 && errno != EAGAIN) || count > 0) job->host_error = EIO;
    }
    if (job->owned_tree && job->waited &&
        !job->launch_error && !job->host_error) {
        CettaProcessScopeReceiptV1 value;
        size_t received = 0;
        while (received < sizeof value) {
            ssize_t count = read(receipt[0], (char *)&value + received, sizeof value - received);
            if (count > 0) received += (size_t)count;
            else if (count < 0 && errno == EINTR) continue;
            else break;
        }
        if (received == sizeof value && value.magic == CETTA_PROCESS_SCOPE_MAGIC_V1 &&
            WIFEXITED(job->wait_status) && WEXITSTATUS(job->wait_status) == 0) {
            job->wait_status = value.wait_status;
            if (value.launch_error) { job->launch_error = value.launch_error; job->launch_stage = "exec"; }
            if (value.host_error && !job->host_error) job->host_error = value.host_error;
        } else if (!job->host_error) job->host_error = EPROTO;
    }
    for (int i = 0; i < 2; i++) if (output[i][0] >= 0) drain(job, &output[i][0], &job->output[i]);
finish:
    if (null_device >= 0) close(null_device);
    for (int i = 0; i < 2; i++) {
        if (report[i] >= 0) close(report[i]);
        if (input[i] >= 0) close(input[i]);
        if (owner[i] >= 0) close(owner[i]);
        if (receipt[i] >= 0) close(receipt[i]);
        for (int j = 0; j < 2; j++) if (output[i][j] >= 0) close(output[i][j]);
    }
    pthread_mutex_lock(&job->lock);
    job->input_ended = true;
    job->done = true;
    bool orphaned = job->orphaned;
    pthread_cond_broadcast(&job->changed);
    pthread_mutex_unlock(&job->lock);
    if (orphaned) free_job(job);
    return NULL;
}

static char *join_path(const char *base, const char *part) {
    if (*part == '/') return strdup(part);
    size_t length = strlen(base) + strlen(part) + 2u;
    char *result = malloc(length);
    if (result) snprintf(result, length, "%s/%s", base, part);
    return result;
}

static char *resolve_program(ProcJob *job) {
    if (strchr(job->argv[0], '/')) return join_path(job->cwd, job->argv[0]);
    const char *path = "/bin:/usr/bin";
    for (size_t i = 0; job->env[i]; i++) if (!strncmp(job->env[i], "PATH=", 5)) path = job->env[i] + 5;
    char *first = NULL;
    while (true) {
        const char *colon = strchr(path, ':');
        char *directory = strndup(path, colon ? (size_t)(colon-path) : strlen(path));
        char *absolute = directory ? join_path(job->cwd, directory) : NULL;
        char *candidate = absolute ? join_path(absolute, job->argv[0]) : NULL;
        free(directory); free(absolute);
        if (!candidate) { free(first); return NULL; }
        if (!first) first = strdup(candidate);
        if (!access(candidate, X_OK)) { free(first); return candidate; }
        free(candidate);
        if (!colon) return first;
        path = colon + 1;
    }
}

static bool prepare_scope(ProcJob *job) {
    /* Use the executable's companion or the runtime's installed resource,
     * never a path selected by the proposed command or its environment. */
    size_t capacity = 256;
    char *companion = NULL;
    for (;;) {
        char *next = realloc(companion, capacity + sizeof ".proc-scope");
        if (!next) { free(companion); return false; }
        companion = next;
        ssize_t size = readlink("/proc/self/exe", companion, capacity);
        if (size < 0) { free(companion); return false; }
        if ((size_t)size < capacity) {
            struct stat executable;
            if (stat("/proc/self/exe", &executable)) { free(companion); return false; }
            const char deleted[] = " (deleted)";
            if (!executable.st_nlink && (size_t)size >= sizeof deleted - 1 &&
                !memcmp(companion + size - (sizeof deleted - 1), deleted, sizeof deleted - 1))
                size -= sizeof deleted - 1;
            memcpy(companion + size, ".proc-scope", sizeof ".proc-scope"); break;
        }
        if (capacity > (SIZE_MAX - sizeof ".proc-scope") / 2) {
            free(companion); errno = EOVERFLOW; return false;
        }
        capacity *= 2;
    }
    if (access(companion, F_OK) && errno == ENOENT) {
        CettaLibraryContext *libraries = eval_current_library_context();
        if (libraries && libraries->root_dir[0]) {
            char *installed = join_path(libraries->root_dir, "runtime/cetta-proc-scope");
            if (!installed) { free(companion); return false; }
            char *absolute = realpath(installed, NULL);
            int resource_error = errno;
            free(installed);
            if (absolute) { free(companion); companion = absolute; }
            else if (resource_error != ENOENT) {
                free(companion); errno = resource_error; return false;
            }
        }
    }
    size_t count = 0;
    while (job->argv[count]) count++;
    /* The companion releases what the command leaves running when it was
     * told so before the program it starts. */
    size_t flag = job->release_on_exit ? 1u : 0u;
    if (count > SIZE_MAX / sizeof(char *) - 4) { free(companion); errno = EOVERFLOW; return false; }
    char **arguments = calloc(count + 3 + flag, sizeof(char *));
    char *executable = strdup(companion);
    char *release = flag ? strdup(CETTA_PROCESS_SCOPE_RELEASE_ON_EXIT_V1) : NULL;
    if (!arguments || !executable || (flag && !release)) {
        free(companion); free(arguments); free(executable); free(release); return false;
    }
    arguments[0] = companion;
    if (flag) arguments[1] = release;
    arguments[1 + flag] = job->program;
    for (size_t i = 0; i < count; i++) arguments[i + 2 + flag] = job->argv[i];
    free(job->argv);
    job->argv = arguments; job->program = executable;
    return true;
}

/* Credential bytes are assembled only into the native child's environment.
 * No Atom is created from them, and errors never include their contents. */
static bool bind_credentials(ProcJob *job, Atom *bindings) {
    if (!bindings || bindings->kind != ATOM_EXPR) { errno = EINVAL; return false; }
    job->sensitive_env = true;
    for (size_t i = 0; i < bindings->expr.len; ++i) {
        Atom *pair = bindings->expr.elems[i];
        if (!pair || pair->kind != ATOM_EXPR || pair->expr.len != 2u) { errno = EINVAL; return false; }
        char *name = text_copy(pair->expr.elems[0]), *path = text_copy(pair->expr.elems[1]);
        if (!name || !path || !*name || strchr(name, '=')) { free(name); free(path); errno = EINVAL; return false; }
        for (size_t j = 0; j < i; ++j) {
            Atom *other = bindings->expr.elems[j];
            char *earlier = text_copy(other->expr.elems[0]);
            bool duplicate = earlier && !strcmp(name, earlier); free(earlier);
            if (duplicate) { free(name); free(path); errno = EINVAL; return false; }
        }
        int fd = open(path, O_RDONLY | O_CLOEXEC | O_NONBLOCK), code = errno; free(path);
        if (fd < 0) { free(name); errno = code; return false; }
        struct stat st;
        if (fstat(fd, &st) || !S_ISREG(st.st_mode) || st.st_size < 0 || st.st_size > 65536) {
            code = errno ? errno : EINVAL; close(fd); free(name); errno = code; return false;
        }
        size_t maximum = 65537u, length = 0;
        char *secret = malloc(maximum + 1u);
        if (!secret) { close(fd); free(name); errno = ENOMEM; return false; }
        bool valid = true;
        while (length < maximum) {
            ssize_t got = read(fd, secret + length, maximum - length);
            if (got < 0 && errno == EINTR) continue;
            if (got < 0) { valid = false; code = errno; break; }
            if (!got) break;
            length += (size_t)got;
        }
        close(fd);
        if (length == maximum || memchr(secret, 0, length)) { valid = false; code = EINVAL; }
        size_t first = length, last = length;
        bool have_text = false;
        for (size_t position = 0; valid && position < length;) {
            uint32_t cp, width;
            if (!cetta_utf8_decode_one((const uint8_t *)secret, length, position, &cp, &width)) {
                valid = false; code = EILSEQ; break;
            }
            bool whitespace = (cp >= 9u && cp <= 13u) || (cp >= 28u && cp <= 32u) || cp == 0x85u ||
                cp == 0xa0u || cp == 0x1680u || (cp >= 0x2000u && cp <= 0x200au) || cp == 0x2028u ||
                cp == 0x2029u || cp == 0x202fu || cp == 0x205fu || cp == 0x3000u;
            if (!whitespace) { if (!have_text) first = position; last = position + width; have_text = true; }
            position += width;
        }
        size_t name_length = strlen(name), bytes = name_length + 1u + last - first;
        char *entry = valid ? malloc(bytes + 1u) : NULL;
        if (valid && !entry) { valid = false; code = ENOMEM; }
        if (valid) {
            memcpy(entry, name, name_length); entry[name_length] = '=';
            memcpy(entry + name_length + 1u, secret + first, last - first); entry[bytes] = 0;
            size_t count = 0, replace = SIZE_MAX;
            while (job->env[count]) {
                if (!strncmp(job->env[count], name, name_length) && job->env[count][name_length] == '=') replace = count;
                ++count;
            }
            if (replace != SIZE_MAX) {
                volatile unsigned char *at = (volatile unsigned char *)job->env[replace]; while (*at) *at++ = 0;
                free(job->env[replace]); job->env[replace] = entry;
            } else {
                char **grown = realloc(job->env, (count + 2u) * sizeof(*grown));
                if (!grown) { volatile unsigned char *at = (volatile unsigned char *)entry; for (size_t j = 0; j <= bytes; ++j) at[j] = 0; free(entry); valid = false; code = ENOMEM; }
                else { job->env = grown; job->env[count] = entry; job->env[count + 1u] = NULL; }
            }
        }
        volatile unsigned char *at = (volatile unsigned char *)secret;
        for (size_t j = 0; j < length; ++j) at[j] = 0;
        free(secret); free(name);
        if (!valid) { errno = code; return false; }
    }
    return true;
}

static ProcJob *prepare(Atom *argv, Atom *options, const char **kind, const char **reason) {
    if (!argv || argv->kind != ATOM_EXPR || !argv->expr.len || !options || options->kind != ATOM_EXPR) {
        *reason = "expected a nonempty argv expression and an option expression"; return NULL;
    }
    ProcJob *job = calloc(1, sizeof(*job));
    if (!job) { *kind = "proc:capacity"; *reason = "cannot allocate process owner"; return NULL; }
    job->wake[0] = job->wake[1] = -1;
    if (pthread_mutex_init(&job->lock, NULL)) {
        free(job); *kind = "proc:host-failure"; *reason = "cannot initialize process lock"; return NULL;
    }
    pthread_condattr_t attr;
    int condition_error = pthread_condattr_init(&attr);
    if (!condition_error) {
        condition_error = pthread_condattr_setclock(&attr, CLOCK_MONOTONIC);
        if (!condition_error) condition_error = pthread_cond_init(&job->changed, &attr);
        pthread_condattr_destroy(&attr);
    }
    if (condition_error) {
        pthread_mutex_destroy(&job->lock); free(job);
        *kind = "proc:host-failure"; *reason = "cannot initialize process clock"; return NULL;
    }
    char *cwd = NULL;
    job->argv = calloc((size_t)argv->expr.len + 1u, sizeof(char *));
    if (!job->argv) goto allocation;
    for (size_t i = 0; i < argv->expr.len; i++) {
        job->argv[i] = text_copy(argv->expr.elems[i]);
        if (!job->argv[i]) {
            if (errno == ENOMEM) goto allocation;
            *reason = "argv must contain strings without embedded NUL"; goto refuse;
        }
    }
    if (!*job->argv[0]) { *reason = "program name is empty"; goto refuse; }
    Atom *env = NULL, *credentials = NULL;
    unsigned seen = 0;
    for (size_t i = 0; i < options->expr.len; i++) {
        Atom *entry = options->expr.elems[i];
        if (!entry || entry->kind != ATOM_EXPR || entry->expr.len != 2u) { *reason = "options are (name value) pairs"; goto refuse; }
        Atom *key = entry->expr.elems[0], *value = entry->expr.elems[1];
        unsigned bit = atom_is_symbol(key, "cwd") ? 1u : atom_is_symbol(key, "env") ? 2u :
            atom_is_symbol(key, "stdin") ? 4u : atom_is_symbol(key, "timeout-ms") ? 8u :
            atom_is_symbol(key, "max-bytes") ? 16u : atom_is_symbol(key, "lifetime") ? 32u :
            atom_is_symbol(key, "stdout") ? 64u : atom_is_symbol(key, "stderr") ? 128u :
            atom_is_symbol(key, "group") ? 256u : atom_is_symbol(key, "mode") ? 512u :
            atom_is_symbol(key, "credential-files") ? 1024u : 0u;
        if (!bit || (seen & bit)) { *reason = "unknown or duplicate process option"; goto refuse; }
        seen |= bit;
        if (bit == 1u) {
            cwd = text_copy(value);
            if (!cwd) {
                if (errno == ENOMEM) goto allocation;
                *reason = "cwd must be a string without NUL"; goto refuse;
            }
        }
        else if (bit == 2u) env = value;
        else if (bit == 1024u) credentials = value;
        else if (bit == 512u) {
            if (!atom_is_symbol(value, "stream") && !atom_is_symbol(value, "capture")) {
                *reason = "mode must be capture or stream"; goto refuse;
            }
            job->streaming = atom_is_symbol(value, "stream");
        }
        else if (bit == 32u) {
            if (atom_is_symbol(value, "owner")) job->owned_tree = true;
            else if (atom_is_symbol(value, "run")) job->owned_tree = job->release_on_exit = true;
            else if (atom_is_symbol(value, "detached")) job->detached = true;
            else if (!atom_is_symbol(value, "group")) {
                *reason = "lifetime must be group, owner, run or detached"; goto refuse;
            }
        }
        else if (bit == 256u) {
            if (atom_is_symbol(value, "caller")) job->caller_group = true;
            else if (!atom_is_symbol(value, "own")) { *reason = "group must be own or caller"; goto refuse; }
        }
        else if (bit == 64u || bit == 128u) {
            int stream = bit == 64u ? 1 : 2;
            if (atom_is_symbol(value, "inherit")) job->stdio[stream] = PROC_STDIO_INHERIT;
            else if (atom_is_symbol(value, "null")) job->stdio[stream] = PROC_STDIO_NULL;
            else { *reason = "stdout and stderr must be inherit or null"; goto refuse; }
        }
        else if (bit == 4u && atom_is_symbol(value, "inherit")) job->stdio[0] = PROC_STDIO_INHERIT;
        else if (bit == 4u) {
            const char *bytes;
            if (!bytes_arg(value, &bytes, &job->input_len)) { *reason = "stdin must be a byte string or inherit"; goto refuse; }
            job->input = malloc(job->input_len ? job->input_len : 1u);
            if (!job->input) goto allocation;
            memcpy(job->input, bytes, job->input_len);
        } else {
            if (value->kind != ATOM_GROUNDED || value->ground.gkind != GV_INT || value->ground.ival < 0) { *reason = "timeout-ms and max-bytes require nonnegative integers"; goto refuse; }
            if (bit == 8u) job->timeout_ms = (uint64_t)value->ground.ival;
            else job->limit = (size_t)value->ground.ival;
        }
    }
    if (job->streaming && (!job->limit || job->limit > UINT32_MAX || job->input_len > job->limit)) {
        *reason = "stream mode requires positive max-bytes within the string domain and initial stdin within that bound";
        goto refuse;
    }
    job->input_size = job->input_capacity = job->input_len;
    job->input_closed = !job->streaming || job->stdio[0] != PROC_STDIO_PIPE;
    job->input_ended = job->stdio[0] != PROC_STDIO_PIPE;
    /* Nobody reads a detached child's output once its handle is gone, and a
     * child apart from the caller's terminal cannot share its input. */
    if (job->detached && (job->stdio[0] == PROC_STDIO_INHERIT || job->caller_group ||
                          job->stdio[1] == PROC_STDIO_PIPE || job->stdio[2] == PROC_STDIO_PIPE)) {
        *reason = "a detached child's output must be inherit or null, and it shares neither the caller's input nor its group";
        goto refuse;
    }
    /* A stream that is not captured has nothing more to give. */
    for (int i = 0; i < 2; i++) job->output[i].eof = job->stdio[i + 1] != PROC_STDIO_PIPE;
    char *current = getcwd(NULL, 0);
    if (!current) goto host_failure;
    job->cwd = join_path(current, cwd ? cwd : ".");
    free(current); free(cwd); cwd = NULL;
    if (!job->cwd) goto allocation;
    if (!env || atom_is_symbol(env, "inherit")) {
        size_t count = 0; while (environ[count]) count++;
        job->env = calloc(count + 1u, sizeof(char *));
        if (!job->env) goto allocation;
        for (size_t i = 0; i < count; i++) if (!(job->env[i] = strdup(environ[i]))) goto allocation;
    } else if (cetta_proc_env_overrides(env)) {
        const char *malformed = NULL;
        job->env = cetta_proc_env_inherit(cetta_proc_env_overrides(env), &malformed);
        if (!job->env) {
            if (!malformed) goto allocation;
            *reason = malformed; goto refuse;
        }
    } else {
        if (env->kind != ATOM_EXPR) { *reason = "env must be inherit or a complete environment of string pairs"; goto refuse; }
        job->env = calloc((size_t)env->expr.len + 1u, sizeof(char *));
        if (!job->env) goto allocation;
        for (size_t i = 0; i < env->expr.len; i++) {
            Atom *pair = env->expr.elems[i];
            if (pair->kind != ATOM_EXPR || pair->expr.len != 2u) { *reason = "environment entries are string pairs"; goto refuse; }
            char *name = text_copy(pair->expr.elems[0]);
            int name_error = name ? 0 : errno;
            char *value = text_copy(pair->expr.elems[1]);
            int value_error = value ? 0 : errno;
            if (!name || !value || !*name || strchr(name, '=')) {
                free(name); free(value);
                if (name_error == ENOMEM || value_error == ENOMEM) goto allocation;
                *reason = "invalid environment string"; goto refuse;
            }
            for (size_t j = 0; j < i; j++) if (!strncmp(job->env[j], name, strlen(name)) && job->env[j][strlen(name)] == '=') { free(name); free(value); *reason = "duplicate environment name"; goto refuse; }
            size_t size = strlen(name) + strlen(value) + 2u;
            job->env[i] = malloc(size);
            if (job->env[i]) snprintf(job->env[i], size, "%s=%s", name, value);
            free(name); free(value);
            if (!job->env[i]) goto allocation;
        }
    }
    if (credentials && !bind_credentials(job, credentials)) {
        *kind = "proc:credential-failure"; *reason = "credential-file bindings could not be prepared"; goto refuse;
    }
    job->program = resolve_program(job);
    if (!job->program) goto allocation;
    if (job->owned_tree && !prepare_scope(job)) goto host_failure;
    if (owned_pipe(job->wake, O_CLOEXEC | O_NONBLOCK)) goto host_failure;
    return job;
host_failure:
    *kind = "proc:host-failure";
    *reason = strerror(errno);
    goto refuse;
allocation:
    *kind = "proc:capacity";
    *reason = "cannot prepare process resources";
refuse:
    free(cwd);
    stop_job(job);
    return NULL;
}

static Atom *result(Arena *arena, ProcJob *job) {
    Atom *termination = job->launch_error
        ? atom_expr3(arena, atom_symbol(arena, "proc:launch-failed"), atom_int(arena, job->launch_error), atom_symbol(arena, job->launch_stage))
        : job->waited && WIFEXITED(job->wait_status)
        ? atom_expr2(arena, atom_symbol(arena, "proc:exited"), atom_int(arena, WEXITSTATUS(job->wait_status)))
        : job->waited && WIFSIGNALED(job->wait_status)
        ? atom_expr2(arena, atom_symbol(arena, "proc:signaled"), atom_int(arena, WTERMSIG(job->wait_status)))
        : atom_symbol(arena, "proc:not-started");
    Atom *cause = job->cancelled ? atom_symbol(arena, "proc:cancelled") : job->timed_out ? atom_symbol(arena, "proc:timed-out") : job->host_error
        ? atom_expr2(arena, atom_symbol(arena, "proc:host-failed"), atom_int(arena, job->host_error)) : atom_symbol(arena, "proc:normal");
    Atom *captures;
    if (!job->streaming) captures = atom_expr(arena, (Atom *[]){atom_symbol(arena, "proc:capture"),
        atom_int(arena, (int64_t)job->output[0].kept), atom_int(arena, (int64_t)job->output[0].observed),
        atom_int(arena, (int64_t)job->output[1].kept), atom_int(arena, (int64_t)job->output[1].observed),
        atom_symbol(arena, job->output[0].eof ? "proc:eof" : "proc:open"),
        atom_symbol(arena, job->output[1].eof ? "proc:eof" : "proc:open"),
        atom_expr3(arena, atom_symbol(arena, "proc:input"),
            atom_int(arena, (int64_t)job->input_written),
            atom_int(arena, (int64_t)job->input_len))}, 8u);
    else captures = atom_expr(arena, (Atom *[]){
        atom_symbol(arena, "proc:stream-capture"),
        atom_int(arena, (int64_t)job->output[0].kept),
        atom_int(arena, (int64_t)job->output[0].observed),
        atom_int(arena, (int64_t)job->output[0].delivered),
        atom_int(arena, (int64_t)job->output[1].kept),
        atom_int(arena, (int64_t)job->output[1].observed),
        atom_int(arena, (int64_t)job->output[1].delivered),
        atom_symbol(arena, job->output[0].eof ? "proc:eof" : "proc:open"),
        atom_symbol(arena, job->output[1].eof ? "proc:eof" : "proc:open"),
        atom_expr3(arena, atom_symbol(arena, "proc:input"),
            atom_int(arena, (int64_t)job->input_written),
            atom_int(arena, (int64_t)job->input_len))}, 10u);
    return atom_expr(arena, (Atom *[]){atom_symbol(arena, "proc:result"), termination, cause,
        atom_string_n(arena, (char *)(job->output[0].bytes ? job->output[0].bytes : (unsigned char *)""), job->output[0].kept),
        atom_string_n(arena, (char *)(job->output[1].bytes ? job->output[1].bytes : (unsigned char *)""), job->output[1].kept), captures}, 6u);
}

static Atom *stream_write(Arena *arena, ProcJob *job, Atom *value) {
    const char *bytes;
    size_t size;
    if (!bytes_arg(value, &bytes, &size))
        return failed(arena, "proc:invalid-argument", "write expects a byte string");
    Atom *reply;
    pthread_mutex_lock(&job->lock);
    size_t pending = job->input_size - job->input_offset;
    if (job->done || job->cancel || job->input_closed || job->input_ended)
        reply = failed(arena, "proc:input-closed", "process input is closed");
    else if (size > job->limit || size > INT64_MAX - job->input_len)
        reply = failed(arena, "proc:capacity", "write exceeds the queue or byte-count bound");
    else if (size > job->limit - pending)
        reply = atom_symbol(arena, "proc:backpressure");
    else {
        size_t needed = pending + size;
        unsigned char *next = job->input;
        if (needed > job->input_capacity) next = realloc(job->input, needed);
        if (needed && !next) reply = failed(arena, "proc:capacity", "cannot allocate process input");
        else {
            job->input = next;
            if (needed > job->input_capacity) job->input_capacity = needed;
            if (pending && job->input_offset) memmove(next, next + job->input_offset, pending);
            if (size) memcpy(next + pending, bytes, size);
            job->input_offset = 0; job->input_size = needed; job->input_len += size;
            reply = atom_expr2(arena, atom_symbol(arena, "proc:queued"), atom_int(arena, (int64_t)size));
            wake_job(job);
        }
    }
    pthread_mutex_unlock(&job->lock);
    return reply;
}

typedef enum { JOB_CHANGED, JOB_LATE, JOB_INTERRUPTED, JOB_CLOSED, JOB_FAILED } JobTurn;

/* Wait for a change of JOB, whose lock the caller holds, for at most DURATION
 * milliseconds from STARTED.  The caller looks again after JOB_CHANGED, which
 * a tenth of a second also answers, so that an interrupt is seen.  Another
 * branch may act on the job meanwhile, or close it: USE keeps it alive. */
static JobTurn job_wait(ProcJob *job, const CettaNativeHandleUse *use,
                        uint64_t started, uint64_t duration) {
    pthread_mutex_unlock(&job->lock);
    bool interrupted = eval_native_interrupted();
    pthread_mutex_lock(&job->lock);
    if (interrupted) {
        job->cancel = true;
        wake_job(job);
        return JOB_INTERRUPTED;
    }
    /* Compare elapsed durations instead of adding an arbitrary timeout to
     * time_t. Large waits need no artificial INT cap. */
    uint64_t elapsed = monotonic_ms() - started;
    if (elapsed >= duration) return JOB_LATE;
    uint64_t left = duration - elapsed < 100u ? duration - elapsed : 100u;
    struct timespec turn;
    clock_gettime(CLOCK_MONOTONIC, &turn);
    turn.tv_nsec += (long)left * 1000000L;
    if (turn.tv_nsec >= 1000000000L) { turn.tv_sec++; turn.tv_nsec -= 1000000000L; }
    CettaOutsideWait outside = {0u};
    if (use->resource) outside = cetta_outside_wait_begin();
    int error = pthread_cond_timedwait(&job->changed, &job->lock, &turn);
    if (outside.depth) {
        pthread_mutex_unlock(&job->lock);
        cetta_outside_wait_end(&outside);
        pthread_mutex_lock(&job->lock);
        if (!cetta_native_handle_use_is_current(use)) return JOB_CLOSED;
    }
    return error && error != ETIMEDOUT ? JOB_FAILED : JOB_CHANGED;
}

static Atom *job_wait_failed(Arena *arena, JobTurn turn) {
    return turn == JOB_CLOSED
        ? failed(arena, "proc:invalid-handle", "process owner was closed during the wait")
        : failed(arena, "proc:host-failure", "process wait failed");
}

static Atom *stream_read(Arena *arena, ProcJob *job, const CettaNativeHandleUse *use,
                         int channel, uint64_t duration, bool *interrupted) {
    uint64_t started = monotonic_ms();
    pthread_mutex_lock(&job->lock);
    ProcCapture *capture = &job->output[channel];
    JobTurn turn = JOB_CHANGED;
    while (turn == JOB_CHANGED && !capture->kept && !capture->eof && !job->done)
        turn = job_wait(job, use, started, duration);
    if (turn == JOB_CLOSED || turn == JOB_FAILED) {
        pthread_mutex_unlock(&job->lock);
        return job_wait_failed(arena, turn);
    }
    *interrupted = turn == JOB_INTERRUPTED;
    Atom *reply;
    if (job->consumed) reply = failed(arena, "proc:already-consumed", "process completion was already taken");
    else if (*interrupted) reply = atom_symbol(arena, "proc:pending");
    else if (capture->kept) {
        Atom *bytes = atom_string_n(arena, (char *)capture->bytes, capture->kept);
        reply = bytes ? atom_expr2(arena, atom_symbol(arena, "proc:chunk"), bytes) : NULL;
        if (reply) {
            capture->delivered += capture->kept;
            capture->kept = 0;
            wake_job(job);
        } else reply = failed(arena, "proc:capacity", "cannot publish process bytes");
    } else if (capture->eof) reply = atom_symbol(arena, "proc:eof");
    else if (job->done) reply = failed(arena, "proc:incomplete-stream", "process ended without stream EOF");
    else reply = atom_symbol(arena, "proc:pending");
    pthread_mutex_unlock(&job->lock);
    return reply;
}

static void job_use_release(CettaNativeHandleUse *use) {
    if (use->resource) (void)cetta_native_handle_use_release(use);
}

static Atom *proc_dispatch(CettaLibraryContext *ctx, Arena *arena, Atom *head, Atom **args, uint32_t nargs, bool *interrupted) {
    if (atom_is_symbol(head, "__cetta_lib_proc_abort_signal"))
        return !nargs || (nargs == 1u && args[0]->kind == ATOM_EXPR && !args[0]->expr.len)
            ? atom_int(arena, SIGABRT)
            : failed(arena, "proc:invalid-argument", "abort-signal takes no arguments");
    if (!atom_is_symbol(head, "__cetta_lib_proc_spawn") && !atom_is_symbol(head, "__cetta_lib_proc_poll") &&
        !atom_is_symbol(head, "__cetta_lib_proc_wait") && !atom_is_symbol(head, "__cetta_lib_proc_status") &&
        !atom_is_symbol(head, "__cetta_lib_proc_cancel") && !atom_is_symbol(head, "__cetta_lib_proc_close") &&
        !atom_is_symbol(head, "__cetta_lib_proc_write") && !atom_is_symbol(head, "__cetta_lib_proc_read") &&
        !atom_is_symbol(head, "__cetta_lib_proc_close_input") &&
        !atom_is_symbol(head, "__cetta_lib_proc_run") && !atom_is_symbol(head, "__cetta_lib_proc_await")) return NULL;
    bool run = atom_is_symbol(head, "__cetta_lib_proc_run");
    if (run || atom_is_symbol(head, "__cetta_lib_proc_spawn")) {
        const char *reason = "spawn and run expect argv and options";
        const char *kind = "proc:invalid-argument";
        ProcJob *job = nargs == 2u ? prepare(args[0], args[1], &kind, &reason) : NULL;
        if (!job) return failed(arena, kind, reason);
        if (run && job->streaming) {
            stop_job(job);
            return failed(arena, "proc:invalid-mode", "stream mode requires spawn so the caller can drain output");
        }
        uint64_t id;
        if (!cetta_native_handle_alloc(ctx, "process", job, stop_job, &id)) { stop_job(job); return failed(arena, "proc:capacity", "native handle allocation failed"); }
        Atom *owner = cetta_native_handle_owned_atom(ctx, arena, "process", id);
        if (!owner) { cetta_native_handle_close(ctx, "process", id); return failed(arena, "proc:capacity", "native handle publication allocation failed"); }
        int error = pthread_create(&job->thread, NULL, execute, job);
        if (error) { cetta_native_handle_close(ctx, "process", id); return failed(arena, "proc:host-failure", strerror(error)); }
        job->started = true;
        if (job->detached) {
            /* A detached child outlives its caller, so the caller must not
             * end before the child exists: spawn returns once it does, or
             * once its launch has failed. */
            pthread_mutex_lock(&job->lock);
            while (!job->launched && !job->done) pthread_cond_wait(&job->changed, &job->lock);
            pthread_mutex_unlock(&job->lock);
        }
        if (run) {
            Atom *observed = proc_dispatch(ctx, arena, atom_symbol(arena, "__cetta_lib_proc_await"), &owner, 1u, interrupted);
            cetta_native_handle_close(ctx, "process", id);
            return observed;
        }
        return owner;
    }
    uint64_t id;
    bool wait = atom_is_symbol(head, "__cetta_lib_proc_wait");
    bool await = atom_is_symbol(head, "__cetta_lib_proc_await");
    bool write = atom_is_symbol(head, "__cetta_lib_proc_write");
    bool read = atom_is_symbol(head, "__cetta_lib_proc_read");
    bool close_input = atom_is_symbol(head, "__cetta_lib_proc_close_input");
    if (nargs != (read ? 3u : wait || write ? 2u : 1u) || !cetta_native_handle_arg(args[0], "process", &id)) return failed(arena, "proc:invalid-handle", "expected an owned process handle");
    ProcJob *job = cetta_native_handle_get(ctx, "process", id);
    if (!job) return failed(arena, "proc:invalid-handle", "process owner is closed or belongs to another context");
    __attribute__((cleanup(job_use_release))) CettaNativeHandleUse use = {0};
    if ((wait || await || read) && cetta_shared_transition_scope_active())
        (void)cetta_native_handle_acquire_owned(ctx, "process", args[0],
                                                CETTA_NATIVE_HANDLE_USE_LIFETIME, &use);
    if ((write || read || close_input) && !job->streaming)
        return failed(arena, "proc:invalid-mode", "stream operations require mode stream");
    if (write) return stream_write(arena, job, args[1]);
    if (close_input) {
        pthread_mutex_lock(&job->lock); job->input_closed = true; pthread_mutex_unlock(&job->lock);
        wake_job(job);
        return atom_unit(arena);
    }
    if (read) {
        int channel = atom_is_symbol(args[1], "stdout") ? 0 : atom_is_symbol(args[1], "stderr") ? 1 : -1;
        if (channel < 0 || args[2]->kind != ATOM_GROUNDED || args[2]->ground.gkind != GV_INT || args[2]->ground.ival < 0)
            return failed(arena, "proc:invalid-argument", "read expects stdout or stderr and a nonnegative wait in milliseconds");
        return stream_read(arena, job, &use, channel, (uint64_t)args[2]->ground.ival, interrupted);
    }
    if (atom_is_symbol(head, "__cetta_lib_proc_close")) { cetta_native_handle_close(ctx, "process", id); return atom_unit(arena); }
    if (atom_is_symbol(head, "__cetta_lib_proc_cancel")) {
        pthread_mutex_lock(&job->lock); job->cancel = true; pthread_mutex_unlock(&job->lock);
        wake_job(job);
        return atom_unit(arena);
    }
    if (wait && (args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_INT || args[1]->ground.ival < 0)) return failed(arena, "proc:invalid-argument", "wait timeout must be a nonnegative integer");
    uint64_t started = monotonic_ms();
    pthread_mutex_lock(&job->lock);
    JobTurn turn = JOB_CHANGED;
    while ((wait || await) && turn == JOB_CHANGED && !job->done)
        turn = job_wait(job, &use, started,
                        await ? UINT64_MAX : (uint64_t)args[1]->ground.ival);
    if (turn == JOB_CLOSED || turn == JOB_FAILED) {
        pthread_mutex_unlock(&job->lock);
        return job_wait_failed(arena, turn);
    }
    *interrupted = turn == JOB_INTERRUPTED;
    Atom *value;
    if (atom_is_symbol(head, "__cetta_lib_proc_status")) value = atom_symbol(arena, job->consumed ? "proc:consumed" : job->done ? "proc:ready" : "proc:pending");
    else if (job->consumed) value = failed(arena, "proc:already-consumed", "process completion was already taken");
    else if (!job->done) value = atom_symbol(arena, "proc:pending");
    else { value = result(arena, job); job->consumed = true; }
    pthread_mutex_unlock(&job->lock);
    return value;
}

bool cetta_proc_call(CettaLibraryContext *ctx, Arena *arena, Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out) {
    bool interrupted = false;
    Atom *value = proc_dispatch(ctx, arena, head, args, nargs, &interrupted);
    if (!value) return false;
    *out = interrupted ? cetta_call_interrupted() : cetta_call_completed_value(value);
    return true;
}
