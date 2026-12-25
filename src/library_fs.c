#define _GNU_SOURCE
#include "shared_transition.h"
#include "library_fs.h"
#include "library.h"
#include "eval.h"
#include "native_sha256.h"
#include "tensor.h"
#include "utf8.h"
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <poll.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <copyfile.h>
#define CETTA_FS_HAS_FCOPYFILE 1
#endif

#if defined(__linux__) && defined(__has_include)
#if __has_include(<linux/landlock.h>)
#include <linux/landlock.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#endif
#if __has_include(<sys/xattr.h>)
#include <sys/xattr.h>
#define CETTA_FS_HAS_XATTR 1
#endif
#if __has_include(<sys/random.h>)
#include <sys/random.h>
#define CETTA_FS_HAS_GETRANDOM 1
#endif
#endif

/* An open file, shared by a cursor and the stream made from it.  One
 * operation at a time works on it. */
typedef struct {
    int fd;
    _Atomic uint32_t refs;
    uint64_t owner_token;
    char *path;
    CettaTurn turn;
    bool may_wait;    /* a pipe, a terminal: reading it may have to wait */
} FsFdCell;

static FsFdCell *fs_fd_cell_new(int fd, const char *path) {
    FsFdCell *cell = calloc(1u, sizeof(*cell));
    if (!cell) return NULL;
    struct stat info;
    cell->fd = fd;
    cell->may_wait = fstat(fd, &info) == 0 && !S_ISREG(info.st_mode);
    atomic_init(&cell->refs, 1u);
    cell->owner_token = 1u;
    cell->path = strdup(path ? path : "");
    if (!cell->path) {
        free(cell);
        return NULL;
    }
    return cell;
}

static FsFdCell *fs_fd_cell_ref(FsFdCell *cell) {
    if (cell) atomic_fetch_add_explicit(&cell->refs, 1u, memory_order_relaxed);
    return cell;
}

static void fs_fd_cell_unref(FsFdCell *cell) {
    if (!cell ||
        atomic_fetch_sub_explicit(&cell->refs, 1u, memory_order_acq_rel) != 1u)
        return;
    if (cell->fd >= 0) (void)close(cell->fd);
    free(cell->path);
    free(cell);
}
enum { FS_CURSOR_BUF_SIZE = 65536u };

typedef struct {
    int fd;
    FsFdCell *cell;
    uint64_t owner_token;
    bool owns_fd;
    DIR *directory;
    char *path;
    int fault;
    bool limit_fault;
    uint64_t observed;
    bool directory_end;
    char *buf;
    size_t buf_pos;
    size_t buf_len;
    size_t buf_cap;
} FsCursor;

typedef struct {
    FsFdCell *cell;
    uint64_t owner_token;
    bool owns_fd;
    bool readable;
    bool writable;
    size_t buf_cap;
    uint8_t *buf;
    size_t read_pos;
    size_t read_end;
    size_t write_len;
    uint64_t observed;
} FsStream;

static const char *file_kind = "file-reader";
static const char *writer_kind = "file-writer";
static const char *read_write_kind = "file-read-write";
static const char *stream_kind = "file-stream";
static const char *directory_kind = "directory-reader";
static const char *walk_kind = "directory-walker";

/* A second descriptor of the file FD, for a wait during which another branch
 * may close FD: its number may then name another file. */
static int fd_for_wait(int fd) {
    return cetta_outside_operation_active() ? fcntl(fd, F_DUPFD_CLOEXEC, 3) : -1;
}

/* Wait until there is something to read, an end or a fault included, while
 * other branches use the file, one of them perhaps writing what is waited
 * for.  False when the file was closed meanwhile (EBADF) or the evaluation
 * was stopped (EINTR). */
static bool cell_wait_readable(FsFdCell *cell) {
    while (cell->may_wait && cell->fd >= 0 && cetta_outside_operation_active()) {
        struct pollfd input = {.fd = cell->fd, .events = POLLIN};
        if (poll(&input, 1u, 0) != 0)
            break;
        int own = fd_for_wait(cell->fd);
        if (own < 0)
            break;
        input.fd = own;
        (void)cetta_outside_poll(&input, 1u, -1);
        (void)close(own);
        if (eval_native_interrupted()) {
            errno = EINTR;
            return false;
        }
    }
    errno = EBADF;
    return cell->fd >= 0;
}

static inline int cursor_fd(const FsCursor *cursor) {
    if (!cursor) return -1;
    if (cursor->directory) return dirfd(cursor->directory);
    if (cursor->cell) return cursor->cell->fd;
    return cursor->fd;
}

typedef struct FsWalkDirectory {
    struct FsWalkDirectory *parent;
    DIR *directory;
    char *path, *relative;
    dev_t device;
    ino_t inode;
} FsWalkDirectory;

typedef struct {
    FsWalkDirectory *top;
    char *root, *name, *path, *relative;
    unsigned char hint;
    uint64_t observed;
    int fault;
    bool ended, fault_position_known;
} FsWalk;

static const char *path_arg(Atom *value) {
    if (!value) return NULL;
    if (value->kind == ATOM_SYMBOL) return atom_name_cstr(value);
    if (value->kind == ATOM_GROUNDED && value->ground.gkind == GV_STRING &&
        !memchr(value->ground.sval, 0, atom_string_len(value)))
        return value->ground.sval;
    return NULL;
}

static const char *fault_kind(int code) {
    switch (code) {
    case ENOENT: case ENOTDIR: return "fs:missing";
    case EACCES: case EPERM: return "fs:permission";
    case ENOMEM: case EMFILE: case ENFILE: case EOVERFLOW: return "fs:capacity";
    default: return "fs:io";
    }
}

static Atom *failed(Arena *arena, const char *kind, const char *operation,
                     const char *path, int code, uint64_t observed,
                     bool position_known, const char *message) {
    Atom *progress = atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:progress"),
        atom_int(arena, (int64_t)observed),
        atom_symbol(arena, position_known ? "known-position" : "unknown-position")}, 3u);
    return atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:failed"),
        atom_symbol(arena, kind), atom_symbol(arena, operation),
        atom_string(arena, path ? path : ""), atom_int(arena, code), progress,
        atom_string(arena, message)}, 7u);
}

static Atom *os_failed(Arena *arena, const char *operation, const char *path,
                        int code, uint64_t observed, bool position_known) {
    return failed(arena, fault_kind(code), operation, path, code, observed,
                   position_known, strerror(code));
}

static void release_cursor(void *resource) {
    FsCursor *cursor = resource;
    if (cursor->directory) (void)closedir(cursor->directory);
    else if (cursor->cell) fs_fd_cell_unref(cursor->cell);
    else if (cursor->fd >= 0) (void)close(cursor->fd);
    free(cursor->buf);
    free(cursor->path);
    free(cursor);
}

/* Whether a new descriptor may get the number of a standard stream, which
 * the program had closed when it started. */
static bool standard_number_free(void) {
    for (int fd = 0; fd < 3; fd++)
        if (fcntl(fd, F_GETFD) < 0) return true;
    return false;
}

/* Reserve standard FILE streams while an internal descriptor could occupy
 * their numbers; otherwise nothing is held while the open waits, for a pipe's
 * other end say. Do not retry close: on Linux even an interrupted close has
 * released the descriptor and its number may already have been reused. */
static int open_owned_at(int directory, const char *path, int flags, mode_t mode) {
    bool reserve = standard_number_free();
    if (reserve) {
        flockfile(stdout);
        flockfile(stderr);
    }
    int own = directory < 0 ? -1 : fd_for_wait(directory);
    CettaOutsideWait outside = {0};
    if (own >= 0) outside = cetta_outside_wait_begin();
    int fd;
    /* A signal resumes the open, as os.open does, unless it interrupted the
     * evaluation. */
    do fd = openat(own >= 0 ? own : directory, path, flags | O_CLOEXEC, mode);
    while (fd < 0 && errno == EINTR && !eval_native_interrupted());
    if (own >= 0) {
        int refused = errno;
        (void)close(own);
        errno = refused;
    }
    if (fd >= 0 && fd < 3) {
        int moved = fcntl(fd, F_DUPFD_CLOEXEC, 3);
        int saved = errno;
        (void)close(fd);
        fd = moved;
        errno = saved;
    }
    int saved = errno;
    if (reserve) {
        funlockfile(stderr);
        funlockfile(stdout);
    }
    cetta_outside_wait_end(&outside);
    errno = saved;
    return fd;
}

int cetta_fs_open_owned(const char *path, int flags, mode_t mode) {
    return open_owned_at(AT_FDCWD, path, flags, mode);
}

static bool positive_mask(const Atom *value, uint64_t *mask) {
    if (!value || value->kind != ATOM_GROUNDED ||
        value->ground.gkind != GV_INT || value->ground.ival <= 0)
        return false;
    *mask = (uint64_t)value->ground.ival;
    return true;
}

static Atom *landlock_abi(Arena *arena) {
#if defined(SYS_landlock_create_ruleset)
    long abi = syscall(SYS_landlock_create_ruleset, NULL, 0u,
                       LANDLOCK_CREATE_RULESET_VERSION);
    if (abi < 0)
        return os_failed(arena, "landlock-abi", "", errno, 0, true);
    return atom_expr2(arena, atom_symbol(arena, "LandlockAbiV1"),
                      atom_int(arena, abi));
#else
    return os_failed(arena, "landlock-abi", "", ENOSYS, 0, true);
#endif
}

/* Rules are prepared on a private fd. A refused rule never leaves an
 * enforcement layer behind. The final syscall restricts the calling thread
 * and its descendants. Existing sibling threads keep their own domains. */
static Atom *landlock_apply(Arena *arena, Atom *mask, Atom *paths) {
    uint64_t handled;
    if (!positive_mask(mask, &handled) || paths->kind != ATOM_EXPR)
        return os_failed(arena, "landlock-plan", "", EINVAL, 0, true);
#if defined(SYS_landlock_create_ruleset) && defined(SYS_landlock_add_rule) && \
    defined(SYS_landlock_restrict_self)
    struct landlock_ruleset_attr attributes = {.handled_access_fs = handled};
    int ruleset = (int)syscall(SYS_landlock_create_ruleset, &attributes,
                               sizeof(attributes.handled_access_fs), 0u);
    if (ruleset < 0)
        return os_failed(arena, "landlock-create", "", errno, 0, true);
    Atom *failure = NULL;
    for (uint32_t i = 0; i < paths->expr.len; ++i) {
        if (eval_native_interrupted()) {
            (void)close(ruleset);
            return NULL;
        }
        Atom *rule = paths->expr.elems[i];
        uint64_t allowed;
        const char *path;
        if (rule->kind != ATOM_EXPR || rule->expr.len != 3u ||
            !atom_is_symbol(rule->expr.elems[0], "LandlockPathV1") ||
            !(path = path_arg(rule->expr.elems[1])) ||
            !positive_mask(rule->expr.elems[2], &allowed) ||
            (allowed & ~handled) != 0u) {
            failure = os_failed(arena, "landlock-rule", "", EINVAL, i, true);
            break;
        }
        int directory = cetta_fs_open_owned(path, O_PATH, 0);
        if (directory < 0) {
            failure = os_failed(arena, "landlock-open", path, errno, i, true);
            break;
        }
        struct landlock_path_beneath_attr beneath = {
            .allowed_access = allowed,
            .parent_fd = directory
        };
        int status = (int)syscall(SYS_landlock_add_rule, ruleset,
                                  LANDLOCK_RULE_PATH_BENEATH, &beneath, 0u);
        int saved = errno;
        (void)close(directory);
        if (status < 0) {
            failure = os_failed(arena, "landlock-add", path, saved, i, true);
            break;
        }
    }
    if (!failure && eval_native_interrupted()) {
        (void)close(ruleset);
        return NULL;
    }
    if (!failure && prctl(PR_SET_NO_NEW_PRIVS, 1UL, 0UL, 0UL, 0UL) < 0)
        failure = os_failed(arena, "landlock-no-new-privs", "", errno, 0, true);
    if (!failure && syscall(SYS_landlock_restrict_self, ruleset, 0u) < 0)
        failure = os_failed(arena, "landlock-restrict", "", errno, 0, true);
    (void)close(ruleset);
    return failure ? failure : atom_symbol(arena, "LandlockAppliedV1");
#else
    return os_failed(arena, "landlock-plan", "", ENOSYS, 0, true);
#endif
}

static char *joined_path(const char *parent, const char *name);

static Atom *open_cursor_at(CettaLibraryContext *ctx, Arena *arena,
                            int dirfd, const char *base_path, const char *name,
                            const char *kind, const char *operation,
                            int flags, mode_t mode, bool reject_directory) {
    bool directory = kind == directory_kind;
    FsCursor *cursor = calloc(1u, sizeof(*cursor));
    if (!cursor) return os_failed(arena, operation, name, ENOMEM, 0u, true);
    cursor->fd = -1;
    if (dirfd != AT_FDCWD && base_path && base_path[0] != '\0' && name[0] != '/')
        cursor->path = joined_path(base_path, name);
    else
        cursor->path = strdup(name);
    if (!cursor->path) {
        int code = errno ? errno : ENOMEM;
        release_cursor(cursor);
        return os_failed(arena, operation, name, code, 0u, true);
    }
    cursor->fd = open_owned_at(dirfd, name, flags, mode);
    if (cursor->fd < 0) goto refused;
    if (reject_directory) {
        struct stat info;
        if (fstat(cursor->fd, &info) < 0) goto refused;
        if (S_ISDIR(info.st_mode)) {
            errno = EISDIR;
            goto refused;
        }
    }
    if (directory) {
        cursor->directory = fdopendir(cursor->fd);
        if (!cursor->directory) goto refused;
    } else {
        cursor->cell = fs_fd_cell_new(cursor->fd, cursor->path);
        if (!cursor->cell) {
            errno = ENOMEM;
            goto refused;
        }
        cursor->owns_fd = true;
        cursor->owner_token = cursor->cell->owner_token;
        cursor->fd = -1;
    }
    uint64_t id;
    if (!cetta_native_handle_alloc(ctx, kind, cursor, release_cursor, &id)) {
        errno = ENOMEM;
        goto refused;
    }
    if (cursor->cell)
        (void)cetta_native_handle_set_turn(ctx, kind, id, &cursor->cell->turn);
    return cetta_native_handle_owned_atom(ctx, arena, kind, id);
refused: {
    int code = errno;
    release_cursor(cursor);
    return os_failed(arena, operation, name, code, 0u, true);
}
}

static Atom *open_cursor(CettaLibraryContext *ctx, Arena *arena, const char *path,
                          const char *kind, int flags, mode_t mode,
                          bool reject_directory) {
    const char *operation = kind == directory_kind ? "open-directory" :
        kind == writer_kind ? "open-write" : "open-read";
    return open_cursor_at(ctx, arena, AT_FDCWD, NULL, path, kind, operation,
                          flags, mode, reject_directory);
}

static const char *mode_kind(mode_t mode) {
    if (S_ISREG(mode)) return "regular";
    if (S_ISDIR(mode)) return "directory";
    if (S_ISLNK(mode)) return "symlink";
    if (S_ISFIFO(mode)) return "fifo";
    if (S_ISSOCK(mode)) return "socket";
    if (S_ISCHR(mode)) return "character-device";
    if (S_ISBLK(mode)) return "block-device";
    return "unknown";
}

static const char *entry_hint(unsigned char type) {
    switch (type) {
    case DT_REG: return "regular";
    case DT_DIR: return "directory";
    case DT_LNK: return "symlink";
    case DT_FIFO: return "fifo";
    case DT_SOCK: return "socket";
    case DT_CHR: return "character-device";
    case DT_BLK: return "block-device";
    default: return "unknown";
    }
}

/* What a metadata answer adds after the identity: nothing, the modification
 * time, or the permission bits. */
typedef enum { METADATA_PLAIN, METADATA_MODIFIED, METADATA_PERMISSIONS, METADATA_OBSERVED } MetadataExtra;

static Atom *metadata_value(Arena *arena, const struct stat *info,
                             const char *operation, const char *path, uint64_t observed,
                             MetadataExtra extra) {
    if (info->st_size < 0 || (uintmax_t)info->st_size > INT64_MAX)
        return os_failed(arena, operation, path, EOVERFLOW, observed, true);
    /* Device and inode are opaque equality keys, not signed integers. Their
     * decimal byte spellings avoid narrowing the host's unsigned identities. */
    char device[3u * sizeof(uintmax_t) + 1u], inode[sizeof(device)];
    snprintf(device, sizeof(device), "%ju", (uintmax_t)info->st_dev);
    snprintf(inode, sizeof(inode), "%ju", (uintmax_t)info->st_ino);
    Atom *identity = atom_expr3(arena, atom_symbol(arena, "fs:identity"),
        atom_string(arena, device), atom_string(arena, inode));
    if (extra == METADATA_OBSERVED) {
        if (info->st_blocks < 0 || (uintmax_t)info->st_blocks > INT64_MAX)
            return os_failed(arena, operation, path, EOVERFLOW, observed, true);
#ifdef __APPLE__
        struct timespec modified = info->st_mtimespec, changed = info->st_ctimespec;
#else
        struct timespec modified = info->st_mtim, changed = info->st_ctim;
#endif
        return atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:info-v2"),
            atom_symbol(arena, mode_kind(info->st_mode)), atom_int(arena, info->st_size), identity,
            atom_expr3(arena, atom_symbol(arena, "fs:modified"),
                atom_int(arena, (int64_t)modified.tv_sec), atom_int(arena, modified.tv_nsec)),
            atom_expr3(arena, atom_symbol(arena, "fs:changed"),
                atom_int(arena, (int64_t)changed.tv_sec), atom_int(arena, changed.tv_nsec)),
            atom_expr2(arena, atom_symbol(arena, "fs:permissions"), atom_int(arena, info->st_mode & 07777)),
            atom_expr2(arena, atom_symbol(arena, "fs:blocks"), atom_int(arena, info->st_blocks))}, 8u);
    }
    if (extra == METADATA_PLAIN)
        return atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:info"),
            atom_symbol(arena, mode_kind(info->st_mode)), atom_int(arena, info->st_size),
            identity}, 4u);
    /* The *-permissions link modes add the permission bits, stat.S_IMODE of
     * the mode, as a check that a secret is not readable by others needs them. */
    if (extra == METADATA_PERMISSIONS)
        return atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:info"),
            atom_symbol(arena, mode_kind(info->st_mode)), atom_int(arena, info->st_size),
            identity, atom_expr2(arena, atom_symbol(arena, "fs:permissions"),
                atom_int(arena, (int64_t)(info->st_mode & 07777)))}, 5u);
    /* The *-modified link modes add the modification time, in whole
     * seconds and nanoseconds, as a cache key needs it. */
#ifdef __APPLE__
    struct timespec when = info->st_mtimespec;
#else
    struct timespec when = info->st_mtim;
#endif
    return atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:info"),
        atom_symbol(arena, mode_kind(info->st_mode)), atom_int(arena, info->st_size),
        identity, atom_expr3(arena, atom_symbol(arena, "fs:modified"),
            atom_int(arena, (int64_t)when.tv_sec), atom_int(arena, (int64_t)when.tv_nsec))}, 5u);
}

/* (fs:stat PATH follow|no-follow): the whole stat record, (fs:stat MODE
 * NLINK UID GID SIZE ATIME-NS MTIME-NS CTIME-NS BLKSIZE BLOCKS (fs:identity
 * DEVICE INODE) RDEV), the device numbers decimal spellings as fs:metadata
 * gives them and each time in nanoseconds since the epoch */
static Atom *full_stat(Arena *arena, const char *path, bool follow) {
    struct stat st;
    if ((follow ? stat(path, &st) : lstat(path, &st)) < 0)
        return os_failed(arena, "stat", path, errno, 0u, true);
    char device[3u * sizeof(uintmax_t) + 1u], inode[sizeof(device)], rdev[sizeof(device)];
    snprintf(device, sizeof(device), "%ju", (uintmax_t)st.st_dev);
    snprintf(inode, sizeof(inode), "%ju", (uintmax_t)st.st_ino);
    snprintf(rdev, sizeof(rdev), "%ju", (uintmax_t)st.st_rdev);
    int64_t atime = (int64_t)st.st_atim.tv_sec * 1000000000 + (int64_t)st.st_atim.tv_nsec;
    int64_t mtime = (int64_t)st.st_mtim.tv_sec * 1000000000 + (int64_t)st.st_mtim.tv_nsec;
    int64_t ctime_ns = (int64_t)st.st_ctim.tv_sec * 1000000000 + (int64_t)st.st_ctim.tv_nsec;
    return atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:stat"),
        atom_int(arena, (int64_t)st.st_mode), atom_int(arena, (int64_t)st.st_nlink),
        atom_int(arena, (int64_t)st.st_uid), atom_int(arena, (int64_t)st.st_gid),
        atom_int(arena, (int64_t)st.st_size), atom_int(arena, atime), atom_int(arena, mtime),
        atom_int(arena, ctime_ns), atom_int(arena, (int64_t)st.st_blksize),
        atom_int(arena, (int64_t)st.st_blocks),
        atom_expr3(arena, atom_symbol(arena, "fs:identity"),
            atom_string(arena, device), atom_string(arena, inode)),
        atom_string(arena, rdev)}, 13u);
}

static Atom *metadata(Arena *arena, const char *path, bool follow, MetadataExtra extra) {
    struct stat info;
    if ((follow ? stat(path, &info) : lstat(path, &info)) < 0)
        return os_failed(arena, "metadata", path, errno, 0u, true);
    return metadata_value(arena, &info, "metadata", path, 0u, extra);
}

/* A digest is published only after the opened regular file and its named
 * path still describe the observed version. This is a version observation,
 * not an OS snapshot or a lock against an uncooperative external writer. */
static bool same_file_version(const struct stat *a, const struct stat *b) {
#ifdef __APPLE__
    struct timespec am = a->st_mtimespec, bm = b->st_mtimespec;
    struct timespec ac = a->st_ctimespec, bc = b->st_ctimespec;
#else
    struct timespec am = a->st_mtim, bm = b->st_mtim;
    struct timespec ac = a->st_ctim, bc = b->st_ctim;
#endif
    return a->st_dev == b->st_dev && a->st_ino == b->st_ino && a->st_size == b->st_size &&
        a->st_mode == b->st_mode && am.tv_sec == bm.tv_sec && am.tv_nsec == bm.tv_nsec &&
        ac.tv_sec == bc.tv_sec && ac.tv_nsec == bc.tv_nsec;
}

static Atom *hash_file(Arena *arena, const char *path, bool *interrupted) {
    int fd = cetta_fs_open_owned(path, O_RDONLY | O_NONBLOCK | O_NOCTTY, 0);
    if (fd < 0) return os_failed(arena, "sha256-file", path, errno, 0u, true);
    struct stat before, after, named;
    uint64_t observed = 0;
    int code = 0;
    if (fstat(fd, &before) < 0) { code = errno; goto refused; }
    if (!S_ISREG(before.st_mode)) { code = S_ISDIR(before.st_mode) ? EISDIR : EINVAL; goto refused; }
    if (before.st_size < 0 || (uintmax_t)before.st_size > UINT64_MAX / 8u) {
        code = EOVERFLOW; goto refused;
    }
    CettaNativeSha256 digest;
    cetta_native_sha256_init(&digest);
    unsigned char bytes[65536];
    while (observed < (uint64_t)before.st_size) {
        if (eval_native_interrupted()) { *interrupted = true; (void)close(fd); return NULL; }
        uint64_t left = (uint64_t)before.st_size - observed;
        size_t chunk = left < sizeof(bytes) ? (size_t)left : sizeof(bytes);
        ssize_t got = read(fd, bytes, chunk);
        if (got < 0) { if (errno == EINTR) continue; code = errno; goto refused; }
        if (!got) { code = ESTALE; goto refused; }
        cetta_native_sha256_update(&digest, bytes, (size_t)got);
        observed += (uint64_t)got;
    }
    /* Proc-like regular files may report size zero while yielding bytes.
     * Establish actual EOF; a size is not a completeness certificate. */
    ssize_t extra;
    do extra = read(fd, bytes, 1u); while (extra < 0 && errno == EINTR && !eval_native_interrupted());
    if (extra < 0) { code = errno; goto refused; }
    if (extra > 0) { observed += (uint64_t)extra; code = ESTALE; goto refused; }
    if (fstat(fd, &after) < 0 || stat(path, &named) < 0) { code = errno; goto refused; }
    if (after.st_blocks < 0 || (uintmax_t)after.st_blocks > INT64_MAX) { code = EOVERFLOW; goto refused; }
    if (!same_file_version(&before, &after) || !same_file_version(&after, &named)) {
        code = ESTALE; goto refused;
    }
    if (close(fd) < 0) return os_failed(arena, "sha256-file", path, errno, observed, true);
    if (eval_native_interrupted()) { *interrupted = true; return NULL; }
    char hex[65];
    cetta_native_sha256_finish_hex(&digest, hex);
    return atom_expr3(arena, atom_symbol(arena, "fs:hashed-v1"), atom_string(arena, hex),
        metadata_value(arena, &after, "sha256-file", path, observed, METADATA_OBSERVED));
refused:
    (void)close(fd);
    return os_failed(arena, "sha256-file", path, code, observed, true);
}

static char *joined_path(const char *parent, const char *name) {
    size_t left = strlen(parent), right = strlen(name);
    bool slash = left && parent[left - 1u] != '/';
    if (right > UINT32_MAX - 1u - (size_t)slash ||
        left > UINT32_MAX - 1u - right - (size_t)slash) {
        errno = EOVERFLOW;
        return NULL;
    }
    char *joined = malloc(left + slash + right + 1u);
    if (!joined) { errno = ENOMEM; return NULL; }
    memcpy(joined, parent, left);
    if (slash) joined[left] = '/';
    memcpy(joined + left + slash, name, right + 1u);
    return joined;
}

static void clear_walk_entry(FsWalk *walk) {
    free(walk->name); free(walk->path); free(walk->relative);
    walk->name = walk->path = walk->relative = NULL;
}

static void release_walk(void *resource) {
    FsWalk *walk = resource;
    while (walk->top) {
        FsWalkDirectory *top = walk->top;
        walk->top = top->parent;
        if (top->directory) (void)closedir(top->directory);
        free(top->path); free(top->relative); free(top);
    }
    clear_walk_entry(walk);
    free(walk->root); free(walk);
}

/* Allocate before opening. Each successful descent adds one owned directory.
 * Check the opened object's identity, not an earlier path observation. Only
 * ancestors are excluded: distinct paths to the same non-ancestor survive. */
static int enter_walk(FsWalk *walk, const char *name, const char *path,
                       const char *relative, bool follow, bool *cycle) {
    *cycle = false;
    FsWalkDirectory *next = calloc(1u, sizeof(*next));
    if (!next) return ENOMEM;
    next->path = strdup(path); next->relative = strdup(relative);
    int code = ENOMEM;
    if (!next->path || !next->relative) goto refused;
    int fd = open_owned_at(walk->top ? dirfd(walk->top->directory) : AT_FDCWD,
                          name, O_RDONLY | O_DIRECTORY | (follow ? 0 : O_NOFOLLOW), 0);
    if (fd < 0) { code = errno; goto refused; }
    struct stat info;
    if (fstat(fd, &info) < 0) { code = errno; (void)close(fd); goto refused; }
    for (FsWalkDirectory *ancestor = walk->top; ancestor; ancestor = ancestor->parent)
        if (ancestor->device == info.st_dev && ancestor->inode == info.st_ino) {
            *cycle = true; code = ELOOP; (void)close(fd); goto refused;
        }
    next->directory = fdopendir(fd);
    if (!next->directory) { code = errno; (void)close(fd); goto refused; }
    next->device = info.st_dev; next->inode = info.st_ino;
    next->parent = walk->top; walk->top = next;
    return 0;
refused:
    free(next->path); free(next->relative); free(next);
    return code;
}

static Atom *open_walk(CettaLibraryContext *ctx, Arena *arena, const char *path) {
    FsWalk *walk = calloc(1u, sizeof(*walk));
    if (!walk) return os_failed(arena, "walk-open", path, ENOMEM, 0u, true);
    walk->root = strdup(path);
    bool cycle;
    int code = walk->root ? enter_walk(walk, path, path, "", true, &cycle) : ENOMEM;
    uint64_t id;
    if (!code && !cetta_native_handle_alloc(ctx, walk_kind, walk, release_walk, &id))
        code = ENOMEM;
    if (code) { release_walk(walk); return os_failed(arena, "walk-open", path, code, 0u, true); }
    return cetta_native_handle_owned_atom(ctx, arena, walk_kind, id);
}

static Atom *walk_current(Arena *arena, FsWalk *walk) {
    if (walk->fault)
        return os_failed(arena, "walk-step", walk->top ? walk->top->path : walk->root,
                         walk->fault, walk->observed, walk->fault_position_known);
    if (walk->ended)
        return atom_expr2(arena, atom_symbol(arena, "fs:end"), atom_int(arena, walk->observed));
    if (!walk->name) return atom_symbol(arena, "fs:walk-ready");
    return atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:walk-entry"),
        atom_string(arena, walk->path), atom_string(arena, walk->relative),
        atom_string(arena, walk->name), atom_symbol(arena, entry_hint(walk->hint)),
        atom_int(arena, (int64_t)(walk->observed - 1u))}, 6u);
}

static Atom *walk_step(Arena *arena, FsWalk *walk, Atom *action) {
    bool skip = atom_is_symbol(action, "skip");
    bool follow = atom_is_symbol(action, "descend-follow");
    if (!skip && !follow && !atom_is_symbol(action, "descend"))
        return failed(arena, "fs:invalid-argument", "walk-step", walk->root, 0,
                      walk->observed, !walk->fault || walk->fault_position_known,
                      "expected skip, descend or descend-follow");
    if (walk->fault || walk->ended) return walk_current(arena, walk);
    if (!skip) {
        if (!walk->name)
            return failed(arena, "fs:invalid-argument", "walk-step", walk->root, 0,
                          walk->observed, true, "descent requires a pending entry");
        bool cycle;
        int code = enter_walk(walk, walk->name, walk->path, walk->relative, follow, &cycle);
        if (code)
            return failed(arena, cycle ? "fs:cycle" : fault_kind(code), "walk-step",
                          walk->path, code, walk->observed, true, strerror(code));
    }
    clear_walk_entry(walk);
    while (walk->top) {
        if (walk->observed == INT64_MAX) {
            walk->fault = EOVERFLOW; walk->fault_position_known = true; break;
        }
        errno = 0;
        struct dirent *entry = readdir(walk->top->directory);
        if (!entry) {
            if (errno) { walk->fault = errno; break; }
            FsWalkDirectory *top = walk->top;
            int status = closedir(top->directory), code = errno;
            top->directory = NULL;
            if (status < 0) {
                walk->fault = code; walk->fault_position_known = true; break;
            }
            walk->top = top->parent;
            free(top->path); free(top->relative); free(top);
            continue;
        }
        if (!strcmp(entry->d_name, ".") || !strcmp(entry->d_name, "..")) continue;
        walk->name = strdup(entry->d_name);
        walk->path = joined_path(walk->top->path, entry->d_name);
        int path_code = walk->path ? 0 : errno;
        walk->relative = joined_path(walk->top->relative, entry->d_name);
        if (!walk->name || !walk->path || !walk->relative) {
            walk->fault = !walk->name ? ENOMEM : path_code ? path_code : errno;
            clear_walk_entry(walk);
            break; /* readdir consumed a name which was not published */
        }
        walk->hint = entry->d_type;
        walk->observed++;
        return walk_current(arena, walk);
    }
    if (!walk->fault) walk->ended = true;
    return walk_current(arena, walk);
}

static Atom *walk_metadata(Arena *arena, FsWalk *walk, bool follow, MetadataExtra extra) {
    if (walk->fault || walk->ended) return walk_current(arena, walk);
    if (!walk->name)
        return failed(arena, "fs:invalid-argument", "walk-metadata", walk->root, 0,
                      walk->observed, true, "metadata requires a pending entry");
    struct stat info;
    if (fstatat(dirfd(walk->top->directory), walk->name, &info,
                follow ? 0 : AT_SYMLINK_NOFOLLOW) < 0)
        return os_failed(arena, "walk-metadata", walk->path, errno, walk->observed, true);
    return metadata_value(arena, &info, "walk-metadata", walk->path, walk->observed, extra);
}

static Atom *close_walk(CettaLibraryContext *ctx, Arena *arena, FsWalk *walk, uint64_t id) {
    Atom *result = atom_symbol(arena, "fs:closed");
    bool failed_close = false;
    for (FsWalkDirectory *top = walk->top; top; top = top->parent) {
        if (top->directory && closedir(top->directory) < 0 && !failed_close) {
            result = os_failed(arena, "close", top->path, errno, walk->observed, true);
            failed_close = true;
        }
        top->directory = NULL;
    }
    (void)cetta_native_handle_close(ctx, walk_kind, id);
    return result;
}

static Atom *next_entry(Arena *arena, FsCursor *cursor) {
    if (cursor->fault)
        return os_failed(arena, "next-entry", cursor->path, cursor->fault,
                         cursor->observed, false);
    if (cursor->directory_end)
        return atom_expr2(arena, atom_symbol(arena, "fs:end"),
                          atom_int(arena, (int64_t)cursor->observed));
    if (cursor->observed == INT64_MAX)
        return os_failed(arena, "next-entry", cursor->path, EOVERFLOW,
                         cursor->observed, true);
    struct dirent *entry;
    for (;;) {
        errno = 0;
        entry = readdir(cursor->directory);
        if (!entry) break;
        if (strcmp(entry->d_name, ".") && strcmp(entry->d_name, "..")) break;
    }
    if (!entry) {
        if (errno) {
            cursor->fault = errno;
            return os_failed(arena, "next-entry", cursor->path, cursor->fault,
                             cursor->observed, false);
        }
        cursor->directory_end = true;
        return atom_expr2(arena, atom_symbol(arena, "fs:end"),
                          atom_int(arena, (int64_t)cursor->observed));
    }
    return atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:entry"),
        atom_string(arena, entry->d_name), atom_symbol(arena, entry_hint(entry->d_type)),
        atom_int(arena, (int64_t)cursor->observed++)}, 4u);
}

static Atom *limit_exceeded(Arena *arena, const char *operation,
                            const char *path, uint64_t observed) {
    return failed(arena, "fs:limit-exceeded", operation, path, 0, observed,
                  false, "record exceeds maximum byte limit");
}

/* The next SIZE bytes of the buffer, as HEAD's. */
static Atom *taken(Arena *arena, FsCursor *cursor, const char *head, size_t size) {
    Atom *result = atom_expr3(arena, atom_symbol(arena, head),
        atom_string_n(arena, cursor->buf + cursor->buf_pos, size),
        atom_int(arena, (int64_t)cursor->observed));
    cursor->buf_pos += size;
    cursor->observed += size;
    return result;
}

/* Returns bytes read (>= 0), -1 on OS error (errno preserved), or -2 on host interrupt. */
static ssize_t read_retry_eintr(int fd, char *dst, size_t size) {
    for (;;) {
        if (eval_native_interrupted()) return -2;
        ssize_t count = read(fd, dst, size);
        if (count >= 0) return count;
        if (errno == EINTR) continue;
        return -1;
    }
}

/* Wait until CURSOR can read on.  Another branch can use it meanwhile, so what
 * its buffer holds is looked at afterwards.  False: the evaluation was stopped. */
static bool cursor_wait_readable(const FsCursor *cursor) {
    return !cursor->cell || cell_wait_readable(cursor->cell) || errno != EINTR;
}

static Atom *read_chunk(Arena *arena, FsCursor *cursor, int64_t requested,
                        bool *interrupted_out) {
    if (requested && !cursor->fault && !cursor->limit_fault &&
        cursor->buf_pos == cursor->buf_len && !cursor_wait_readable(cursor)) {
        *interrupted_out = true;
        return NULL;
    }
    if (cursor->limit_fault)
        return limit_exceeded(arena, "read-chunk", cursor->path, cursor->observed);
    if (cursor->fault)
        return os_failed(arena, "read-chunk", cursor->path, cursor->fault,
                         cursor->observed, false);
    int fd = cursor_fd(cursor);
    if (fd < 0)
        return os_failed(arena, "read-chunk", cursor->path, EBADF,
                         cursor->observed, false);
    if (!requested)
        return atom_expr3(arena, atom_symbol(arena, "fs:chunk"),
            atom_string(arena, ""), atom_int(arena, (int64_t)cursor->observed));
    /* A chunk is at most one native byte-string's representable length.
     * Large requests are allowed to return a short chunk; this is not EOF. */
    size_t size = (uint64_t)requested > UINT32_MAX ? UINT32_MAX : (size_t)requested;
    if (size > (uint64_t)SSIZE_MAX) size = (size_t)SSIZE_MAX;
    if (size > INT64_MAX - cursor->observed) size = (size_t)(INT64_MAX - cursor->observed);
    if (!size)
        return os_failed(arena, "read-chunk", cursor->path, EOVERFLOW,
                         cursor->observed, true);
    /* If buffered read-until left unread bytes, drain them before issuing a raw read. */
    if (cursor->buf_pos < cursor->buf_len) {
        size_t held = cursor->buf_len - cursor->buf_pos;
        return taken(arena, cursor, "fs:chunk", held < size ? held : size);
    }
    char *bytes = malloc(size);
    if (!bytes) return os_failed(arena, "read-chunk", cursor->path, ENOMEM,
                                 cursor->observed, true);
    ssize_t count = read_retry_eintr(fd, bytes, size);
    if (count == -2) {
        free(bytes);
        *interrupted_out = true;
        return NULL;
    }
    if (count < 0) {
        cursor->fault = errno;
        free(bytes);
        return os_failed(arena, "read-chunk", cursor->path, cursor->fault,
                         cursor->observed, false);
    }
    Atom *result = count ? atom_expr3(arena, atom_symbol(arena, "fs:chunk"),
        atom_string_n(arena, bytes, (size_t)count),
        atom_int(arena, (int64_t)cursor->observed))
        : atom_expr2(arena, atom_symbol(arena, "fs:end"),
            atom_int(arena, (int64_t)cursor->observed));
    cursor->observed += (uint64_t)count;
    free(bytes);
    return result;
}

/* A bounded observation at an explicit offset. It neither seeks the shared
 * descriptor nor advances/poisons the sequential cursor. */
static Atom *read_chunk_at(Arena *arena, FsCursor *cursor,
                           int64_t requested, int64_t offset) {
    int fd = cursor_fd(cursor);
    if (fd < 0)
        return os_failed(arena, "read-at", cursor->path, EBADF, offset, true);
    if ((int64_t)(off_t)offset != offset)
        return os_failed(arena, "read-at", cursor->path, EOVERFLOW, offset, true);
    if (!requested)
        return atom_expr3(arena, atom_symbol(arena, "fs:chunk"),
            atom_string(arena, ""), atom_int(arena, offset));
    size_t size = (uint64_t)requested > UINT32_MAX ? UINT32_MAX : (size_t)requested;
    if (size > (uint64_t)SSIZE_MAX) size = (size_t)SSIZE_MAX;
    if (size > (uint64_t)(INT64_MAX - offset)) size = (size_t)(INT64_MAX - offset);
    if (!size)
        return os_failed(arena, "read-at", cursor->path, EOVERFLOW, offset, true);
    char *bytes = malloc(size);
    if (!bytes)
        return os_failed(arena, "read-at", cursor->path, ENOMEM, offset, true);
    ssize_t count;
    do { count = pread(fd, bytes, size, (off_t)offset); }
    while (count < 0 && errno == EINTR && !eval_native_interrupted());
    Atom *result;
    if (count < 0)
        result = os_failed(arena, "read-at", cursor->path, errno, offset, true);
    else if (!count)
        result = atom_expr2(arena, atom_symbol(arena, "fs:end"), atom_int(arena, offset));
    else
        result = atom_expr3(arena, atom_symbol(arena, "fs:chunk"),
            atom_string_n(arena, bytes, (size_t)count), atom_int(arena, offset));
    free(bytes);
    return result;
}

/* The record at the cursor: up to and including DELIM, or the rest of the
 * file. The buffer grows to hold all of it, so a read that stops half-way has
 * lost nothing: the next call finds the bytes still there. */
static Atom *read_until(Arena *arena, FsCursor *cursor, int delim,
                        int64_t max_bytes, bool *interrupted_out) {
    if (cursor->limit_fault)
        return limit_exceeded(arena, "read-until", cursor->path, cursor->observed);
    if (cursor->fault)
        return os_failed(arena, "read-until", cursor->path, cursor->fault,
                         cursor->observed, false);
    /* A record is one native byte-string and ends at a representable offset. */
    uint64_t longest = INT64_MAX - cursor->observed;
    if (!longest)
        return os_failed(arena, "read-until", cursor->path, EOVERFLOW,
                         cursor->observed, true);
    if (longest > UINT32_MAX) longest = UINT32_MAX;
    size_t limit = (size_t)((uint64_t)max_bytes < longest ? (uint64_t)max_bytes : longest);
    size_t searched = 0u;
    for (;;) {
        size_t held = cursor->buf_len - cursor->buf_pos;
        size_t within = held < limit ? held : limit;
        const uint64_t at = cursor->observed;
        if (within > searched) {
            const char *record = cursor->buf + cursor->buf_pos;
            const char *end = memchr(record + searched, delim, within - searched);
            if (end)
                return taken(arena, cursor, "fs:record", (size_t)(end - record) + 1u);
        }
        if (held > limit) {
            if ((uint64_t)max_bytes > limit) {
                cursor->fault = EOVERFLOW;
                return os_failed(arena, "read-until", cursor->path, EOVERFLOW,
                                 cursor->observed, false);
            }
            cursor->limit_fault = true;
            return limit_exceeded(arena, "read-until", cursor->path, cursor->observed);
        }
        if (!cursor_wait_readable(cursor)) {
            *interrupted_out = true;
            return NULL;
        }
        if (cursor->observed != at || cursor->buf_len - cursor->buf_pos != held) {
            searched = 0u;
            continue;
        }
        searched = held;
        if (cursor->buf_pos) {
            memmove(cursor->buf, cursor->buf + cursor->buf_pos, held);
            cursor->buf_pos = 0u;
            cursor->buf_len = held;
        }
        if (held == cursor->buf_cap) {
            size_t larger = !held ? FS_CURSOR_BUF_SIZE : held <= SIZE_MAX / 2u ? 2u * held : SIZE_MAX;
            char *more = realloc(cursor->buf, larger);
            if (!more)
                return os_failed(arena, "read-until", cursor->path, ENOMEM,
                                 cursor->observed, true);
            cursor->buf = more;
            cursor->buf_cap = larger;
        }
        ssize_t got = read_retry_eintr(cursor_fd(cursor), cursor->buf + held, cursor->buf_cap - held);
        if (got == -2) {
            *interrupted_out = true;
            return NULL;
        }
        if (got < 0) {
            cursor->fault = errno;
            return os_failed(arena, "read-until", cursor->path, cursor->fault,
                             cursor->observed, false);
        }
        if (!got)
            return held ? taken(arena, cursor, "fs:record", held)
                : atom_expr2(arena, atom_symbol(arena, "fs:end"),
                             atom_int(arena, (int64_t)cursor->observed));
        cursor->buf_len += (size_t)got;
    }
}

/* The descriptor stands where the reader does: what read_until has read ahead
 * is given back.  Whoever moves, tells or shares the descriptor asks for this
 * first.  A descriptor that cannot be moved keeps what was read; the
 * operations that need a position fail on it anyway. */
static void cursor_settle(FsCursor *cursor) {
    size_t held = cursor->buf_len - cursor->buf_pos;
    if (held && lseek(cursor_fd(cursor), -(off_t)held, SEEK_CUR) < 0) return;
    cursor->buf_pos = cursor->buf_len = 0u;
}

bool cetta_fs_is_reader(Atom *answer) {
    uint64_t id;
    return cetta_native_handle_arg(answer, file_kind, &id);
}

void cetta_fs_close_owned_silent(CettaLibraryContext *ctx, Atom *owner) {
    uint64_t id;
    if (!ctx || !owner) return;
    FsCursor *cursor = cetta_native_handle_get_owned(ctx, file_kind, owner);
    if (!cursor || !cetta_native_handle_arg(owner, file_kind, &id)) return;
    (void)cetta_native_handle_close(ctx, file_kind, id);
}

static bool seek_whence(Atom *atom, int *whence) {
    if (atom_is_symbol(atom, "set")) { *whence = SEEK_SET; return true; }
    if (atom_is_symbol(atom, "current")) { *whence = SEEK_CUR; return true; }
    if (atom_is_symbol(atom, "end")) { *whence = SEEK_END; return true; }
    return false;
}

/* Reposition an owned reader or writer atomically via lseek(2). A refused seek
 * leaves both the kernel file offset and cursor state unchanged and does not
 * poison a healthy owner. A successful reader seek updates cursor->observed so
 * sequential reads through any alias immediately observe the new offset. */
static Atom *seek_cursor(Arena *arena, FsCursor *cursor, const char *kind,
                         int64_t offset, int whence) {
    if (cursor->fault)
        return os_failed(arena, "seek", cursor->path, cursor->fault,
                         cursor->observed, false);
    int fd = cursor_fd(cursor);
    if (fd < 0)
        return os_failed(arena, "seek", cursor->path, EBADF,
                         cursor->observed, false);
    if ((int64_t)(off_t)offset != offset)
        return os_failed(arena, "seek", cursor->path, EOVERFLOW,
                         cursor->observed, true);
    cursor_settle(cursor);
    off_t pos = lseek(fd, (off_t)offset, whence);
    if (pos < 0)
        return os_failed(arena, "seek", cursor->path, errno,
                         cursor->observed, true);
    if ((uintmax_t)pos > (uint64_t)INT64_MAX)
        return os_failed(arena, "seek", cursor->path, EOVERFLOW,
                         cursor->observed, false);
    if (kind == file_kind || kind == read_write_kind)
        cursor->observed = (uint64_t)pos;
    return atom_expr2(arena, atom_symbol(arena, "fs:offset"),
                      atom_int(arena, (int64_t)pos));
}

/* Every byte of a text, as a buffered Python stream's write and flush leave
 * it: short writes continue and signals resume. A fault keeps the owner open
 * and reports how many bytes the owner has written in all. */
static Atom *write_all(Arena *arena, FsCursor *cursor, const char *bytes, size_t len) {
    int fd = cursor_fd(cursor);
    if (fd < 0)
        return os_failed(arena, "write-all", cursor->path, EBADF, cursor->observed, false);
    cursor_settle(cursor);
    size_t done = 0u;
    while (done < len) {
        size_t size = len - done > (size_t)SSIZE_MAX ? (size_t)SSIZE_MAX : len - done;
        ssize_t count = write(fd, bytes + done, size);
        if (count < 0 && errno == EINTR && !eval_native_interrupted()) continue;
        if (count <= 0)
            return os_failed(arena, "write-all", cursor->path, count < 0 ? errno : EIO,
                             cursor->observed, true);
        done += (size_t)count;
        cursor->observed += (uint64_t)count;
    }
    return atom_expr2(arena, atom_symbol(arena, "fs:written"), atom_int(arena, (int64_t)len));
}

static Atom *sync_cursor(Arena *arena, FsCursor *cursor) {
    int fd = cursor_fd(cursor);
    if (fd < 0) return os_failed(arena, "sync", cursor->path, EBADF, cursor->observed, false);
    int status;
    do status = fsync(fd);
    while (status < 0 && errno == EINTR && !eval_native_interrupted());
    return status < 0 ? os_failed(arena, "sync", cursor->path, errno, cursor->observed, true)
                      : atom_symbol(arena, "fs:synced");
}

/* fchmod, as os.fchmod sets an open file's mode, resuming after a signal. */
static Atom *set_mode_cursor(Arena *arena, FsCursor *cursor, mode_t mode) {
    int fd = cursor_fd(cursor);
    if (fd < 0) return os_failed(arena, "set-mode", cursor->path, EBADF, cursor->observed, false);
    int status;
    do status = fchmod(fd, mode);
    while (status < 0 && errno == EINTR && !eval_native_interrupted());
    return status < 0 ? os_failed(arena, "set-mode", cursor->path, errno, cursor->observed, true)
                      : atom_symbol(arena, "fs:mode-set");
}

/* flock(2).  While it waits for another holder, other branches go on, one of
 * them perhaps the holder.  One of them may close CELL: then nothing is
 * locked, for the lock ends with its open file. */
static int file_lock(FsFdCell *cell, int operation) {
    int own = operation == LOCK_UN || (operation & LOCK_NB) ? -1 : fd_for_wait(cell->fd);
    int status = own < 0 ? -1 : flock(own, operation | LOCK_NB);
    if (own < 0 || (status < 0 && errno == EWOULDBLOCK)) {
        CettaOutsideWait outside = {0};
        if (own >= 0) outside = cetta_outside_wait_begin();
        do status = flock(own >= 0 ? own : cell->fd, operation);
        while (status < 0 && errno == EINTR && !eval_native_interrupted());
        int error = errno;
        cetta_outside_wait_end(&outside);
        errno = error;
        if (cell->fd < 0) {
            status = -1;
            errno = EBADF;
        }
    }
    int error = errno;
    if (own >= 0) (void)close(own);
    errno = error;
    return status;
}

/* A whole-file flock on the owner's open file description, as Python's
 * fcntl.flock takes it: it waits for a conflicting holder, and closing the
 * owner releases it. With LOCK_NB a conflicting holder answers fs:held at
 * once, where Python raises BlockingIOError. */
static Atom *lock_cursor(Arena *arena, FsCursor *cursor, int operation) {
    const char *name = operation == LOCK_UN ? "unlock" : "lock";
    int fd = cursor_fd(cursor);
    if (fd < 0) return os_failed(arena, name, cursor->path, EBADF, cursor->observed, false);
    int status = file_lock(cursor->cell, operation);
    if (status < 0 && (operation & LOCK_NB) && errno == EWOULDBLOCK) return atom_symbol(arena, "fs:held");
    if (status < 0) return os_failed(arena, name, cursor->path, errno, cursor->observed, true);
    return atom_symbol(arena, operation == LOCK_UN ? "fs:unlocked" : "fs:locked");
}

/* os.open's flags for writing, as a list of "append", "create", "truncate" and
 * "exclusive". Strings, since a PeTTa list headed by a function name such as
 * append would be called. */
static bool writer_flags(Atom *list, int *flags) {
    if (!list || list->kind != ATOM_EXPR) return false;
    *flags = O_WRONLY;
    for (CettaExprLen i = 0u; i < list->expr.len; i++) {
        Atom *flag = list->expr.elems[i];
        if (flag->kind != ATOM_GROUNDED || flag->ground.gkind != GV_STRING) return false;
        if (atom_string_equals_cstr(flag, "append")) *flags |= O_APPEND;
        else if (atom_string_equals_cstr(flag, "create")) *flags |= O_CREAT;
        else if (atom_string_equals_cstr(flag, "truncate")) *flags |= O_TRUNC;
        else if (atom_string_equals_cstr(flag, "exclusive")) *flags |= O_EXCL;
        else return false;
    }
    return true;
}

/* os.access's mode: F_OK when no permission is named, else the named "read",
 * "write" and "execute" permissions together. */
static bool access_mode(Atom *list, int *mode) {
    if (!list || list->kind != ATOM_EXPR) return false;
    *mode = F_OK;
    for (CettaExprLen i = 0u; i < list->expr.len; i++) {
        Atom *permission = list->expr.elems[i];
        if (permission->kind != ATOM_GROUNDED || permission->ground.gkind != GV_STRING) return false;
        if (atom_string_equals_cstr(permission, "read")) *mode |= R_OK;
        else if (atom_string_equals_cstr(permission, "write")) *mode |= W_OK;
        else if (atom_string_equals_cstr(permission, "execute")) *mode |= X_OK;
        else return false;
    }
    return true;
}

static bool mode_arg(Atom *value, mode_t *mode) {
    if (!value || value->kind != ATOM_GROUNDED || value->ground.gkind != GV_INT ||
        value->ground.ival < 0 || value->ground.ival > 07777) return false;
    *mode = (mode_t)value->ground.ival;
    return true;
}

/* The path as pathlib spells it: the anchor ("/", or exactly "//"), then the
 * parts without empty or "." parts, or "." when no part remains. */
static char *pathlib_spelling(const char *path) {
    size_t at = 0u, n = 0u;
    char *out = malloc(strlen(path) + 2u);
    if (!out) return NULL;
    if (path[0] == '/') {
        out[n++] = '/';
        if (path[1] == '/' && path[2] != '/') out[n++] = '/';
    }
    size_t root = n;
    while (path[at]) {
        while (path[at] == '/') at++;
        size_t start = at;
        while (path[at] && path[at] != '/') at++;
        size_t part = at - start;
        if (!part || (part == 1u && path[start] == '.')) continue;
        if (n > root) out[n++] = '/';
        memcpy(out + n, path + start, part);
        n += part;
    }
    if (!n) out[n++] = '.';
    out[n] = '\0';
    return out;
}

/* pathlib's parent of such a spelling, or NULL when the path is its own. */
static char *pathlib_parent(const char *path) {
    size_t root = path[0] != '/' ? 0u : path[1] == '/' ? 2u : 1u;
    size_t cut = strlen(path);
    if (cut == root || !strcmp(path, ".")) return NULL;
    while (cut > root && path[cut - 1u] != '/') cut--;
    if (cut == root) return strdup(root == 2u ? "//" : root ? "/" : ".");
    return strndup(path, cut - 1u);
}

static bool is_directory(const char *path) {
    struct stat info;
    return stat(path, &info) == 0 && S_ISDIR(info.st_mode);
}

/* Path.mkdir(mode, parents, exist_ok) as Python 3.12 runs it. When parents is
 * true, a missing parent is made with mode 0777 before the path is tried once
 * more; when exist_ok is true, an existing directory is accepted; any other
 * refusal keeps its errno and names the path whose mkdir refused. The umask
 * narrows both modes. */
static int make_directory(const char *path, mode_t mode, bool parents, bool exist_ok, char **refused) {
    if (mkdir(path, mode) == 0) return 0;
    int code = errno;
    if (code == ENOENT && parents) {
        char *parent = pathlib_parent(path);
        if (!parent) goto refuse;
        int status = make_directory(parent, 0777, true, true, refused);
        free(parent);
        if (status) return status;
        if (mkdir(path, mode) == 0) return 0;
        code = errno;
        if (code == ENOENT) goto refuse;
    }
    if (exist_ok && is_directory(path)) return 0;
refuse:
    *refused = strdup(path);
    return code;
}

static Atom *make_directories_ex(Arena *arena, const char *path, mode_t mode,
                                 bool parents, bool exist_ok) {
    char *spelling = pathlib_spelling(path), *refused = NULL;
    if (!spelling) return os_failed(arena, "make-directories", path, ENOMEM, 0u, true);
    int code = make_directory(spelling, mode, parents, exist_ok, &refused);
    Atom *value = code ? os_failed(arena, "make-directories", refused ? refused : spelling,
                                   code, 0u, true) : atom_unit(arena);
    free(refused);
    free(spelling);
    return value;
}

typedef struct {
    char *link;
    char *target; /* NULL while actively resolving (cycle detection) */
} ResolveSeen;

typedef struct {
    ResolveSeen *items;
    size_t count;
    size_t cap;
} ResolveSeenTable;

static void resolve_seen_free(ResolveSeenTable *t) {
    for (size_t i = 0u; i < t->count; i++) {
        free(t->items[i].link);
        free(t->items[i].target);
    }
    free(t->items);
    t->items = NULL;
    t->count = 0u;
    t->cap = 0u;
}

static ssize_t resolve_seen_find(const ResolveSeenTable *t, const char *link) {
    for (size_t i = 0u; i < t->count; i++) {
        if (strcmp(t->items[i].link, link) == 0) return (ssize_t)i;
    }
    return -1;
}

static ssize_t resolve_seen_insert(ResolveSeenTable *t, const char *link) {
    if (t->count == t->cap) {
        size_t ncap = t->cap ? t->cap * 2u : 16u;
        ResolveSeen *ni = realloc(t->items, ncap * sizeof(*ni));
        if (!ni) return -1;
        t->items = ni;
        t->cap = ncap;
    }
    char *copy = strdup(link);
    if (!copy) return -1;
    size_t idx = t->count++;
    t->items[idx].link = copy;
    t->items[idx].target = NULL;
    return (ssize_t)idx;
}

static char *resolve_getcwd(int *err_out) {
    size_t cap = 256u;
    for (;;) {
        char *buf = malloc(cap);
        if (!buf) { *err_out = ENOMEM; return NULL; }
        if (getcwd(buf, cap)) return buf;
        int e = errno;
        free(buf);
        if (e != ERANGE || cap >= (size_t)1u << 20) {
            *err_out = e;
            return NULL;
        }
        cap *= 2u;
    }
}

static char *resolve_readlink(const char *path, int *err_out) {
    size_t cap = 256u;
    for (;;) {
        char *buf = malloc(cap);
        if (!buf) { *err_out = ENOMEM; return NULL; }
        ssize_t n = readlink(path, buf, cap - 1u);
        if (n < 0) {
            *err_out = errno;
            free(buf);
            return NULL;
        }
        if ((size_t)n < cap - 1u) {
            buf[n] = '\0';
            return buf;
        }
        free(buf);
        if (cap >= (size_t)1u << 20) {
            *err_out = ENAMETOOLONG;
            return NULL;
        }
        cap *= 2u;
    }
}

static char *resolve_join_comp(const char *base, const char *comp, size_t clen) {
    size_t blen = strlen(base);
    bool need_sep = !(blen == 1u && base[0] == '/');
    char *out = malloc(blen + (need_sep ? 1u : 0u) + clen + 1u);
    if (!out) return NULL;
    memcpy(out, base, blen);
    size_t pos = blen;
    if (need_sep) out[pos++] = '/';
    memcpy(out + pos, comp, clen);
    out[pos + clen] = '\0';
    return out;
}

static void resolve_pop_parent(char *base) {
    size_t len = strlen(base);
    while (len > 1u && base[len - 1u] == '/') base[--len] = '\0';
    if (len <= 1u) return;
    char *slash = strrchr(base, '/');
    if (!slash || slash == base) {
        base[0] = '/';
        base[1] = '\0';
    } else {
        *slash = '\0';
    }
}

/* A cycle met without strict resolution stops the walk: the path is kept as
 * the revisited link with what remains of every pending component list
 * appended, as posixpath.realpath(strict=False) returns it. */
#define RESOLVE_CYCLE_KEPT (-1)

static int resolve_append_rest(char **base_io, const char *rest) {
    if (!*rest) return 0;
    char *joined = resolve_join_comp(*base_io, rest, strlen(rest));
    if (!joined) return ENOMEM;
    free(*base_io);
    *base_io = joined;
    return 0;
}

/* posixpath.normpath of an absolute path, which abspath applies to what
 * realpath returns: empty and "." names dropped, ".." taking back a name. */
static char *resolve_normalize(const char *path) {
    size_t len = strlen(path);
    char *out = malloc(len + 2u);
    if (!out) return NULL;
    size_t pos = 0u;
    out[pos++] = '/';
    const char *p = path;
    while (*p) {
        while (*p == '/') p++;
        if (!*p) break;
        const char *slash = strchr(p, '/');
        size_t clen = slash ? (size_t)(slash - p) : strlen(p);
        if (clen == 1u && p[0] == '.') {
            /* nothing */
        } else if (clen == 2u && p[0] == '.' && p[1] == '.') {
            while (pos > 1u && out[pos - 1u] != '/') pos--;
            if (pos > 1u) pos--;
        } else {
            if (pos > 1u) out[pos++] = '/';
            memcpy(out + pos, p, clen);
            pos += clen;
        }
        p += clen;
    }
    out[pos] = '\0';
    return out;
}

static int resolve_walk(char **base_io, const char *rest, bool strict,
                        ResolveSeenTable *seen, unsigned depth, char **fail_path) {
    if (depth > 64u) {
        *fail_path = strdup(*base_io);
        return ELOOP;
    }
    const char *p = rest;
    if (*p == '/') {
        char *root = strdup("/");
        if (!root) return ENOMEM;
        free(*base_io);
        *base_io = root;
        while (*p == '/') p++;
    }
    while (*p != '\0') {
        while (*p == '/') p++;
        if (*p == '\0') break;
        const char *slash = strchr(p, '/');
        size_t clen = slash ? (size_t)(slash - p) : strlen(p);
        const char *next_rest = slash ? slash + 1 : "";
        if (clen == 1u && p[0] == '.') {
            p = next_rest;
            continue;
        }
        if (clen == 2u && p[0] == '.' && p[1] == '.') {
            resolve_pop_parent(*base_io);
            p = next_rest;
            continue;
        }
        char *candidate = resolve_join_comp(*base_io, p, clen);
        if (!candidate) return ENOMEM;
        struct stat st;
        bool is_link = false;
        if (lstat(candidate, &st) == 0) {
            is_link = S_ISLNK(st.st_mode);
        } else {
            int e = errno;
            if (strict) {
                *fail_path = candidate;
                return e;
            }
            /* non-strict: accept unresolved component and keep normalizing */
            is_link = false;
        }
        if (!is_link) {
            free(*base_io);
            *base_io = candidate;
            p = next_rest;
            continue;
        }
        ssize_t found = resolve_seen_find(seen, candidate);
        if (found >= 0) {
            if (seen->items[found].target != NULL) {
                char *cached = strdup(seen->items[found].target);
                free(candidate);
                if (!cached) return ENOMEM;
                free(*base_io);
                *base_io = cached;
                p = next_rest;
                continue;
            }
            /* A cycle: strict resolution stats the revisited link, which
             * fails with ELOOP naming it alone; otherwise the walk keeps the
             * cycle unresolved and its caller decides. */
            if (strict) {
                *fail_path = candidate;
                return ELOOP;
            }
            free(*base_io);
            *base_io = candidate;
            int append_err = resolve_append_rest(base_io, next_rest);
            return append_err ? append_err : RESOLVE_CYCLE_KEPT;
        }
        int rl_err = 0;
        char *target = resolve_readlink(candidate, &rl_err);
        if (!target) {
            if (strict) {
                *fail_path = candidate;
                return rl_err;
            }
            free(*base_io);
            *base_io = candidate;
            p = next_rest;
            continue;
        }
        ssize_t slot = resolve_seen_insert(seen, candidate);
        if (slot < 0) {
            free(target);
            free(candidate);
            return ENOMEM;
        }
        int rc = resolve_walk(base_io, target, strict, seen, depth + 1u, fail_path);
        free(target);
        if (rc == RESOLVE_CYCLE_KEPT) {
            free(candidate);
            int append_err = resolve_append_rest(base_io, next_rest);
            return append_err ? append_err : RESOLVE_CYCLE_KEPT;
        }
        if (rc != 0) {
            free(candidate);
            return rc;
        }
        char *resolved_copy = strdup(*base_io);
        free(candidate);
        if (!resolved_copy) return ENOMEM;
        seen->items[slot].target = resolved_copy;
        p = next_rest;
    }
    return 0;
}

/* strict is os.path.realpath(strict=True) and Path.resolve(strict=True): a
 * missing name or a cycle fails.  non-strict is Path.resolve(strict=False):
 * missing names are kept, and a cycle kept unresolved fails only when a stat
 * of the result meets ELOOP.  keep-cycles is os.path.realpath(strict=False):
 * the cycle stays unresolved in the result. */
typedef enum { RESOLVE_STRICT, RESOLVE_NON_STRICT, RESOLVE_KEEP_CYCLES } ResolveMode;

static Atom *resolve_path_op(Arena *arena, const char *path, ResolveMode mode) {
    bool strict = mode == RESOLVE_STRICT;
    char *base = NULL;
    const char *rest = path;
    if (path[0] == '/') {
        base = strdup("/");
        if (!base) return os_failed(arena, "resolve-path", path, ENOMEM, 0u, true);
        rest = path + 1;
    } else {
        int cwd_err = 0;
        base = resolve_getcwd(&cwd_err);
        if (!base) return os_failed(arena, "resolve-path", path, cwd_err, 0u, true);
    }
    ResolveSeenTable seen = {0};
    char *fail_path = NULL;
    int rc = resolve_walk(&base, rest, strict, &seen, 0u, &fail_path);
    resolve_seen_free(&seen);
    Atom *result = NULL;
    if (rc == RESOLVE_CYCLE_KEPT) {
        char *kept = resolve_normalize(base);
        if (!kept) {
            rc = ENOMEM;
        } else {
            free(base);
            base = kept;
            struct stat st;
            rc = 0;
            if (mode == RESOLVE_NON_STRICT && stat(base, &st) < 0 && errno == ELOOP) {
                rc = ELOOP;
                fail_path = strdup(base);
            }
        }
    }
    if (rc == 0) {
        result = atom_expr2(arena, atom_symbol(arena, "fs:resolved"), atom_string(arena, base));
    } else if (rc == ELOOP) {
        result = failed(arena, "fs:loop", "resolve-path", fail_path ? fail_path : path,
                        ELOOP, 0u, true, strerror(ELOOP));
    } else {
        result = os_failed(arena, "resolve-path", fail_path ? fail_path : path, rc, 0u, true);
    }
    free(fail_path);
    free(base);
    return result;
}

/* follow and no-follow, each also with a -modified variant that adds the
 * modification time to the answer and a -permissions variant that adds the
 * permission bits. */
static bool link_mode(Atom *atom, bool *follow, MetadataExtra *extra) {
    if (atom && atom->kind == ATOM_EXPR && atom->expr.len == 2u &&
        atom_is_symbol(atom->expr.elems[0], "fs:observed-v2")) {
        Atom *policy = atom->expr.elems[1];
        if (!atom_is_symbol(policy, "follow") && !atom_is_symbol(policy, "no-follow")) return false;
        *follow = atom_is_symbol(policy, "follow"); *extra = METADATA_OBSERVED; return true;
    }
    static const struct { const char *name; bool follow; MetadataExtra extra; } modes[] = {
        {"follow", true, METADATA_PLAIN}, {"no-follow", false, METADATA_PLAIN},
        {"follow-modified", true, METADATA_MODIFIED}, {"no-follow-modified", false, METADATA_MODIFIED},
        {"follow-observed", true, METADATA_OBSERVED}, {"no-follow-observed", false, METADATA_OBSERVED},
        {"follow-permissions", true, METADATA_PERMISSIONS},
        {"no-follow-permissions", false, METADATA_PERMISSIONS},
    };
    for (size_t i = 0u; i < sizeof(modes) / sizeof(modes[0]); i++)
        if (atom_is_symbol(atom, modes[i].name)) {
            *follow = modes[i].follow;
            *extra = modes[i].extra;
            return true;
        }
    return false;
}

/* ── POSIX glob matching CPython glob.glob semantics ─────────────────────── */

enum { FS_GLOB_MAX_DEPTH = 256u };

typedef struct {
    char **items;
    size_t *lens;
    bool *maybe_dir;
    size_t len;
    size_t cap;
} GlobList;

static void glob_list_free(GlobList *list) {
    if (!list) return;
    for (size_t i = 0u; i < list->len; ++i) free(list->items[i]);
    free(list->items);
    free(list->lens);
    free(list->maybe_dir);
    list->items = NULL;
    list->lens = NULL;
    list->maybe_dir = NULL;
    list->len = 0u;
    list->cap = 0u;
}

static bool glob_list_push_owned(GlobList *list, char *owned, size_t len, bool maybe_dir) {
    if (!owned) return false;
    if (list->len == list->cap) {
        size_t next = list->cap ? list->cap * 2u : 16u;
        if (next < list->cap || next > SIZE_MAX / sizeof(char *)) {
            free(owned);
            return false;
        }
        char **ni = realloc(list->items, next * sizeof(char *));
        if (!ni) { free(owned); return false; }
        list->items = ni;
        size_t *nl = realloc(list->lens, next * sizeof(size_t));
        if (!nl) { free(owned); return false; }
        list->lens = nl;
        bool *nm = realloc(list->maybe_dir, next * sizeof(bool));
        if (!nm) { free(owned); return false; }
        list->maybe_dir = nm;
        list->cap = next;
    }
    list->items[list->len] = owned;
    list->lens[list->len] = len;
    list->maybe_dir[list->len] = maybe_dir;
    list->len++;
    return true;
}

static bool glob_list_push_copy(GlobList *list, const char *s, size_t len, bool maybe_dir) {
    char *copy = malloc(len + 1u);
    if (!copy) return false;
    if (len) memcpy(copy, s, len);
    copy[len] = '\0';
    return glob_list_push_owned(list, copy, len, maybe_dir);
}

static bool glob_has_magic(const char *s, size_t len) {
    for (size_t i = 0u; i < len; ++i)
        if (s[i] == '*' || s[i] == '?' || s[i] == '[') return true;
    return false;
}

static bool glob_is_hidden(const char *s, size_t len) {
    return len > 0u && s[0] == '.';
}

static bool glob_is_recursive(const char *s, size_t len) {
    return len == 2u && s[0] == '*' && s[1] == '*';
}

typedef enum {
    FS_GLOB_MODE_RAW = 0,
    FS_GLOB_MODE_SURROGATEPASS = 1,
    FS_GLOB_MODE_BYTES = 2
} FsGlobMode;

typedef enum {
    FS_GLOB_ERR_NONE = 0,
    FS_GLOB_ERR_INTERRUPTED,
    FS_GLOB_ERR_NOMEM,
    FS_GLOB_ERR_OVERFLOW,
    FS_GLOB_ERR_NUL_PATH,
    FS_GLOB_ERR_SURROGATE
} FsGlobErrKind;

typedef struct {
    FsGlobMode mode;
    FsGlobErrKind err_kind;
    CettaFsCodecError codec_err;
} FsGlobCtx;

static int fs_codec_tensor_u8(Atom *arg, uint8_t **out, size_t *out_len);

static void glob_decode_unit(FsGlobMode mode, const char *s, size_t len, size_t pos,
                             uint32_t *scalar_out, uint32_t *width_out) {
    if (mode == FS_GLOB_MODE_BYTES) {
        *scalar_out = (uint32_t)(uint8_t)s[pos];
        *width_out = 1u;
        return;
    }
    uint32_t scalar = 0u, width = 1u;
    bool ok = (mode == FS_GLOB_MODE_SURROGATEPASS)
        ? cetta_utf8_decode_surrogatepass((const uint8_t *)s, len, pos, &scalar, &width)
        : cetta_utf8_decode_one((const uint8_t *)s, len, pos, &scalar, &width);
    if (ok) {
        *scalar_out = scalar;
        *width_out = width;
    } else {
        /* PEP 383 surrogateescape mapping for non-UTF-8 raw POSIX filename bytes. */
        *scalar_out = 0xDC00u + (uint32_t)(uint8_t)s[pos];
        *width_out = 1u;
    }
}

static size_t glob_bracket_close(const char *pat, size_t pat_len, size_t start) {
    size_t j = start;
    if (j < pat_len && pat[j] == '!') j++;
    if (j < pat_len && pat[j] == ']') j++;
    while (j < pat_len && pat[j] != ']') j++;
    return j < pat_len ? j : SIZE_MAX;
}

static bool glob_bracket_match(FsGlobMode mode, const char *pat, size_t start,
                               size_t close_j, uint32_t target) {
    bool negate = (start < close_j && pat[start] == '!');
    size_t p = negate ? start + 1u : start;
    bool in_set = false;
    while (p < close_j) {
        uint32_t c1 = 0u, w1 = 1u;
        glob_decode_unit(mode, pat, close_j, p, &c1, &w1);
        size_t next = p + (size_t)w1;
        if (next < close_j && pat[next] == '-' && next + 1u < close_j) {
            uint32_t c2 = 0u, w2 = 1u;
            glob_decode_unit(mode, pat, close_j, next + 1u, &c2, &w2);
            if (c1 <= target && target <= c2) in_set = true;
            p = next + 1u + (size_t)w2;
        } else {
            if (target == c1) in_set = true;
            p = next;
        }
    }
    return negate ? !in_set : in_set;
}

/* Linear-stack, O(|pat| * |str|) CPython fnmatchcase across raw/surrogatepass/bytes modes. */
static bool glob_fnmatch(FsGlobMode mode, const char *pat, size_t pat_len,
                         const char *str, size_t str_len) {
    size_t pi = 0u, si = 0u;
    size_t star_pi = SIZE_MAX, star_si = 0u;
    while (si < str_len) {
        if (pi < pat_len && pat[pi] == '*') {
            while (pi < pat_len && pat[pi] == '*') pi++;
            star_pi = pi;
            star_si = si;
        } else if (pi < pat_len && pat[pi] == '?') {
            uint32_t sc = 0u, sw = 1u;
            glob_decode_unit(mode, str, str_len, si, &sc, &sw);
            pi++;
            si += (size_t)sw;
        } else if (pi < pat_len && pat[pi] == '[') {
            size_t close_j = glob_bracket_close(pat, pat_len, pi + 1u);
            uint32_t sc = 0u, sw = 1u;
            glob_decode_unit(mode, str, str_len, si, &sc, &sw);
            if (close_j == SIZE_MAX) {
                if (sc == (uint32_t)'[') {
                    pi++;
                    si += (size_t)sw;
                    continue;
                }
                goto backtrack;
            }
            if (glob_bracket_match(mode, pat, pi + 1u, close_j, sc)) {
                pi = close_j + 1u;
                si += (size_t)sw;
                continue;
            }
            goto backtrack;
        } else if (pi < pat_len) {
            uint32_t pc = 0u, pw = 1u, sc = 0u, sw = 1u;
            glob_decode_unit(mode, pat, pat_len, pi, &pc, &pw);
            glob_decode_unit(mode, str, str_len, si, &sc, &sw);
            if (pc == sc) {
                pi += (size_t)pw;
                si += (size_t)sw;
                continue;
            }
            goto backtrack;
        } else {
        backtrack:
            if (star_pi == SIZE_MAX) return false;
            uint32_t sc = 0u, sw = 1u;
            glob_decode_unit(mode, str, str_len, star_si, &sc, &sw);
            star_si += (size_t)sw;
            si = star_si;
            pi = star_pi;
        }
    }
    while (pi < pat_len && pat[pi] == '*') pi++;
    return pi == pat_len;
}

static void glob_posix_split(const char *p, size_t len,
                             size_t *head_len_out, size_t *tail_off_out,
                             size_t *tail_len_out) {
    size_t split_pos = 0u;
    for (size_t k = len; k > 0u; --k) {
        if (p[k - 1u] == '/') {
            split_pos = k;
            break;
        }
    }
    size_t head_len = split_pos;
    bool all_slash = true;
    for (size_t k = 0u; k < head_len; ++k) {
        if (p[k] != '/') {
            all_slash = false;
            break;
        }
    }
    if (head_len > 0u && !all_slash) {
        while (head_len > 0u && p[head_len - 1u] == '/') head_len--;
    }
    *head_len_out = head_len;
    *tail_off_out = split_pos;
    *tail_len_out = len - split_pos;
}

static char *glob_posix_join(const char *a, size_t a_len,
                             const char *b, size_t b_len, size_t *out_len) {
    if (b_len > 0u && b[0] == '/') {
        char *res = malloc(b_len + 1u);
        if (!res) return NULL;
        memcpy(res, b, b_len);
        res[b_len] = '\0';
        if (out_len) *out_len = b_len;
        return res;
    }
    if (a_len == 0u) {
        char *res = malloc(b_len + 1u);
        if (!res) return NULL;
        if (b_len) memcpy(res, b, b_len);
        res[b_len] = '\0';
        if (out_len) *out_len = b_len;
        return res;
    }
    bool need_slash = a[a_len - 1u] != '/';
    if (b_len > SIZE_MAX - 1u - (size_t)need_slash ||
        a_len > SIZE_MAX - 1u - (size_t)need_slash - b_len)
        return NULL;
    size_t total = a_len + (size_t)need_slash + b_len;
    char *res = malloc(total + 1u);
    if (!res) return NULL;
    memcpy(res, a, a_len);
    if (need_slash) res[a_len] = '/';
    if (b_len) memcpy(res + a_len + (size_t)need_slash, b, b_len);
    res[total] = '\0';
    if (out_len) *out_len = total;
    return res;
}

/* Matches CPython glob._join(a, b): empty operand returns the other verbatim. */
static char *glob_join_nonempty(const char *a, size_t a_len,
                                const char *b, size_t b_len, size_t *out_len) {
    if (a_len == 0u) {
        char *res = malloc(b_len + 1u);
        if (!res) return NULL;
        if (b_len) memcpy(res, b, b_len);
        res[b_len] = '\0';
        if (out_len) *out_len = b_len;
        return res;
    }
    if (b_len == 0u) {
        char *res = malloc(a_len + 1u);
        if (!res) return NULL;
        memcpy(res, a, a_len);
        res[a_len] = '\0';
        if (out_len) *out_len = a_len;
        return res;
    }
    return glob_posix_join(a, a_len, b, b_len, out_len);
}

/* Encode a traversal path to a NUL-free C string for an OS syscall.
 * Returns 1 with *path_out ready (free *owned_out if non-NULL),
 *         0 if path cannot exist (NUL/non-PEP-383 surrogate with fail_on_error=false),
 *        -1 on fatal error (gctx->err_kind populated). */
static int glob_encode_syscall_path(FsGlobCtx *gctx, const char *path, size_t path_len,
                                    bool fail_on_error, const char **path_out,
                                    char **owned_out) {
    *path_out = NULL;
    *owned_out = NULL;
    if (gctx->mode == FS_GLOB_MODE_RAW) {
        *path_out = path;
        return 1;
    }
    if (gctx->mode == FS_GLOB_MODE_BYTES) {
        if (path_len > 0u && memchr(path, 0, path_len) != NULL) {
            if (fail_on_error) {
                gctx->err_kind = FS_GLOB_ERR_NUL_PATH;
                return -1;
            }
            return 0;
        }
        *path_out = path;
        return 1;
    }
    char *enc = NULL;
    size_t enc_len = 0u;
    CettaFsCodecError err = {0};
    CettaFsCodecStatus st = cetta_fs_os_encode(path, path_len, &enc, &enc_len, &err);
    if (st == CETTA_FS_CODEC_SURROGATE_ERROR) {
        if (fail_on_error) {
            gctx->err_kind = FS_GLOB_ERR_SURROGATE;
            gctx->codec_err = err;
            return -1;
        }
        return 0;
    }
    if (st == CETTA_FS_CODEC_OVERFLOW) {
        gctx->err_kind = FS_GLOB_ERR_OVERFLOW;
        return -1;
    }
    if (st != CETTA_FS_CODEC_OK) {
        gctx->err_kind = FS_GLOB_ERR_NOMEM;
        return -1;
    }
    if (enc_len > 0u && memchr(enc, 0, enc_len) != NULL) {
        free(enc);
        if (fail_on_error) {
            gctx->err_kind = FS_GLOB_ERR_NUL_PATH;
            return -1;
        }
        return 0;
    }
    *path_out = enc;
    *owned_out = enc;
    return 1;
}

static bool glob_lexists(FsGlobCtx *gctx, const char *path, size_t path_len, bool *exists_out) {
    *exists_out = false;
    if (!path || path_len == 0u) return true;
    const char *sys_path = NULL;
    char *owned = NULL;
    int rc = glob_encode_syscall_path(gctx, path, path_len, false, &sys_path, &owned);
    if (rc < 0) return false;
    if (rc == 0) return true;
    struct stat st;
    *exists_out = (sys_path[0] != '\0' && lstat(sys_path, &st) == 0);
    free(owned);
    return true;
}

static bool glob_isdir(FsGlobCtx *gctx, const char *path, size_t path_len, bool *isdir_out) {
    *isdir_out = false;
    if (!path || path_len == 0u) return true;
    const char *sys_path = NULL;
    char *owned = NULL;
    int rc = glob_encode_syscall_path(gctx, path, path_len, false, &sys_path, &owned);
    if (rc < 0) return false;
    if (rc == 0) return true;
    struct stat st;
    *isdir_out = (sys_path[0] != '\0' && stat(sys_path, &st) == 0 && S_ISDIR(st.st_mode));
    free(owned);
    return true;
}

static bool glob_listdir(FsGlobCtx *gctx, const char *dirname, size_t dirname_len,
                         bool dironly, GlobList *out) {
    const char *open_path = ".";
    char *owned_dir = NULL;
    if (dirname_len > 0u) {
        int rc = glob_encode_syscall_path(gctx, dirname, dirname_len, true, &open_path, &owned_dir);
        if (rc <= 0) return false;
    }
    DIR *dir = opendir(open_path);
    free(owned_dir);
    if (!dir) return true; /* Missing, non-directory, EACCES, ELOOP -> empty. */
    int dfd = dirfd(dir);
    struct dirent *entry;
    while ((entry = readdir(dir)) != NULL) {
        if (eval_native_interrupted()) {
            gctx->err_kind = FS_GLOB_ERR_INTERRUPTED;
            closedir(dir);
            return false;
        }
        const char *ename = entry->d_name;
        if (ename[0] == '.' && (ename[1] == '\0' || (ename[1] == '.' && ename[2] == '\0')))
            continue;
        bool is_dir = false;
        bool maybe_dir = false;
        if (entry->d_type == DT_DIR) {
            is_dir = true;
            maybe_dir = true;
        } else if (entry->d_type == DT_LNK || entry->d_type == DT_UNKNOWN) {
            maybe_dir = true;
            if (dironly) {
                struct stat st;
                if (dfd >= 0 && fstatat(dfd, ename, &st, 0) == 0 && S_ISDIR(st.st_mode))
                    is_dir = true;
            }
        }
        if (dironly && !is_dir) continue;
        size_t ename_len = strlen(ename);
        if (gctx->mode == FS_GLOB_MODE_SURROGATEPASS) {
            char *dec = NULL;
            size_t dec_len = 0u;
            CettaFsCodecStatus st = cetta_fs_os_decode(ename, ename_len, &dec, &dec_len);
            if (st != CETTA_FS_CODEC_OK) {
                gctx->err_kind = (st == CETTA_FS_CODEC_OVERFLOW) ? FS_GLOB_ERR_OVERFLOW : FS_GLOB_ERR_NOMEM;
                closedir(dir);
                return false;
            }
            if (!glob_list_push_owned(out, dec, dec_len, maybe_dir)) {
                gctx->err_kind = FS_GLOB_ERR_NOMEM;
                closedir(dir);
                return false;
            }
        } else {
            if (!glob_list_push_copy(out, ename, ename_len, maybe_dir)) {
                gctx->err_kind = FS_GLOB_ERR_NOMEM;
                closedir(dir);
                return false;
            }
        }
    }
    closedir(dir);
    return true;
}

static bool glob_glob0(FsGlobCtx *gctx, const char *dirname, size_t dirname_len,
                       const char *basename, size_t basename_len,
                       GlobList *out) {
    if (basename_len > 0u) {
        size_t full_len = 0u;
        char *full = glob_join_nonempty(dirname, dirname_len, basename, basename_len, &full_len);
        if (!full) {
            gctx->err_kind = FS_GLOB_ERR_NOMEM;
            return false;
        }
        bool exists = false;
        bool ok = glob_lexists(gctx, full, full_len, &exists);
        free(full);
        if (!ok) return false;
        if (exists && !glob_list_push_copy(out, basename, basename_len, false)) {
            gctx->err_kind = FS_GLOB_ERR_NOMEM;
            return false;
        }
        return true;
    }
    bool isdir = false;
    if (!glob_isdir(gctx, dirname, dirname_len, &isdir)) return false;
    if (isdir) {
        if (!glob_list_push_copy(out, "", 0u, false)) {
            gctx->err_kind = FS_GLOB_ERR_NOMEM;
            return false;
        }
    }
    return true;
}

static bool glob_glob1(FsGlobCtx *gctx, const char *dirname, size_t dirname_len,
                       const char *pattern, size_t pattern_len,
                       bool dironly, bool include_hidden,
                       GlobList *out) {
    GlobList names = {0};
    if (!glob_listdir(gctx, dirname, dirname_len, dironly, &names)) {
        glob_list_free(&names);
        return false;
    }
    bool allow_hidden = include_hidden || glob_is_hidden(pattern, pattern_len);
    for (size_t i = 0u; i < names.len; ++i) {
        if (!allow_hidden && glob_is_hidden(names.items[i], names.lens[i]))
            continue;
        if (!glob_fnmatch(gctx->mode, pattern, pattern_len, names.items[i], names.lens[i]))
            continue;
        if (!glob_list_push_copy(out, names.items[i], names.lens[i], names.maybe_dir[i])) {
            gctx->err_kind = FS_GLOB_ERR_NOMEM;
            glob_list_free(&names);
            return false;
        }
    }
    glob_list_free(&names);
    return true;
}

static bool glob_rlistdir(FsGlobCtx *gctx, const char *dirname, size_t dirname_len,
                          bool dironly, bool include_hidden, uint32_t depth,
                          GlobList *out) {
    if (depth > FS_GLOB_MAX_DEPTH) return true;
    GlobList names = {0};
    if (!glob_listdir(gctx, dirname, dirname_len, dironly, &names)) {
        glob_list_free(&names);
        return false;
    }
    for (size_t i = 0u; i < names.len; ++i) {
        if (eval_native_interrupted()) {
            gctx->err_kind = FS_GLOB_ERR_INTERRUPTED;
            glob_list_free(&names);
            return false;
        }
        const char *x = names.items[i];
        size_t x_len = names.lens[i];
        if (!include_hidden && glob_is_hidden(x, x_len)) continue;
        if (!glob_list_push_copy(out, x, x_len, names.maybe_dir[i])) {
            gctx->err_kind = FS_GLOB_ERR_NOMEM;
            glob_list_free(&names);
            return false;
        }
        if (!names.maybe_dir[i]) continue;
        size_t sub_dir_len = 0u;
        char *sub_dir = dirname_len > 0u
            ? glob_join_nonempty(dirname, dirname_len, x, x_len, &sub_dir_len)
            : glob_join_nonempty("", 0u, x, x_len, &sub_dir_len);
        if (!sub_dir) {
            gctx->err_kind = FS_GLOB_ERR_NOMEM;
            glob_list_free(&names);
            return false;
        }
        GlobList sub = {0};
        bool ok = glob_rlistdir(gctx, sub_dir, sub_dir_len, dironly, include_hidden,
                                depth + 1u, &sub);
        free(sub_dir);
        if (!ok) {
            glob_list_free(&sub);
            glob_list_free(&names);
            return false;
        }
        for (size_t j = 0u; j < sub.len; ++j) {
            size_t joined_len = 0u;
            char *joined = glob_join_nonempty(x, x_len, sub.items[j], sub.lens[j], &joined_len);
            if (!joined || !glob_list_push_owned(out, joined, joined_len, sub.maybe_dir[j])) {
                gctx->err_kind = FS_GLOB_ERR_NOMEM;
                glob_list_free(&sub);
                glob_list_free(&names);
                return false;
            }
        }
        glob_list_free(&sub);
    }
    glob_list_free(&names);
    return true;
}

static bool glob_glob2(FsGlobCtx *gctx, const char *dirname, size_t dirname_len,
                       bool dironly, bool include_hidden, uint32_t depth,
                       GlobList *out) {
    bool push_empty = (dirname_len == 0u);
    if (!push_empty) {
        if (!glob_isdir(gctx, dirname, dirname_len, &push_empty)) return false;
    }
    if (push_empty) {
        if (!glob_list_push_copy(out, "", 0u, true)) {
            gctx->err_kind = FS_GLOB_ERR_NOMEM;
            return false;
        }
    }
    return glob_rlistdir(gctx, dirname, dirname_len, dironly, include_hidden, depth, out);
}

static bool glob_iglob(FsGlobCtx *gctx, const char *pathname, size_t pat_len,
                       const char *root_dir, size_t root_len,
                       bool recursive, bool dironly, bool include_hidden,
                       uint32_t depth, GlobList *out) {
    if (depth > FS_GLOB_MAX_DEPTH) return true;
    if (eval_native_interrupted()) {
        gctx->err_kind = FS_GLOB_ERR_INTERRUPTED;
        return false;
    }
    size_t head_len = 0u, tail_off = 0u, tail_len = 0u;
    glob_posix_split(pathname, pat_len, &head_len, &tail_off, &tail_len);
    const char *tail = pathname + tail_off;

    if (!glob_has_magic(pathname, pat_len)) {
        if (tail_len > 0u) {
            size_t full_len = 0u;
            char *full = glob_join_nonempty(root_dir, root_len, pathname, pat_len, &full_len);
            if (!full) {
                gctx->err_kind = FS_GLOB_ERR_NOMEM;
                return false;
            }
            bool exists = false;
            bool ok = glob_lexists(gctx, full, full_len, &exists);
            free(full);
            if (!ok) return false;
            if (exists && !glob_list_push_copy(out, pathname, pat_len, false)) {
                gctx->err_kind = FS_GLOB_ERR_NOMEM;
                return false;
            }
        } else {
            size_t full_len = 0u;
            char *full = glob_join_nonempty(root_dir, root_len, pathname, head_len, &full_len);
            if (!full) {
                gctx->err_kind = FS_GLOB_ERR_NOMEM;
                return false;
            }
            bool isdir = false;
            bool ok = glob_isdir(gctx, full, full_len, &isdir);
            free(full);
            if (!ok) return false;
            if (isdir && !glob_list_push_copy(out, pathname, pat_len, false)) {
                gctx->err_kind = FS_GLOB_ERR_NOMEM;
                return false;
            }
        }
        return true;
    }
    if (head_len == 0u) {
        if (recursive && glob_is_recursive(tail, tail_len))
            return glob_glob2(gctx, root_dir, root_len, dironly, include_hidden, depth, out);
        return glob_glob1(gctx, root_dir, root_len, tail, tail_len, dironly, include_hidden, out);
    }

    GlobList dirs = {0};
    bool ok = true;
    if (head_len != pat_len && glob_has_magic(pathname, head_len)) {
        char *head_copy = malloc(head_len + 1u);
        if (!head_copy) {
            gctx->err_kind = FS_GLOB_ERR_NOMEM;
            return false;
        }
        memcpy(head_copy, pathname, head_len);
        head_copy[head_len] = '\0';
        ok = glob_iglob(gctx, head_copy, head_len, root_dir, root_len,
                        recursive, true, include_hidden, depth + 1u, &dirs);
        free(head_copy);
    } else {
        ok = glob_list_push_copy(&dirs, pathname, head_len, true);
        if (!ok) gctx->err_kind = FS_GLOB_ERR_NOMEM;
    }
    if (!ok) {
        glob_list_free(&dirs);
        return false;
    }

    bool base_magic = glob_has_magic(tail, tail_len);
    bool base_rec = base_magic && recursive && glob_is_recursive(tail, tail_len);
    for (size_t i = 0u; i < dirs.len; ++i) {
        if (eval_native_interrupted()) {
            gctx->err_kind = FS_GLOB_ERR_INTERRUPTED;
            glob_list_free(&dirs);
            return false;
        }
        const char *d = dirs.items[i];
        size_t d_len = dirs.lens[i];
        size_t full_d_len = 0u;
        char *full_d = glob_join_nonempty(root_dir, root_len, d, d_len, &full_d_len);
        if (!full_d) {
            gctx->err_kind = FS_GLOB_ERR_NOMEM;
            glob_list_free(&dirs);
            return false;
        }
        GlobList names = {0};
        if (base_rec)
            ok = glob_glob2(gctx, full_d, full_d_len, dironly, include_hidden, depth + 1u, &names);
        else if (base_magic)
            ok = glob_glob1(gctx, full_d, full_d_len, tail, tail_len, dironly, include_hidden, &names);
        else
            ok = glob_glob0(gctx, full_d, full_d_len, tail, tail_len, &names);
        free(full_d);
        if (!ok) {
            glob_list_free(&names);
            glob_list_free(&dirs);
            return false;
        }
        for (size_t j = 0u; j < names.len; ++j) {
            size_t joined_len = 0u;
            char *joined = glob_posix_join(d, d_len, names.items[j], names.lens[j], &joined_len);
            if (!joined || !glob_list_push_owned(out, joined, joined_len, names.maybe_dir[j])) {
                gctx->err_kind = FS_GLOB_ERR_NOMEM;
                glob_list_free(&names);
                glob_list_free(&dirs);
                return false;
            }
        }
        glob_list_free(&names);
    }
    glob_list_free(&dirs);
    return true;
}

static bool fs_glob_string_arg(Atom *atom, bool allow_nul,
                               const char **str_out, size_t *len_out) {
    if (!atom) return false;
    atom = atom_prime_held_payload(atom);
    if (!atom || atom->kind != ATOM_GROUNDED || atom->ground.gkind != GV_STRING)
        return false;
    size_t len = atom_string_len(atom);
    if (!allow_nul && len > 0u && memchr(atom->ground.sval, 0, len))
        return false;
    *str_out = atom->ground.sval;
    *len_out = len;
    return true;
}

static bool fs_glob_bytes_arg(Atom *atom, const char **str_out, size_t *len_out,
                              uint8_t **owned_out, int *err_out) {
    *owned_out = NULL;
    if (err_out) *err_out = 0;
    if (!atom) return false;
    atom = atom_prime_held_payload(atom);
    if (!atom) return false;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING) {
        *str_out = atom->ground.sval;
        *len_out = atom_string_len(atom);
        return true;
    }
    uint8_t *buf = NULL;
    size_t len = 0u;
    int trc = fs_codec_tensor_u8(atom, &buf, &len);
    if (trc == 1) {
        *str_out = buf ? (const char *)buf : "";
        *len_out = len;
        *owned_out = buf;
        return true;
    }
    if (trc < 0 && err_out) *err_out = -trc;
    return false;
}

static bool fs_glob_validate_surrogatepass(const char *s, size_t len,
                                           size_t *byte_off_out, size_t *cp_off_out) {
    const uint8_t *bytes = (const uint8_t *)s;
    size_t pos = 0u, cp_idx = 0u;
    while (pos < len) {
        uint32_t cp = 0u, w = 0u;
        if (!cetta_utf8_decode_surrogatepass(bytes, len, pos, &cp, &w)) {
            if (byte_off_out) *byte_off_out = pos;
            if (cp_off_out) *cp_off_out = cp_idx;
            return false;
        }
        pos += (size_t)w;
        cp_idx++;
    }
    return true;
}

static bool fs_glob_mode_arg(Atom *atom, FsGlobMode *mode_out) {
    if (!atom || !mode_out) return false;
    atom = atom_prime_held_payload(atom);
    if (atom_is_symbol(atom, "raw")) {
        *mode_out = FS_GLOB_MODE_RAW;
        return true;
    }
    if (atom_is_symbol(atom, "surrogatepass")) {
        *mode_out = FS_GLOB_MODE_SURROGATEPASS;
        return true;
    }
    if (atom_is_symbol(atom, "bytes")) {
        *mode_out = FS_GLOB_MODE_BYTES;
        return true;
    }
    return false;
}

static bool fs_glob_bool_arg(Atom *atom, bool *out) {
    if (!atom || !out) return false;
    atom = atom_prime_held_payload(atom);
    if (!atom) return false;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_BOOL) {
        *out = atom->ground.bval;
        return true;
    }
    if (atom_is_symbol(atom, "True") || atom_is_symbol(atom, "true")) {
        *out = true;
        return true;
    }
    if (atom_is_symbol(atom, "False") || atom_is_symbol(atom, "false")) {
        *out = false;
        return true;
    }
    return false;
}

static Atom *fs_glob(Arena *arena, Atom **args, uint32_t nargs) {
    if (nargs != 1u && nargs != 3u && nargs != 4u && nargs != 5u)
        return failed(arena, "fs:invalid-argument", "glob", "", 0, 0u, true,
                      "expected (fs:glob pattern [recursive include-hidden [root-dir [raw|surrogatepass|bytes]]])");
    FsGlobMode mode = FS_GLOB_MODE_RAW;
    if (nargs == 5u && !fs_glob_mode_arg(args[4], &mode))
        return failed(arena, "fs:invalid-argument", "glob", "", 0, 0u, true,
                      "expected glob representation mode raw, surrogatepass, or bytes");
    bool recursive = false, include_hidden = false;
    if (nargs >= 3u) {
        if (!fs_glob_bool_arg(args[1], &recursive) ||
            !fs_glob_bool_arg(args[2], &include_hidden))
            return failed(arena, "fs:invalid-argument", "glob", "", 0, 0u, true,
                          "expected boolean recursive and include-hidden flags");
    }

    const char *pattern = NULL;
    size_t pat_len = 0u;
    uint8_t *owned_pat = NULL;
    const char *root_dir = "";
    size_t root_len = 0u;
    uint8_t *owned_root = NULL;

    if (mode == FS_GLOB_MODE_RAW) {
        if (!fs_glob_string_arg(args[0], false, &pattern, &pat_len))
            return failed(arena, "fs:invalid-argument", "glob", "", 0, 0u, true,
                          "expected a NUL-free pattern string");
        if (nargs >= 4u && !fs_glob_string_arg(args[3], false, &root_dir, &root_len))
            return failed(arena, "fs:invalid-argument", "glob", pattern, 0, 0u, true,
                          "expected a NUL-free root-dir string");
    } else if (mode == FS_GLOB_MODE_SURROGATEPASS) {
        if (!fs_glob_string_arg(args[0], true, &pattern, &pat_len))
            return failed(arena, "fs:invalid-argument", "glob", "", 0, 0u, true,
                          "expected a surrogatepass UTF-8 pattern string");
        size_t boff = 0u, cpoff = 0u;
        if (!fs_glob_validate_surrogatepass(pattern, pat_len, &boff, &cpoff))
            return failed(arena, "fs:invalid-utf8", "glob", "",
                          (int)boff, (uint64_t)cpoff, true,
                          "malformed surrogatepass UTF-8");
        if (nargs >= 4u) {
            if (!fs_glob_string_arg(args[3], true, &root_dir, &root_len))
                return failed(arena, "fs:invalid-argument", "glob", "", 0, 0u, true,
                              "expected a surrogatepass UTF-8 root-dir string");
            if (!fs_glob_validate_surrogatepass(root_dir, root_len, &boff, &cpoff))
                return failed(arena, "fs:invalid-utf8", "glob", "",
                              (int)boff, (uint64_t)cpoff, true,
                              "malformed surrogatepass UTF-8");
        }
    } else {
        int berr = 0;
        if (!fs_glob_bytes_arg(args[0], &pattern, &pat_len, &owned_pat, &berr)) {
            if (berr) return os_failed(arena, "glob", "", berr, 0u, true);
            return failed(arena, "fs:invalid-argument", "glob", "", 0, 0u, true,
                          "expected a raw byte string or dense rank-1 U8 byte tensor pattern");
        }
        if (nargs >= 4u && !fs_glob_bytes_arg(args[3], &root_dir, &root_len, &owned_root, &berr)) {
            free(owned_pat);
            if (berr) return os_failed(arena, "glob", "", berr, 0u, true);
            return failed(arena, "fs:invalid-argument", "glob", "", 0, 0u, true,
                          "expected a raw byte string or dense rank-1 U8 byte tensor root-dir");
        }
    }

    const char *err_path = (mode == FS_GLOB_MODE_RAW) ? pattern : "";
    FsGlobCtx gctx = {.mode = mode, .err_kind = FS_GLOB_ERR_NONE};
    GlobList results = {0};
    if (!glob_iglob(&gctx, pattern, pat_len, root_dir, root_len,
                    recursive, false, include_hidden, 0u, &results)) {
        glob_list_free(&results);
        free(owned_pat);
        free(owned_root);
        if (gctx.err_kind == FS_GLOB_ERR_INTERRUPTED || eval_native_interrupted())
            return NULL;
        if (gctx.err_kind == FS_GLOB_ERR_NUL_PATH)
            return failed(arena, "fs:value-error", "glob", "", 0, 0u, true,
                          "scandir: embedded null character in path");
        if (gctx.err_kind == FS_GLOB_ERR_SURROGATE) {
            return atom_expr(arena, (Atom *[]){
                atom_symbol(arena, "fs:unicode-encode-error"),
                atom_int(arena, (int64_t)gctx.codec_err.cp_start),
                atom_int(arena, (int64_t)gctx.codec_err.cp_end),
                atom_int(arena, (int64_t)gctx.codec_err.codepoint),
                atom_string(arena, "surrogates not allowed")
            }, 5u);
        }
        return os_failed(arena, "glob", err_path,
                         gctx.err_kind == FS_GLOB_ERR_OVERFLOW ? EOVERFLOW : ENOMEM, 0u, true);
    }

    size_t start = 0u;
    if (results.len > 0u && results.lens[0] == 0u &&
        (pat_len == 0u || (recursive && pat_len >= 2u && pattern[0] == '*' && pattern[1] == '*'))) {
        start = 1u;
    }
    free(owned_pat);
    free(owned_root);

    size_t count = results.len - start;
    Atom *list = NULL;
    if (count == 0u) {
        list = atom_unit(arena);
    } else {
        if (count > (size_t)UINT32_MAX) {
            glob_list_free(&results);
            return os_failed(arena, "glob", err_path, EOVERFLOW, 0u, true);
        }
        for (size_t i = 0u; i < count; ++i) {
            if (results.lens[start + i] > (size_t)CETTA_STRING_BYTES_MAX) {
                glob_list_free(&results);
                return os_failed(arena, "glob", err_path, EOVERFLOW, 0u, true);
            }
        }
        Atom **items = arena_alloc(arena, count * sizeof(*items));
        if (!items) {
            glob_list_free(&results);
            return os_failed(arena, "glob", err_path, ENOMEM, 0u, true);
        }
        for (size_t i = 0u; i < count; ++i)
            items[i] = atom_string_n(arena, results.items[start + i], results.lens[start + i]);
        list = atom_expr(arena, items, (uint32_t)count);
    }
    glob_list_free(&results);
    return atom_expr2(arena, atom_symbol(arena, "fs:glob-matches"), list);
}

/* ── Pure POSIX UTF-8 surrogateescape codec (PEP 383) ─────────────────────── */

CettaFsCodecStatus cetta_fs_os_encode(const char *in, size_t in_len,
                                      char **out_buf, size_t *out_len,
                                      CettaFsCodecError *err_out) {
    if (!out_buf || !out_len) return CETTA_FS_CODEC_NOMEM;
    *out_buf = NULL;
    *out_len = 0u;
    if (err_out) memset(err_out, 0, sizeof(*err_out));
    if (in_len > 0u && !in) return CETTA_FS_CODEC_INVALID_UTF8;

    const uint8_t *bytes = (const uint8_t *)in;
    size_t pos = 0u;
    size_t cp_index = 0u;
    size_t out_size = 0u;
    bool have_bad_surr = false;
    bool in_bad_run = false;
    CettaFsCodecError first_surr = {0};

    /* Pass 1: validate surrogatepass UTF-8 across the full input, capture the
     * exact CPython 3.12 surrogateescape_handler [start, end) codepoint run for
     * the first rejected surrogate, and compute exact output byte length. */
    while (pos < in_len) {
        uint32_t cp = 0u, w = 0u;
        if (!cetta_utf8_decode_surrogatepass(bytes, in_len, pos, &cp, &w)) {
            if (err_out) {
                err_out->byte_offset = pos;
                err_out->cp_start = cp_index;
                err_out->cp_end = cp_index;
                err_out->codepoint = (uint32_t)bytes[pos];
            }
            return CETTA_FS_CODEC_INVALID_UTF8;
        }
        bool is_surr = (cp >= 0xD800u && cp <= 0xDFFFu);
        if (is_surr) {
            if (in_bad_run) {
                first_surr.cp_end = cp_index + 1u;
            } else if (cp < 0xDC80u || cp > 0xDCFFu) {
                if (!have_bad_surr) {
                    have_bad_surr = true;
                    in_bad_run = true;
                    first_surr.byte_offset = pos;
                    first_surr.cp_start = cp_index;
                    first_surr.cp_end = cp_index + 1u;
                    first_surr.codepoint = cp;
                }
            } else {
                out_size += 1u;
            }
        } else {
            in_bad_run = false;
            out_size += (size_t)w;
        }
        pos += (size_t)w;
        cp_index++;
    }

    if (have_bad_surr) {
        if (err_out) *err_out = first_surr;
        return CETTA_FS_CODEC_SURROGATE_ERROR;
    }
    if (out_size > (size_t)CETTA_STRING_BYTES_MAX)
        return CETTA_FS_CODEC_OVERFLOW;

    char *buf = malloc(out_size + 1u);
    if (!buf) return CETTA_FS_CODEC_NOMEM;

    /* Pass 2: emit raw POSIX bytes (valid UTF-8 verbatim; U+DC80..U+DCFF -> 1 byte). */
    size_t dst = 0u;
    pos = 0u;
    while (pos < in_len) {
        uint32_t cp = 0u, w = 0u;
        (void)cetta_utf8_decode_surrogatepass(bytes, in_len, pos, &cp, &w);
        if (cp >= 0xDC80u && cp <= 0xDCFFu) {
            buf[dst++] = (char)(uint8_t)(cp - 0xDC00u);
        } else {
            memcpy(buf + dst, in + pos, (size_t)w);
            dst += (size_t)w;
        }
        pos += (size_t)w;
    }
    buf[dst] = '\0';
    *out_buf = buf;
    *out_len = dst;
    return CETTA_FS_CODEC_OK;
}

CettaFsCodecStatus cetta_fs_os_decode(const char *in, size_t in_len,
                                      char **out_buf, size_t *out_len) {
    if (!out_buf || !out_len) return CETTA_FS_CODEC_NOMEM;
    *out_buf = NULL;
    *out_len = 0u;
    if (in_len > 0u && !in) return CETTA_FS_CODEC_INVALID_UTF8;

    const uint8_t *bytes = (const uint8_t *)in;
    size_t pos = 0u;
    size_t out_size = 0u;

    /* Pass 1: exact output length in surrogatepass UTF-8 (strict UTF-8 verbatim;
     * each ill-formed byte b in 0x80..0xFF maps 1-by-1 to 3-byte U+DC00+b). */
    while (pos < in_len) {
        uint32_t scalar = 0u, w = 0u;
        size_t add;
        if (cetta_utf8_decode_one(bytes, in_len, pos, &scalar, &w)) {
            add = (size_t)w;
            pos += (size_t)w;
        } else {
            add = 3u;
            pos += 1u;
        }
        if (out_size > (size_t)CETTA_STRING_BYTES_MAX - add)
            return CETTA_FS_CODEC_OVERFLOW;
        out_size += add;
    }

    char *buf = malloc(out_size + 1u);
    if (!buf) return CETTA_FS_CODEC_NOMEM;

    /* Pass 2: emit surrogatepass UTF-8. */
    size_t dst = 0u;
    pos = 0u;
    while (pos < in_len) {
        uint32_t scalar = 0u, w = 0u;
        if (cetta_utf8_decode_one(bytes, in_len, pos, &scalar, &w)) {
            memcpy(buf + dst, in + pos, (size_t)w);
            dst += (size_t)w;
            pos += (size_t)w;
        } else {
            uint8_t enc[4];
            size_t n = cetta_utf8_encode(0xDC00u + (uint32_t)bytes[pos], enc);
            memcpy(buf + dst, enc, n);
            dst += n;
            pos += 1u;
        }
    }
    buf[dst] = '\0';
    *out_buf = buf;
    *out_len = dst;
    return CETTA_FS_CODEC_OK;
}

/* Extract raw bytes from a dense rank-1 U8 CettaTensor.
 * Returns 1 on success, 0 if arg is not such a tensor, or -errno on overflow/OOM. */
static int fs_codec_tensor_u8(Atom *arg, uint8_t **out, size_t *out_len) {
    CettaTensor *tensor = arg ? cetta_tensor_from_atom(arg) : NULL;
    if (!tensor || cetta_tensor_dtype(tensor) != CETTA_TENSOR_U8 ||
        cetta_tensor_rank(tensor) != 1u ||
        cetta_tensor_stored(tensor) != cetta_tensor_count(tensor))
        return 0;
    size_t size = cetta_tensor_count(tensor);
    if (size > (size_t)CETTA_STRING_BYTES_MAX)
        return -EOVERFLOW;
    uint8_t *buf = malloc(size + 1u);
    if (!buf) return -ENOMEM;
    CettaTensorStatus status = size ? cetta_tensor_copy_values(tensor, buf, size) : CETTA_TENSOR_OK;
    if (status == CETTA_TENSOR_ENCODING) {
        for (size_t i = 0u; i < size; ++i) {
            bool present = false;
            CettaTensorScalar value;
            status = cetta_tensor_get(tensor, i, &present, &value);
            if (status != CETTA_TENSOR_OK || !present) {
                status = CETTA_TENSOR_VALUE;
                break;
            }
            buf[i] = value.u8;
        }
    }
    if (status != CETTA_TENSOR_OK) {
        free(buf);
        return 0;
    }
    buf[size] = '\0';
    *out = buf;
    *out_len = size;
    return 1;
}

static Atom *fs_os_encode_op(Arena *arena, Atom **args, uint32_t nargs) {
    if (nargs != 1u || !args[0])
        return failed(arena, "fs:invalid-argument", "os-encode", "", 0, 0u, true,
                      "expected (fs:os-encode text-or-u8-bytes)");
    Atom *arg = atom_prime_held_payload(args[0]);
    if (!arg)
        return failed(arena, "fs:invalid-argument", "os-encode", "", 0, 0u, true,
                      "expected a surrogatepass UTF-8 string or dense rank-1 U8 byte tensor");
    if (arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_STRING) {
        const char *text = arg->ground.sval;
        size_t len = atom_string_len(arg);
        char *encoded = NULL;
        size_t encoded_len = 0u;
        CettaFsCodecError err = {0};
        CettaFsCodecStatus st = cetta_fs_os_encode(text, len, &encoded, &encoded_len, &err);
        if (st == CETTA_FS_CODEC_OK) {
            Atom *res = atom_expr2(arena, atom_symbol(arena, "fs:encoded"),
                                   atom_string_n(arena, encoded ? encoded : "", encoded_len));
            free(encoded);
            return res;
        }
        if (st == CETTA_FS_CODEC_SURROGATE_ERROR) {
            return atom_expr(arena, (Atom *[]){
                atom_symbol(arena, "fs:unicode-encode-error"),
                atom_int(arena, (int64_t)err.cp_start),
                atom_int(arena, (int64_t)err.cp_end),
                atom_int(arena, (int64_t)err.codepoint),
                atom_string(arena, "surrogates not allowed")
            }, 5u);
        }
        if (st == CETTA_FS_CODEC_INVALID_UTF8) {
            return failed(arena, "fs:invalid-utf8", "os-encode", "",
                          (int)err.byte_offset, (uint64_t)err.cp_start, true,
                          "malformed surrogatepass UTF-8");
        }
        return os_failed(arena, "os-encode", "",
                         st == CETTA_FS_CODEC_OVERFLOW ? EOVERFLOW : ENOMEM, 0u, true);
    }
    uint8_t *raw = NULL;
    size_t raw_len = 0u;
    int trc = fs_codec_tensor_u8(arg, &raw, &raw_len);
    if (trc == 1) {
        Atom *res = atom_expr2(arena, atom_symbol(arena, "fs:encoded"),
                               atom_string_n(arena, raw ? (const char *)raw : "", raw_len));
        free(raw);
        return res;
    }
    if (trc < 0)
        return os_failed(arena, "os-encode", "", -trc, 0u, true);
    return failed(arena, "fs:invalid-argument", "os-encode", "", 0, 0u, true,
                  "expected a surrogatepass UTF-8 string or dense rank-1 U8 byte tensor");
}

static Atom *fs_os_decode_op(Arena *arena, Atom **args, uint32_t nargs) {
    if (nargs != 1u || !args[0])
        return failed(arena, "fs:invalid-argument", "os-decode", "", 0, 0u, true,
                      "expected (fs:os-decode raw-bytes-or-u8-bytes)");
    Atom *arg = atom_prime_held_payload(args[0]);
    if (!arg)
        return failed(arena, "fs:invalid-argument", "os-decode", "", 0, 0u, true,
                      "expected a raw byte string or dense rank-1 U8 byte tensor");
    const char *src = NULL;
    size_t src_len = 0u;
    uint8_t *owned = NULL;
    if (arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_STRING) {
        src = arg->ground.sval;
        src_len = atom_string_len(arg);
    } else {
        int trc = fs_codec_tensor_u8(arg, &owned, &src_len);
        if (trc == 1) {
            src = owned ? (const char *)owned : "";
        } else if (trc < 0) {
            return os_failed(arena, "os-decode", "", -trc, 0u, true);
        } else {
            return failed(arena, "fs:invalid-argument", "os-decode", "", 0, 0u, true,
                          "expected a raw byte string or dense rank-1 U8 byte tensor");
        }
    }
    char *decoded = NULL;
    size_t decoded_len = 0u;
    CettaFsCodecStatus st = cetta_fs_os_decode(src, src_len, &decoded, &decoded_len);
    free(owned);
    if (st == CETTA_FS_CODEC_OK) {
        Atom *res = atom_expr2(arena, atom_symbol(arena, "fs:decoded"),
                               atom_string_n(arena, decoded ? decoded : "", decoded_len));
        free(decoded);
        return res;
    }
    return os_failed(arena, "os-decode", "",
                     st == CETTA_FS_CODEC_OVERFLOW ? EOVERFLOW : ENOMEM, 0u, true);
}

/* Raw single-directory mkdir(2) syscall without pathlib spelling normalization
 * or parent/exist_ok handling, matching POSIX os.mkdir(path, mode). */
static Atom *fs_make_directory_op(Arena *arena, Atom **args, uint32_t nargs) {
    if (nargs != 2u || !args[0] || !args[1])
        return failed(arena, "fs:invalid-argument", "make-directory", "", 0, 0u, true,
                      "expected (fs:make-directory path mode)");
    const char *path = path_arg(atom_prime_held_payload(args[0]));
    mode_t mode = 0;
    if (!path || !mode_arg(atom_prime_held_payload(args[1]), &mode))
        return failed(arena, "fs:invalid-argument", "make-directory",
                      path ? path : "", 0, 0u, true,
                      "expected a NUL-free path and mode integer 0..07777");
    int status;
    do status = mkdir(path, mode);
    while (status < 0 && errno == EINTR && !eval_native_interrupted());
    if (status < 0) {
        if (errno == EINTR && eval_native_interrupted()) return NULL;
        return os_failed(arena, "make-directory", path, errno, 0u, true);
    }
    return atom_unit(arena);
}

/* ── Unified descriptor owner resolution & buffered/unbuffered file streams ── */

typedef enum {
    FS_FD_REF_NONE = 0,
    FS_FD_REF_CLOSED_FD,
    FS_FD_REF_OK
} FsFdRefStatus;

typedef struct {
    int fd;
    const char *path;
    uint64_t observed;
    bool position_known;
    FsCursor *cursor;
    FsStream *stream;
    FsFdCell *cell;
    bool is_directory;
    bool writable;
} FsFdRef;

static FsFdRefStatus fs_resolve_fd_ref(CettaLibraryContext *ctx, Atom *arg,
                                       bool allow_dir, bool allow_stream,
                                       FsFdRef *out) {
    memset(out, 0, sizeof(*out));
    out->fd = -1;
    arg = atom_prime_held_payload(arg);
    if (!arg) return FS_FD_REF_NONE;
    uint64_t id = 0u;
    if (allow_stream && cetta_native_handle_arg(arg, stream_kind, &id)) {
        FsStream *s = cetta_native_handle_get(ctx, stream_kind, id);
        if (!s || !s->cell) return FS_FD_REF_NONE;
        out->stream = s;
        out->cell = s->cell;
        out->fd = s->cell->fd;
        out->path = s->cell->path ? s->cell->path : "";
        out->observed = s->observed;
        out->position_known = true;
        out->writable = s->writable;
        return out->fd >= 0 ? FS_FD_REF_OK : FS_FD_REF_CLOSED_FD;
    }
    const char *kind = NULL;
    bool writable = false;
    bool is_dir = false;
    if (cetta_native_handle_arg(arg, read_write_kind, &id)) {
        kind = read_write_kind;
        writable = true;
    } else if (cetta_native_handle_arg(arg, writer_kind, &id)) {
        kind = writer_kind;
        writable = true;
    } else if (cetta_native_handle_arg(arg, file_kind, &id)) {
        kind = file_kind;
    } else if (allow_dir && cetta_native_handle_arg(arg, directory_kind, &id)) {
        kind = directory_kind;
        is_dir = true;
    } else {
        return FS_FD_REF_NONE;
    }
    FsCursor *cursor = cetta_native_handle_get(ctx, kind, id);
    if (!cursor) return FS_FD_REF_NONE;
    cursor_settle(cursor);
    out->cursor = cursor;
    out->cell = cursor->cell;
    out->fd = cursor_fd(cursor);
    out->path = cursor->path ? cursor->path : "";
    out->observed = cursor->observed;
    out->position_known = !cursor->fault && !cursor->limit_fault;
    out->is_directory = is_dir;
    out->writable = writable;
    return out->fd >= 0 ? FS_FD_REF_OK : FS_FD_REF_CLOSED_FD;
}

/* Read-only descriptor observation for live file-writer, file-reader,
 * file-read-write, or file-stream owners: preferred I/O block size from
 * fstat(2) and terminal status from isatty(3). Never mutates offset/progress. */
static Atom *fs_stream_info_op(CettaLibraryContext *ctx, Arena *arena,
                               Atom **args, uint32_t nargs) {
    if (nargs != 1u || !args[0])
        return failed(arena, "fs:invalid-argument", "stream-info", "", 0, 0u, true,
                      "expected (fs:stream-info owner)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], false, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "stream-info", "", 0, 0u, false,
                      "expected a live file or stream owner");
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "stream-info", ref.path, EBADF, ref.observed, false);
    struct stat info;
    if (fstat(ref.fd, &info) < 0)
        return os_failed(arena, "stream-info", ref.path, errno, ref.observed, ref.position_known);
    if (info.st_blksize > 0 && (uintmax_t)info.st_blksize > (uint64_t)INT64_MAX)
        return os_failed(arena, "stream-info", ref.path, EOVERFLOW, ref.observed, ref.position_known);
    errno = 0;
    bool tty = (isatty(ref.fd) == 1);
    return atom_expr3(arena, atom_symbol(arena, "fs:stream-observed"),
                      atom_int(arena, (int64_t)info.st_blksize),
                      tty ? atom_true(arena) : atom_false(arena));
}

/* ── Buffered and unbuffered file streams (os.fdopen / tempfile.TemporaryFile) ── */

#define CETTA_FS_STREAM_DEFAULT_BUF 8192u
#define CETTA_FS_STREAM_MAX_BUF     (64u * 1024u * 1024u)

static bool stream_write_raw_all(int fd, const uint8_t *data, size_t len,
                                 size_t *written_out, int *err_out, bool *interrupted_out) {
    size_t done = 0u;
    if (interrupted_out) *interrupted_out = false;
    while (done < len) {
        size_t chunk = len - done > (size_t)SSIZE_MAX ? (size_t)SSIZE_MAX : len - done;
        ssize_t n = write(fd, data + done, chunk);
        if (n < 0) {
            if (errno == EINTR) {
                if (eval_native_interrupted()) {
                    if (written_out) *written_out = done;
                    if (err_out) *err_out = EINTR;
                    if (interrupted_out) *interrupted_out = true;
                    return false;
                }
                continue;
            }
            if (written_out) *written_out = done;
            if (err_out) *err_out = errno;
            return false;
        }
        if (n == 0) {
            if (written_out) *written_out = done;
            if (err_out) *err_out = EIO;
            return false;
        }
        done += (size_t)n;
    }
    if (written_out) *written_out = done;
    return true;
}

static bool stream_flush_writes(FsStream *s, int *err_out, bool *interrupted_out) {
    if (interrupted_out) *interrupted_out = false;
    if (s->write_len == 0u) return true;
    if (!s->cell || s->cell->fd < 0) {
        if (err_out) *err_out = EBADF;
        return false;
    }
    size_t written = 0u;
    int err = 0;
    bool interrupted = false;
    bool ok = stream_write_raw_all(s->cell->fd, s->buf, s->write_len, &written, &err, &interrupted);
    if (written > 0u) {
        if (written < s->write_len)
            memmove(s->buf, s->buf + written, s->write_len - written);
        s->write_len -= written;
    }
    if (!ok) {
        if (err_out) *err_out = err;
        if (interrupted_out) *interrupted_out = interrupted;
        return false;
    }
    return true;
}

static bool stream_discard_read_ahead(FsStream *s, int *err_out) {
    if (s->read_pos >= s->read_end) {
        s->read_pos = s->read_end = 0u;
        return true;
    }
    size_t unread = s->read_end - s->read_pos;
    s->read_pos = s->read_end = 0u;
    if (!s->cell || s->cell->fd < 0) {
        if (err_out) *err_out = EBADF;
        return false;
    }
    off_t pos = lseek(s->cell->fd, -(off_t)unread, SEEK_CUR);
    if (pos < 0 && errno != ESPIPE) {
        if (err_out) *err_out = errno;
        return false;
    }
    return true;
}

static bool stream_tell_pos(const FsStream *s, int64_t *pos_out, int *err_out) {
    if (!s->cell || s->cell->fd < 0) {
        if (err_out) *err_out = EBADF;
        return false;
    }
    off_t raw = lseek(s->cell->fd, 0, SEEK_CUR);
    if (raw < 0) {
        if (err_out) *err_out = errno;
        return false;
    }
    uintmax_t u = (uintmax_t)raw;
    if (s->read_end > s->read_pos) {
        size_t unread = s->read_end - s->read_pos;
        if (u < (uintmax_t)unread) {
            if (err_out) *err_out = EIO;
            return false;
        }
        u -= (uintmax_t)unread;
    } else if (s->write_len > 0u) {
        if (u > (uintmax_t)INT64_MAX - (uintmax_t)s->write_len) {
            if (err_out) *err_out = EOVERFLOW;
            return false;
        }
        u += (uintmax_t)s->write_len;
    }
    if (u > (uintmax_t)INT64_MAX) {
        if (err_out) *err_out = EOVERFLOW;
        return false;
    }
    *pos_out = (int64_t)u;
    return true;
}

static void release_stream(void *resource) {
    FsStream *s = resource;
    if (s->cell) {
        if (s->write_len > 0u && s->cell->fd >= 0) {
            int err = 0;
            bool intr = false;
            (void)stream_flush_writes(s, &err, &intr);
        }
        if (!s->owns_fd && s->readable && s->writable &&
            s->read_end > s->read_pos && s->cell->fd >= 0) {
            int err = 0;
            (void)stream_discard_read_ahead(s, &err);
        }
        fs_fd_cell_unref(s->cell);
    }
    free(s->buf);
    free(s);
}

static Atom *stream_read_op(Arena *arena, FsStream *s, int64_t requested) {
    const char *path = s->cell->path ? s->cell->path : "";
    if (!s->readable)
        return failed(arena, "fs:invalid-argument", "read-chunk", path, 0,
                      s->observed, true, "stream is not readable");
    if (requested && s->cell->fd >= 0 && s->write_len > 0u) {
        int ferr = 0;
        bool intr = false;
        if (!stream_flush_writes(s, &ferr, &intr)) {
            if (intr) return NULL;
            return os_failed(arena, "read-chunk", path, ferr, s->observed, false);
        }
    }
    if (requested && s->read_end == s->read_pos &&
        !cell_wait_readable(s->cell) && errno == EINTR)
        return NULL;
    if (s->cell->fd < 0)
        return os_failed(arena, "read-chunk", path, EBADF, s->observed, false);
    int64_t start_pos = 0;
    int terr = 0;
    if (!stream_tell_pos(s, &start_pos, &terr)) {
        if (terr == ESPIPE) start_pos = (int64_t)s->observed;
        else return os_failed(arena, "read-chunk", path, terr, s->observed, false);
    }
    if (requested == 0)
        return atom_expr3(arena, atom_symbol(arena, "fs:chunk"),
                          atom_string(arena, ""), atom_int(arena, start_pos));
    size_t size = (uint64_t)requested > UINT32_MAX ? UINT32_MAX : (size_t)requested;
    if (size > (uint64_t)SSIZE_MAX) size = (size_t)SSIZE_MAX;
    uint8_t *out = malloc(size);
    if (!out)
        return os_failed(arena, "read-chunk", path, ENOMEM, s->observed, true);
    if (s->buf_cap == 0u) {
        ssize_t count;
        do count = read(s->cell->fd, out, size);
        while (count < 0 && errno == EINTR && !eval_native_interrupted());
        if (count < 0) {
            int code = errno;
            free(out);
            if (code == EINTR && eval_native_interrupted()) return NULL;
            return os_failed(arena, "read-chunk", path, code, s->observed, false);
        }
        Atom *res = count ? atom_expr3(arena, atom_symbol(arena, "fs:chunk"),
                                       atom_string_n(arena, (const char *)out, (size_t)count),
                                       atom_int(arena, start_pos))
                          : atom_expr2(arena, atom_symbol(arena, "fs:end"),
                                       atom_int(arena, start_pos));
        s->observed += (uint64_t)count;
        free(out);
        return res;
    }
    size_t done = 0u;
    if (s->read_end > s->read_pos) {
        size_t avail = s->read_end - s->read_pos;
        size_t take = avail < size ? avail : size;
        memcpy(out, s->buf + s->read_pos, take);
        s->read_pos += take;
        if (s->read_pos == s->read_end) s->read_pos = s->read_end = 0u;
        done += take;
    }
    while (done < size) {
        size_t rem = size - done;
        if (rem >= s->buf_cap) {
            ssize_t got;
            do got = read(s->cell->fd, out + done, rem);
            while (got < 0 && errno == EINTR && !eval_native_interrupted());
            if (got < 0) {
                int code = errno;
                if (code == EINTR && eval_native_interrupted()) { free(out); return NULL; }
                if ((code == EAGAIN || code == EWOULDBLOCK) && done > 0u) break;
                free(out);
                return os_failed(arena, "read-chunk", path, code, s->observed, false);
            }
            if (got == 0) break;
            done += (size_t)got;
        } else {
            ssize_t got;
            do got = read(s->cell->fd, s->buf, s->buf_cap);
            while (got < 0 && errno == EINTR && !eval_native_interrupted());
            if (got < 0) {
                int code = errno;
                if (code == EINTR && eval_native_interrupted()) { free(out); return NULL; }
                if ((code == EAGAIN || code == EWOULDBLOCK) && done > 0u) break;
                free(out);
                return os_failed(arena, "read-chunk", path, code, s->observed, false);
            }
            if (got == 0) break;
            s->read_pos = 0u;
            s->read_end = (size_t)got;
            size_t take = rem < s->read_end ? rem : s->read_end;
            memcpy(out + done, s->buf, take);
            s->read_pos = take;
            if (s->read_pos == s->read_end) s->read_pos = s->read_end = 0u;
            done += take;
        }
    }
    s->observed += (uint64_t)done;
    Atom *res = done ? atom_expr3(arena, atom_symbol(arena, "fs:chunk"),
                                  atom_string_n(arena, (const char *)out, done),
                                  atom_int(arena, start_pos))
                     : atom_expr2(arena, atom_symbol(arena, "fs:end"),
                                  atom_int(arena, start_pos));
    free(out);
    return res;
}

static Atom *stream_read_at_op(Arena *arena, FsStream *s, int64_t requested, int64_t offset) {
    const char *path = s->cell->path ? s->cell->path : "";
    if (!s->readable)
        return failed(arena, "fs:invalid-argument", "read-at", path, 0,
                      s->observed, true, "stream is not readable");
    if (s->cell->fd < 0)
        return os_failed(arena, "read-at", path, EBADF, offset, true);
    if ((int64_t)(off_t)offset != offset)
        return os_failed(arena, "read-at", path, EOVERFLOW, offset, true);
    if (s->write_len > 0u) {
        int ferr = 0;
        bool intr = false;
        if (!stream_flush_writes(s, &ferr, &intr)) {
            if (intr) return NULL;
            return os_failed(arena, "read-at", path, ferr, offset, false);
        }
    }
    if (requested == 0)
        return atom_expr3(arena, atom_symbol(arena, "fs:chunk"),
                          atom_string(arena, ""), atom_int(arena, offset));
    size_t size = (uint64_t)requested > UINT32_MAX ? UINT32_MAX : (size_t)requested;
    if (size > (uint64_t)SSIZE_MAX) size = (size_t)SSIZE_MAX;
    if (size > (uint64_t)(INT64_MAX - offset)) size = (size_t)(INT64_MAX - offset);
    if (!size)
        return os_failed(arena, "read-at", path, EOVERFLOW, offset, true);
    char *bytes = malloc(size);
    if (!bytes)
        return os_failed(arena, "read-at", path, ENOMEM, offset, true);
    ssize_t count;
    do count = pread(s->cell->fd, bytes, size, (off_t)offset);
    while (count < 0 && errno == EINTR && !eval_native_interrupted());
    Atom *res;
    if (count < 0) {
        int code = errno;
        free(bytes);
        if (code == EINTR && eval_native_interrupted()) return NULL;
        return os_failed(arena, "read-at", path, code, offset, true);
    }
    res = count ? atom_expr3(arena, atom_symbol(arena, "fs:chunk"),
                             atom_string_n(arena, bytes, (size_t)count), atom_int(arena, offset))
                : atom_expr2(arena, atom_symbol(arena, "fs:end"), atom_int(arena, offset));
    free(bytes);
    return res;
}

static Atom *stream_write_op(Arena *arena, FsStream *s, const uint8_t *bytes, size_t len) {
    const char *path = s->cell->path ? s->cell->path : "";
    if (!s->writable)
        return failed(arena, "fs:invalid-argument", "write-all", path, 0,
                      s->observed, true, "stream is not writable");
    if (s->cell->fd < 0)
        return os_failed(arena, "write-all", path, EBADF, s->observed, false);
    if (s->read_end > s->read_pos) {
        int rerr = 0;
        if (!stream_discard_read_ahead(s, &rerr))
            return os_failed(arena, "write-all", path, rerr, s->observed, false);
    }
    if (len == 0u)
        return atom_expr2(arena, atom_symbol(arena, "fs:written"), atom_int(arena, 0));
    if (s->buf_cap == 0u) {
        size_t written = 0u;
        int werr = 0;
        bool intr = false;
        if (!stream_write_raw_all(s->cell->fd, bytes, len, &written, &werr, &intr)) {
            s->observed += (uint64_t)written;
            if (intr) return NULL;
            return os_failed(arena, "write-all", path, werr, s->observed, true);
        }
        s->observed += (uint64_t)written;
        return atom_expr2(arena, atom_symbol(arena, "fs:written"), atom_int(arena, (int64_t)len));
    }
    if (s->write_len <= s->buf_cap && len <= s->buf_cap - s->write_len) {
        memcpy(s->buf + s->write_len, bytes, len);
        s->write_len += len;
        s->observed += (uint64_t)len;
        return atom_expr2(arena, atom_symbol(arena, "fs:written"), atom_int(arena, (int64_t)len));
    }
    int ferr = 0;
    bool intr = false;
    if (!stream_flush_writes(s, &ferr, &intr)) {
        if (intr) return NULL;
        return os_failed(arena, "write-all", path, ferr, s->observed, false);
    }
    if (len > s->buf_cap) {
        size_t written = 0u;
        int werr = 0;
        if (!stream_write_raw_all(s->cell->fd, bytes, len, &written, &werr, &intr)) {
            s->observed += (uint64_t)written;
            if (intr) return NULL;
            return os_failed(arena, "write-all", path, werr, s->observed, true);
        }
        s->observed += (uint64_t)written;
        return atom_expr2(arena, atom_symbol(arena, "fs:written"), atom_int(arena, (int64_t)len));
    }
    memcpy(s->buf, bytes, len);
    s->write_len = len;
    s->observed += (uint64_t)len;
    return atom_expr2(arena, atom_symbol(arena, "fs:written"), atom_int(arena, (int64_t)len));
}

static Atom *stream_seek_op(Arena *arena, FsStream *s, int64_t offset, int whence) {
    const char *path = s->cell->path ? s->cell->path : "";
    if (s->cell->fd < 0)
        return os_failed(arena, "seek", path, EBADF, s->observed, false);
    if ((int64_t)(off_t)offset != offset)
        return os_failed(arena, "seek", path, EOVERFLOW, s->observed, true);
    if (s->write_len > 0u) {
        int ferr = 0;
        bool intr = false;
        if (!stream_flush_writes(s, &ferr, &intr)) {
            if (intr) return NULL;
            return os_failed(arena, "seek", path, ferr, s->observed, false);
        }
    }
    if (s->read_end > s->read_pos) {
        int rerr = 0;
        if (!stream_discard_read_ahead(s, &rerr))
            return os_failed(arena, "seek", path, rerr, s->observed, false);
    }
    off_t pos = lseek(s->cell->fd, (off_t)offset, whence);
    if (pos < 0)
        return os_failed(arena, "seek", path, errno, s->observed, true);
    if ((uintmax_t)pos > (uint64_t)INT64_MAX)
        return os_failed(arena, "seek", path, EOVERFLOW, s->observed, false);
    s->observed = (uint64_t)pos;
    return atom_expr2(arena, atom_symbol(arena, "fs:offset"), atom_int(arena, (int64_t)pos));
}

static Atom *stream_close_op(CettaLibraryContext *ctx, Arena *arena, FsStream *s, uint64_t id) {
    const char *path = s->cell->path ? s->cell->path : "";
    uint64_t obs = s->observed;
    int err = 0;
    bool intr = false;
    if (s->write_len > 0u) {
        (void)stream_flush_writes(s, &err, &intr);
    }
    if (!s->owns_fd && s->readable && s->writable &&
        s->read_end > s->read_pos && s->cell->fd >= 0) {
        int rerr = 0;
        if (!stream_discard_read_ahead(s, &rerr) && !err) err = rerr;
    }
    if (s->owns_fd && s->cell->fd >= 0) {
        int status = close(s->cell->fd);
        int cerr = errno;
        s->cell->fd = -1;
        if (status < 0 && !err) err = cerr;
    }
    s->owns_fd = false;
    s->write_len = 0u;
    s->read_pos = s->read_end = 0u;
    Atom *result = intr ? NULL
        : (err ? os_failed(arena, "close", path, err, obs, true)
               : atom_symbol(arena, "fs:closed"));
    (void)cetta_native_handle_close(ctx, stream_kind, id);
    return result;
}

static bool fs_bool_arg(Atom *atom, bool *out) {
    atom = atom_prime_held_payload(atom);
    if (!atom) return false;
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_BOOL) {
        *out = atom->ground.bval;
        return true;
    }
    if (atom_is_symbol(atom, "True") || atom_is_symbol(atom, "true")) {
        *out = true;
        return true;
    }
    if (atom_is_symbol(atom, "False") || atom_is_symbol(atom, "false")) {
        *out = false;
        return true;
    }
    return false;
}

static bool fs_buffering_arg(Atom *atom, int64_t *out, bool *overflow_out) {
    *overflow_out = false;
    atom = atom_prime_held_payload(atom);
    if (!atom || atom->kind != ATOM_GROUNDED) return false;
    if (atom->ground.gkind == GV_BIGINT) {
        *overflow_out = true;
        return false;
    }
    if (atom->ground.gkind != GV_INT) return false;
    int64_t v = atom->ground.ival;
    if (v < -1) return false;
    if (v > (int64_t)CETTA_FS_STREAM_MAX_BUF) {
        *overflow_out = true;
        return false;
    }
    *out = v;
    return true;
}

static size_t fs_stream_buf_cap(int64_t buffering, const struct stat *info) {
    if (buffering == 0) return 0u;
    if (buffering > 0) return (size_t)buffering;
    if (info && info->st_blksize > 1 && (size_t)info->st_blksize <= 1048576u)
        return (size_t)info->st_blksize;
    return CETTA_FS_STREAM_DEFAULT_BUF;
}

static void fs_fill_random_bytes(uint8_t *dst, size_t n) {
    size_t got = 0u;
#ifdef CETTA_FS_HAS_GETRANDOM
    while (got < n) {
        ssize_t r = getrandom(dst + got, n - got, 0u);
        if (r < 0) {
            if (errno == EINTR) continue;
            break;
        }
        got += (size_t)r;
    }
#endif
    if (got < n) {
        int ufd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
        if (ufd >= 0) {
            while (got < n) {
                ssize_t r = read(ufd, dst + got, n - got);
                if (r < 0) {
                    if (errno == EINTR) continue;
                    break;
                }
                if (r == 0) break;
                got += (size_t)r;
            }
            (void)close(ufd);
        }
    }
    if (got < n) {
        static _Thread_local uint64_t fallback_seq = 0u;
        struct timespec ts = {0, 0};
        (void)clock_gettime(CLOCK_MONOTONIC, &ts);
        uint64_t state = ((uint64_t)ts.tv_sec << 32) ^ (uint64_t)ts.tv_nsec ^
                         ((uint64_t)(uintptr_t)dst) ^ ((uint64_t)getpid() << 16) ^
                         (++fallback_seq * 0x9e3779b97f4a7c15ULL);
        while (got < n) {
            state ^= state >> 12;
            state ^= state << 25;
            state ^= state >> 27;
            uint64_t v = state * 0x2545f4914f6cdd1dULL;
            for (unsigned b = 0u; b < 8u && got < n; ++b)
                dst[got++] = (uint8_t)((v >> (b * 8u)) & 0xffu);
        }
    }
}

static Atom *fs_open_stream_op(CettaLibraryContext *ctx, Arena *arena,
                               Atom **args, uint32_t nargs) {
    if (nargs != 4u || !args[0] || !args[1] || !args[2] || !args[3])
        return failed(arena, "fs:invalid-argument", "open-stream", "", 0, 0u, true,
                      "expected (fs:open-stream owner mode buffering close-fd)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], true, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "open-stream", "", 0, 0u, false,
                      "expected a live file or stream owner");
    if (ref.is_directory)
        return os_failed(arena, "open-stream", ref.path, EISDIR, 0u, true);
    if (st == FS_FD_REF_CLOSED_FD || !ref.cell)
        return os_failed(arena, "open-stream", ref.path, EBADF, 0u, true);

    Atom *mode_atom = atom_prime_held_payload(args[1]);
    bool readable = false, writable = false, seek_end = false;
    if (atom_is_symbol(mode_atom, "read")) {
        readable = true;
    } else if (atom_is_symbol(mode_atom, "write")) {
        writable = true;
    } else if (atom_is_symbol(mode_atom, "read-write")) {
        readable = true;
        writable = true;
    } else if (atom_is_symbol(mode_atom, "append")) {
        writable = true;
        seek_end = true;
    } else if (atom_is_symbol(mode_atom, "append-read-write")) {
        readable = true;
        writable = true;
        seek_end = true;
    } else {
        return failed(arena, "fs:invalid-argument", "open-stream", ref.path, 0, 0u, true,
                      "expected mode read, write, read-write, append, or append-read-write");
    }

    int64_t buffering = 0;
    bool buf_ov = false;
    if (!fs_buffering_arg(args[2], &buffering, &buf_ov)) {
        if (buf_ov)
            return os_failed(arena, "open-stream", ref.path, EOVERFLOW, 0u, true);
        return failed(arena, "fs:invalid-argument", "open-stream", ref.path, 0, 0u, true,
                      "expected buffering -1 (default), 0 (unbuffered), or positive byte count");
    }

    bool close_fd = false;
    if (!fs_bool_arg(args[3], &close_fd))
        return failed(arena, "fs:invalid-argument", "open-stream", ref.path, 0, 0u, true,
                      "expected boolean close-fd (True or False)");

    struct stat info;
    if (fstat(ref.fd, &info) < 0)
        return os_failed(arena, "open-stream", ref.path, errno, 0u, true);
    if (S_ISDIR(info.st_mode))
        return os_failed(arena, "open-stream", ref.path, EISDIR, 0u, true);

    size_t buf_cap = fs_stream_buf_cap(buffering, &info);
    FsStream *s = calloc(1u, sizeof(*s));
    if (!s)
        return os_failed(arena, "open-stream", ref.path, ENOMEM, 0u, true);
    if (buf_cap > 0u) {
        s->buf = malloc(buf_cap);
        if (!s->buf) {
            free(s);
            return os_failed(arena, "open-stream", ref.path, ENOMEM, 0u, true);
        }
    }
    s->readable = readable;
    s->writable = writable;
    s->buf_cap = buf_cap;

    uint64_t id = 0u;
    if (!cetta_native_handle_alloc(ctx, stream_kind, s, release_stream, &id)) {
        free(s->buf);
        free(s);
        return os_failed(arena, "open-stream", ref.path, ENOMEM, 0u, true);
    }
    s->cell = fs_fd_cell_ref(ref.cell);
    (void)cetta_native_handle_set_turn(ctx, stream_kind, id, &s->cell->turn);
    if (close_fd) {
        s->owns_fd = true;
        s->cell->owner_token++;
        s->owner_token = s->cell->owner_token;
    }
    if (seek_end) {
        off_t end_pos = lseek(ref.fd, 0, SEEK_END);
        if (end_pos >= 0) s->observed = (uint64_t)end_pos;
    }
    return cetta_native_handle_owned_atom(ctx, arena, stream_kind, id);
}

static Atom *fs_flush_op(CettaLibraryContext *ctx, Arena *arena,
                         Atom **args, uint32_t nargs) {
    if (nargs != 1u || !args[0])
        return failed(arena, "fs:invalid-argument", "flush", "", 0, 0u, true,
                      "expected (fs:flush owner)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], false, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "flush", "", 0, 0u, false,
                      "expected a live file or stream owner");
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "flush", ref.path, EBADF, ref.observed, false);
    if (ref.stream) {
        if (ref.stream->write_len > 0u) {
            int ferr = 0;
            bool intr = false;
            if (!stream_flush_writes(ref.stream, &ferr, &intr)) {
                if (intr) return NULL;
                return os_failed(arena, "flush", ref.path, ferr, ref.stream->observed, false);
            }
        }
        if (ref.stream->readable && ref.stream->writable &&
            ref.stream->read_end > ref.stream->read_pos) {
            int rerr = 0;
            if (!stream_discard_read_ahead(ref.stream, &rerr))
                return os_failed(arena, "flush", ref.path, rerr, ref.stream->observed, false);
        }
    }
    return atom_symbol(arena, "fs:flushed");
}

static Atom *fs_tell_op(CettaLibraryContext *ctx, Arena *arena,
                        Atom **args, uint32_t nargs) {
    if (nargs != 1u || !args[0])
        return failed(arena, "fs:invalid-argument", "tell", "", 0, 0u, true,
                      "expected (fs:tell owner)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], false, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "tell", "", 0, 0u, false,
                      "expected a live file or stream owner");
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "tell", ref.path, EBADF, ref.observed, false);
    if (ref.stream) {
        int64_t pos = 0;
        int err = 0;
        if (!stream_tell_pos(ref.stream, &pos, &err))
            return os_failed(arena, "tell", ref.path, err, ref.observed, false);
        return atom_expr2(arena, atom_symbol(arena, "fs:offset"), atom_int(arena, pos));
    }
    off_t pos = lseek(ref.fd, 0, SEEK_CUR);
    if (pos < 0)
        return os_failed(arena, "tell", ref.path, errno, ref.observed, ref.position_known);
    if ((uintmax_t)pos > (uint64_t)INT64_MAX)
        return os_failed(arena, "tell", ref.path, EOVERFLOW, ref.observed, false);
    return atom_expr2(arena, atom_symbol(arena, "fs:offset"), atom_int(arena, (int64_t)pos));
}

static Atom *fs_fd_number_op(CettaLibraryContext *ctx, Arena *arena,
                             Atom **args, uint32_t nargs) {
    if (nargs != 1u || !args[0])
        return failed(arena, "fs:invalid-argument", "fd-number", "", 0, 0u, true,
                      "expected (fs:fd-number owner)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], true, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "fd-number", "", 0, 0u, false,
                      "expected a live file, stream, or directory owner");
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "fd-number", ref.path, EBADF, ref.observed, false);
    return atom_expr2(arena, atom_symbol(arena, "fs:fd-observed"), atom_int(arena, (int64_t)ref.fd));
}

static Atom *fs_open_temp_file_op(CettaLibraryContext *ctx, Arena *arena,
                                  Atom **args, uint32_t nargs) {
    if (nargs != 2u || !args[0] || !args[1])
        return failed(arena, "fs:invalid-argument", "open-temp-file", "", 0, 0u, true,
                      "expected (fs:open-temp-file dir-or-default buffering)");
    int64_t buffering = 0;
    bool buf_ov = false;
    if (!fs_buffering_arg(args[1], &buffering, &buf_ov)) {
        if (buf_ov)
            return os_failed(arena, "open-temp-file", "", EOVERFLOW, 0u, true);
        return failed(arena, "fs:invalid-argument", "open-temp-file", "", 0, 0u, true,
                      "expected buffering -1 (default), 0 (unbuffered), or positive byte count");
    }

    Atom *dir_atom = atom_prime_held_payload(args[0]);
    int dfd = -1;
    bool close_dirfd = false;
    const char *dir_label = "";
    uint64_t dir_id = 0u;
    if (atom_is_symbol(dir_atom, "default")) {
        const char *env_tmp = getenv("TMPDIR");
        dir_label = (env_tmp && env_tmp[0] != '\0') ? env_tmp : "/tmp";
        dfd = cetta_fs_open_owned(dir_label, O_RDONLY | O_DIRECTORY, 0);
        if (dfd < 0) {
            if (errno == EINTR && eval_native_interrupted()) return NULL;
            return os_failed(arena, "open-temp-file", dir_label, errno, 0u, true);
        }
        close_dirfd = true;
    } else if (cetta_native_handle_arg(dir_atom, directory_kind, &dir_id)) {
        FsCursor *dcur = cetta_native_handle_get(ctx, directory_kind, dir_id);
        if (!dcur || !dcur->directory)
            return failed(arena, "fs:invalid-handle", "open-temp-file", "", 0, 0u, false,
                          "expected default, a directory path, or a live directory-reader owner");
        dfd = dirfd(dcur->directory);
        dir_label = dcur->path ? dcur->path : "";
        if (dfd < 0)
            return os_failed(arena, "open-temp-file", dir_label, EBADF, 0u, true);
    } else {
        const char *dir_path = path_arg(dir_atom);
        if (!dir_path)
            return failed(arena, "fs:invalid-argument", "open-temp-file", "", 0, 0u, true,
                          "expected default, a NUL-free directory path, or a live directory-reader owner");
        dir_label = dir_path;
        dfd = cetta_fs_open_owned(dir_path, O_RDONLY | O_DIRECTORY, 0);
        if (dfd < 0) {
            if (errno == EINTR && eval_native_interrupted()) return NULL;
            return os_failed(arena, "open-temp-file", dir_label, errno, 0u, true);
        }
        close_dirfd = true;
    }

    int fd = -1;
    int saved_err = 0;
#ifdef O_TMPFILE
    fd = open_owned_at(dfd, ".", O_TMPFILE | O_RDWR | O_EXCL, 0600);
    saved_err = errno;
    if (fd < 0 && saved_err == EINTR && eval_native_interrupted()) {
        if (close_dirfd) (void)close(dfd);
        return NULL;
    }
    bool need_fallback = (fd < 0 && (saved_err == EOPNOTSUPP || saved_err == EISDIR ||
                                     saved_err == ENOENT || saved_err == EACCES ||
                                     saved_err == EINVAL));
#else
    bool need_fallback = true;
#endif
    if (need_fallback) {
        static const char hex[] = "0123456789abcdef";
        for (unsigned attempt = 0u; attempt < 64u; ++attempt) {
            uint8_t rnd[16];
            fs_fill_random_bytes(rnd, sizeof(rnd));
            char name[48];
            memcpy(name, ".tmp-", 5u);
            for (size_t i = 0u; i < sizeof(rnd); ++i) {
                name[5u + i * 2u] = hex[(rnd[i] >> 4) & 0xfu];
                name[5u + i * 2u + 1u] = hex[rnd[i] & 0xfu];
            }
            name[5u + 32u] = '\0';
            fd = open_owned_at(dfd, name, O_RDWR | O_CREAT | O_EXCL, 0600);
            if (fd < 0) {
                saved_err = errno;
                if (saved_err == EINTR && eval_native_interrupted()) {
                    if (close_dirfd) (void)close(dfd);
                    return NULL;
                }
                if (saved_err == EEXIST) continue;
                break;
            }
            if (unlinkat(dfd, name, 0) < 0) {
                saved_err = errno;
                (void)close(fd);
                fd = -1;
            }
            break;
        }
    }
    if (close_dirfd) (void)close(dfd);
    if (fd < 0)
        return os_failed(arena, "open-temp-file", dir_label, saved_err ? saved_err : EIO, 0u, true);

    struct stat info;
    if (fstat(fd, &info) < 0) {
        int code = errno;
        (void)close(fd);
        return os_failed(arena, "open-temp-file", dir_label, code, 0u, true);
    }
    size_t buf_cap = fs_stream_buf_cap(buffering, &info);
    FsFdCell *cell = fs_fd_cell_new(fd, "<temporary>");
    if (!cell) {
        (void)close(fd);
        return os_failed(arena, "open-temp-file", dir_label, ENOMEM, 0u, true);
    }
    FsStream *s = calloc(1u, sizeof(*s));
    if (!s) {
        fs_fd_cell_unref(cell);
        return os_failed(arena, "open-temp-file", dir_label, ENOMEM, 0u, true);
    }
    if (buf_cap > 0u) {
        s->buf = malloc(buf_cap);
        if (!s->buf) {
            free(s);
            fs_fd_cell_unref(cell);
            return os_failed(arena, "open-temp-file", dir_label, ENOMEM, 0u, true);
        }
    }
    s->cell = cell;
    s->owns_fd = true;
    s->owner_token = cell->owner_token;
    s->readable = true;
    s->writable = true;
    s->buf_cap = buf_cap;

    uint64_t id = 0u;
    if (!cetta_native_handle_alloc(ctx, stream_kind, s, release_stream, &id)) {
        release_stream(s);
        return os_failed(arena, "open-temp-file", dir_label, ENOMEM, 0u, true);
    }
    (void)cetta_native_handle_set_turn(ctx, stream_kind, id, &s->cell->turn);
    return cetta_native_handle_owned_atom(ctx, arena, stream_kind, id);
}

/* ── Descriptor-relative (*at), descriptor stat/truncate/fchown, and xattr ── */

static bool fs_resolve_dir_owner(CettaLibraryContext *ctx, Atom *arg,
                                 int *dfd_out, const char **base_path_out) {
    arg = atom_prime_held_payload(arg);
    if (!arg) return false;
    if (atom_is_symbol(arg, "cwd")) {
        *dfd_out = AT_FDCWD;
        *base_path_out = NULL;
        return true;
    }
    uint64_t id = 0u;
    if (!cetta_native_handle_arg(arg, directory_kind, &id))
        return false;
    FsCursor *cursor = cetta_native_handle_get(ctx, directory_kind, id);
    if (!cursor || !cursor->directory)
        return false;
    int dfd = dirfd(cursor->directory);
    if (dfd < 0) return false;
    *dfd_out = dfd;
    *base_path_out = cursor->path;
    return true;
}

static bool fs_dir_open_flags(Atom *list, int *flags_out) {
    list = atom_prime_held_payload(list);
    if (!list || list->kind != ATOM_EXPR) return false;
    int flags = O_RDONLY | O_DIRECTORY;
    for (CettaExprLen i = 0u; i < list->expr.len; ++i) {
        Atom *flag = atom_prime_held_payload(list->expr.elems[i]);
        if (!flag || flag->kind != ATOM_GROUNDED || flag->ground.gkind != GV_STRING)
            return false;
        if (atom_string_equals_cstr(flag, "no-follow")) flags |= O_NOFOLLOW;
        else return false;
    }
    *flags_out = flags;
    return true;
}

static bool fs_open_at_flags(Atom *list, int *flags_out) {
    list = atom_prime_held_payload(list);
    if (!list || list->kind != ATOM_EXPR) return false;
    int flags = 0;
    for (CettaExprLen i = 0u; i < list->expr.len; ++i) {
        Atom *flag = atom_prime_held_payload(list->expr.elems[i]);
        if (!flag || flag->kind != ATOM_GROUNDED || flag->ground.gkind != GV_STRING)
            return false;
        if (atom_string_equals_cstr(flag, "append")) flags |= O_APPEND;
        else if (atom_string_equals_cstr(flag, "create")) flags |= O_CREAT;
        else if (atom_string_equals_cstr(flag, "truncate")) flags |= O_TRUNC;
        else if (atom_string_equals_cstr(flag, "exclusive")) flags |= O_EXCL;
        else if (atom_string_equals_cstr(flag, "no-follow")) flags |= O_NOFOLLOW;
        else if (atom_string_equals_cstr(flag, "non-block")) flags |= O_NONBLOCK;
        else return false;
    }
    *flags_out = flags;
    return true;
}

static Atom *fs_stat_observed_value(Arena *arena, const struct stat *info,
                                    const char *operation, const char *path,
                                    uint64_t observed, bool position_known) {
    if (info->st_size < 0 || (uintmax_t)info->st_size > (uint64_t)INT64_MAX ||
        (uintmax_t)info->st_mode > (uint64_t)INT64_MAX ||
        (uintmax_t)info->st_nlink > (uint64_t)INT64_MAX ||
        (uintmax_t)info->st_uid > (uint64_t)INT64_MAX ||
        (uintmax_t)info->st_gid > (uint64_t)INT64_MAX)
        return os_failed(arena, operation, path, EOVERFLOW, observed, position_known);
    char device[3u * sizeof(uintmax_t) + 1u], inode[sizeof(device)];
    snprintf(device, sizeof(device), "%ju", (uintmax_t)info->st_dev);
    snprintf(inode, sizeof(inode), "%ju", (uintmax_t)info->st_ino);
    Atom *identity = atom_expr3(arena, atom_symbol(arena, "fs:identity"),
        atom_string(arena, device), atom_string(arena, inode));
    return atom_expr(arena, (Atom *[]){
        atom_symbol(arena, "fs:stat-observed"),
        atom_symbol(arena, mode_kind(info->st_mode)),
        atom_int(arena, (int64_t)info->st_mode),
        atom_int(arena, (int64_t)info->st_size),
        identity,
        atom_int(arena, (int64_t)info->st_nlink),
        atom_int(arena, (int64_t)info->st_uid),
        atom_int(arena, (int64_t)info->st_gid)
    }, 8u);
}

static Atom *fs_open_directory_at_op(CettaLibraryContext *ctx, Arena *arena,
                                     Atom **args, uint32_t nargs) {
    if (nargs != 3u || !args[0] || !args[1] || !args[2])
        return failed(arena, "fs:invalid-argument", "open-directory-at", "", 0, 0u, true,
                      "expected (fs:open-directory-at owner name flags)");
    int dfd = AT_FDCWD;
    const char *base_path = NULL;
    if (!fs_resolve_dir_owner(ctx, args[0], &dfd, &base_path))
        return failed(arena, "fs:invalid-handle", "open-directory-at", "", 0, 0u, false,
                      "expected cwd or a live directory-reader owner");
    const char *name = path_arg(atom_prime_held_payload(args[1]));
    int flags = 0;
    if (!name || !fs_dir_open_flags(args[2], &flags))
        return failed(arena, "fs:invalid-argument", "open-directory-at", name ? name : "",
                      0, 0u, true, "expected a NUL-free path and directory flag list (no-follow)");
    return open_cursor_at(ctx, arena, dfd, base_path, name, directory_kind,
                          "open-directory-at", flags, 0, false);
}

static Atom *fs_make_directory_at_op(CettaLibraryContext *ctx, Arena *arena,
                                     Atom **args, uint32_t nargs) {
    if (nargs != 3u || !args[0] || !args[1] || !args[2])
        return failed(arena, "fs:invalid-argument", "make-directory-at", "", 0, 0u, true,
                      "expected (fs:make-directory-at owner name mode)");
    int dfd = AT_FDCWD;
    const char *base_path = NULL;
    if (!fs_resolve_dir_owner(ctx, args[0], &dfd, &base_path))
        return failed(arena, "fs:invalid-handle", "make-directory-at", "", 0, 0u, false,
                      "expected cwd or a live directory-reader owner");
    const char *name = path_arg(atom_prime_held_payload(args[1]));
    mode_t mode = 0;
    if (!name || !mode_arg(atom_prime_held_payload(args[2]), &mode))
        return failed(arena, "fs:invalid-argument", "make-directory-at", name ? name : "",
                      0, 0u, true, "expected a NUL-free path and mode integer 0..07777");
    int status;
    do status = mkdirat(dfd, name, mode);
    while (status < 0 && errno == EINTR && !eval_native_interrupted());
    if (status < 0) {
        if (errno == EINTR && eval_native_interrupted()) return NULL;
        return os_failed(arena, "make-directory-at", name, errno, 0u, true);
    }
    return atom_unit(arena);
}

static Atom *fs_open_at_op(CettaLibraryContext *ctx, Arena *arena,
                           Atom **args, uint32_t nargs) {
    if (nargs != 5u || !args[0] || !args[1] || !args[2] || !args[3] || !args[4])
        return failed(arena, "fs:invalid-argument", "open-at", "", 0, 0u, true,
                      "expected (fs:open-at owner name read|write|read-write flags mode)");
    int dfd = AT_FDCWD;
    const char *base_path = NULL;
    if (!fs_resolve_dir_owner(ctx, args[0], &dfd, &base_path))
        return failed(arena, "fs:invalid-handle", "open-at", "", 0, 0u, false,
                      "expected cwd or a live directory-reader owner");
    const char *name = path_arg(atom_prime_held_payload(args[1]));
    Atom *access_atom = atom_prime_held_payload(args[2]);
    int access_flag = 0;
    const char *kind = NULL;
    if (atom_is_symbol(access_atom, "read")) {
        access_flag = O_RDONLY;
        kind = file_kind;
    } else if (atom_is_symbol(access_atom, "write")) {
        access_flag = O_WRONLY;
        kind = writer_kind;
    } else if (atom_is_symbol(access_atom, "read-write")) {
        access_flag = O_RDWR;
        kind = read_write_kind;
    }
    int extra_flags = 0;
    mode_t mode = 0;
    if (!name || !kind || !fs_open_at_flags(args[3], &extra_flags) ||
        !mode_arg(atom_prime_held_payload(args[4]), &mode))
        return failed(arena, "fs:invalid-argument", "open-at", name ? name : "",
                      0, 0u, true,
                      "expected a NUL-free path, read|write|read-write, flag list, and mode 0..07777");
    return open_cursor_at(ctx, arena, dfd, base_path, name, kind, "open-at",
                          access_flag | extra_flags, mode, false);
}

static Atom *fs_fd_stat_op(CettaLibraryContext *ctx, Arena *arena,
                           Atom **args, uint32_t nargs) {
    if (nargs != 1u || !args[0])
        return failed(arena, "fs:invalid-argument", "fd-stat", "", 0, 0u, true,
                      "expected (fs:fd-stat owner)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], true, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "fd-stat", "", 0, 0u, false,
                      "expected a live file, stream, or directory owner");
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "fd-stat", ref.path, EBADF, ref.observed, false);
    struct stat info;
    if (fstat(ref.fd, &info) < 0)
        return os_failed(arena, "fd-stat", ref.path, errno, ref.observed, ref.position_known);
    return fs_stat_observed_value(arena, &info, "fd-stat", ref.path,
                                  ref.observed, ref.position_known);
}

static Atom *fs_stat_at_op(CettaLibraryContext *ctx, Arena *arena,
                           Atom **args, uint32_t nargs) {
    if (nargs != 3u || !args[0] || !args[1] || !args[2])
        return failed(arena, "fs:invalid-argument", "stat-at", "", 0, 0u, true,
                      "expected (fs:stat-at owner name follow|no-follow)");
    int dfd = AT_FDCWD;
    const char *base_path = NULL;
    if (!fs_resolve_dir_owner(ctx, args[0], &dfd, &base_path))
        return failed(arena, "fs:invalid-handle", "stat-at", "", 0, 0u, false,
                      "expected cwd or a live directory-reader owner");
    const char *name = path_arg(atom_prime_held_payload(args[1]));
    Atom *pol = atom_prime_held_payload(args[2]);
    bool follow = atom_is_symbol(pol, "follow");
    bool no_follow = atom_is_symbol(pol, "no-follow");
    if (!name || (!follow && !no_follow))
        return failed(arena, "fs:invalid-argument", "stat-at", name ? name : "",
                      0, 0u, true, "expected a NUL-free path and follow or no-follow policy");
    struct stat info;
    if (fstatat(dfd, name, &info, follow ? 0 : AT_SYMLINK_NOFOLLOW) < 0)
        return os_failed(arena, "stat-at", name, errno, 0u, true);
    return fs_stat_observed_value(arena, &info, "stat-at", name, 0u, true);
}

static Atom *fs_rename_at_op(CettaLibraryContext *ctx, Arena *arena,
                             Atom **args, uint32_t nargs) {
    if (nargs != 4u || !args[0] || !args[1] || !args[2] || !args[3])
        return failed(arena, "fs:invalid-argument", "rename-at", "", 0, 0u, true,
                      "expected (fs:rename-at src-owner src-name dst-owner dst-name)");
    int src_dfd = AT_FDCWD, dst_dfd = AT_FDCWD;
    const char *src_base = NULL, *dst_base = NULL;
    if (!fs_resolve_dir_owner(ctx, args[0], &src_dfd, &src_base) ||
        !fs_resolve_dir_owner(ctx, args[2], &dst_dfd, &dst_base))
        return failed(arena, "fs:invalid-handle", "rename-at", "", 0, 0u, false,
                      "expected cwd or live directory-reader owners");
    const char *src_name = path_arg(atom_prime_held_payload(args[1]));
    const char *dst_name = path_arg(atom_prime_held_payload(args[3]));
    if (!src_name || !dst_name)
        return failed(arena, "fs:invalid-argument", "rename-at", src_name ? src_name : "",
                      0, 0u, true, "expected NUL-free source and destination paths");
    if (renameat(src_dfd, src_name, dst_dfd, dst_name) < 0)
        return os_failed(arena, "rename-at", src_name, errno, 0u, true);
    return atom_unit(arena);
}

static Atom *fs_remove_at_op(CettaLibraryContext *ctx, Arena *arena,
                             Atom **args, uint32_t nargs) {
    if (nargs != 2u || !args[0] || !args[1])
        return failed(arena, "fs:invalid-argument", "remove-at", "", 0, 0u, true,
                      "expected (fs:remove-at owner name)");
    int dfd = AT_FDCWD;
    const char *base_path = NULL;
    if (!fs_resolve_dir_owner(ctx, args[0], &dfd, &base_path))
        return failed(arena, "fs:invalid-handle", "remove-at", "", 0, 0u, false,
                      "expected cwd or a live directory-reader owner");
    const char *name = path_arg(atom_prime_held_payload(args[1]));
    if (!name)
        return failed(arena, "fs:invalid-argument", "remove-at", "", 0, 0u, true,
                      "expected a NUL-free path");
    if (unlinkat(dfd, name, 0) < 0)
        return os_failed(arena, "remove-at", name, errno, 0u, true);
    return atom_unit(arena);
}

static Atom *fs_remove_directory_at_op(CettaLibraryContext *ctx, Arena *arena,
                                       Atom **args, uint32_t nargs) {
    if (nargs != 2u || !args[0] || !args[1])
        return failed(arena, "fs:invalid-argument", "remove-directory-at", "", 0, 0u, true,
                      "expected (fs:remove-directory-at owner name)");
    int dfd = AT_FDCWD;
    const char *base_path = NULL;
    if (!fs_resolve_dir_owner(ctx, args[0], &dfd, &base_path))
        return failed(arena, "fs:invalid-handle", "remove-directory-at", "", 0, 0u, false,
                      "expected cwd or a live directory-reader owner");
    const char *name = path_arg(atom_prime_held_payload(args[1]));
    if (!name)
        return failed(arena, "fs:invalid-argument", "remove-directory-at", "", 0, 0u, true,
                      "expected a NUL-free path");
    if (unlinkat(dfd, name, AT_REMOVEDIR) < 0)
        return os_failed(arena, "remove-directory-at", name, errno, 0u, true);
    return atom_unit(arena);
}

typedef struct {
    char *name;
    unsigned char d_type;
} FsTreeEntry;

typedef struct {
    int fd;
    int parent_fd;
    dev_t device;
    ino_t inode;
    char *name;
    char *full_path;
    FsTreeEntry *entries;
    size_t entry_count;
    size_t entry_index;
} FsTreeFrame;

static void fs_tree_free_frame(FsTreeFrame *frame) {
    if (frame->fd >= 0) {
        (void)close(frame->fd);
        frame->fd = -1;
    }
    for (size_t i = 0u; i < frame->entry_count; ++i)
        free(frame->entries[i].name);
    free(frame->entries);
    free(frame->name);
    free(frame->full_path);
    memset(frame, 0, sizeof(*frame));
    frame->fd = -1;
}

static void fs_tree_unwind_all(FsTreeFrame *stack, size_t depth) {
    while (depth > 0u) {
        depth--;
        fs_tree_free_frame(&stack[depth]);
    }
    free(stack);
}

static char *fs_tree_trim_trailing_slashes(const char *path) {
    size_t len = strlen(path);
    while (len > 1u && path[len - 1u] == '/') len--;
    char *copy = malloc(len + 1u);
    if (!copy) return NULL;
    memcpy(copy, path, len);
    copy[len] = '\0';
    return copy;
}

static bool fs_tree_enter_dir(int parent_fd, const char *name, const char *full_path,
                              FsTreeFrame **stack_io, size_t *depth_io, size_t *cap_io,
                              int *err_out, const char **msg_out, bool *interrupted_out) {
    *err_out = 0;
    *msg_out = NULL;
    *interrupted_out = false;

    struct stat orig_st;
    if (fstatat(parent_fd, name, &orig_st, AT_SYMLINK_NOFOLLOW) < 0) {
        *err_out = errno;
        return false;
    }
    if (S_ISLNK(orig_st.st_mode)) {
        *err_out = ELOOP;
        *msg_out = "cannot remove a symbolic link as a directory tree";
        return false;
    }
    if (!S_ISDIR(orig_st.st_mode)) {
        *err_out = ENOTDIR;
        return false;
    }

    int fd = open_owned_at(parent_fd, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_NONBLOCK, 0);
    if (fd < 0) {
        if (errno == EINTR && eval_native_interrupted()) {
            *interrupted_out = true;
            return false;
        }
        *err_out = errno;
        return false;
    }

    struct stat opened_st;
    if (fstat(fd, &opened_st) < 0) {
        *err_out = errno;
        (void)close(fd);
        return false;
    }
    if (!S_ISDIR(opened_st.st_mode) ||
        opened_st.st_dev != orig_st.st_dev ||
        opened_st.st_ino != orig_st.st_ino) {
        *err_out = ELOOP;
        *msg_out = "directory identity changed during tree removal";
        (void)close(fd);
        return false;
    }
    for (size_t i = 0u; i < *depth_io; ++i) {
        if ((*stack_io)[i].device == opened_st.st_dev &&
            (*stack_io)[i].inode == opened_st.st_ino) {
            *err_out = ELOOP;
            *msg_out = "directory cycle detected during tree removal";
            (void)close(fd);
            return false;
        }
    }

    int scan_fd = fcntl(fd, F_DUPFD_CLOEXEC, 3);
    if (scan_fd < 0) {
        *err_out = errno;
        (void)close(fd);
        return false;
    }
    DIR *dir = fdopendir(scan_fd);
    if (!dir) {
        *err_out = errno;
        (void)close(scan_fd);
        (void)close(fd);
        return false;
    }

    FsTreeEntry *entries = NULL;
    size_t count = 0u, ecap = 0u;
    int read_err = 0;
    for (;;) {
        errno = 0;
        struct dirent *ent = readdir(dir);
        if (!ent) {
            read_err = errno;
            break;
        }
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0)
            continue;
        if (count == ecap) {
            size_t next_cap = ecap ? ecap * 2u : 16u;
            FsTreeEntry *grown = realloc(entries, next_cap * sizeof(*entries));
            if (!grown) {
                read_err = ENOMEM;
                break;
            }
            entries = grown;
            ecap = next_cap;
        }
        char *ename = strdup(ent->d_name);
        if (!ename) {
            read_err = ENOMEM;
            break;
        }
        entries[count].name = ename;
        entries[count].d_type = ent->d_type;
        count++;
    }
    (void)closedir(dir);
    if (read_err) {
        for (size_t i = 0u; i < count; ++i) free(entries[i].name);
        free(entries);
        (void)close(fd);
        *err_out = read_err;
        return false;
    }

    if (*depth_io == *cap_io) {
        size_t next_cap = *cap_io ? (*cap_io) * 2u : 16u;
        FsTreeFrame *grown = realloc(*stack_io, next_cap * sizeof(*grown));
        if (!grown) {
            for (size_t i = 0u; i < count; ++i) free(entries[i].name);
            free(entries);
            (void)close(fd);
            *err_out = ENOMEM;
            return false;
        }
        *stack_io = grown;
        *cap_io = next_cap;
    }

    char *name_copy = strdup(name);
    char *path_copy = strdup(full_path);
    if (!name_copy || !path_copy) {
        free(name_copy);
        free(path_copy);
        for (size_t i = 0u; i < count; ++i) free(entries[i].name);
        free(entries);
        (void)close(fd);
        *err_out = ENOMEM;
        return false;
    }

    FsTreeFrame *slot = &(*stack_io)[*depth_io];
    slot->fd = fd;
    slot->parent_fd = parent_fd;
    slot->device = opened_st.st_dev;
    slot->inode = opened_st.st_ino;
    slot->name = name_copy;
    slot->full_path = path_copy;
    slot->entries = entries;
    slot->entry_count = count;
    slot->entry_index = 0u;
    (*depth_io)++;
    return true;
}

static Atom *fs_remove_tree_op(CettaLibraryContext *ctx, Arena *arena,
                               Atom **args, uint32_t nargs) {
    if (nargs != 3u || !args[0] || !args[1] || !args[2])
        return failed(arena, "fs:invalid-argument", "remove-tree", "", 0, 0u, true,
                      "expected (fs:remove-tree owner path strict|ignore-errors)");
    int root_dfd = AT_FDCWD;
    const char *base_path = NULL;
    if (!fs_resolve_dir_owner(ctx, args[0], &root_dfd, &base_path))
        return failed(arena, "fs:invalid-handle", "remove-tree", "", 0, 0u, false,
                      "expected cwd or a live directory-reader owner");
    const char *raw_path = path_arg(atom_prime_held_payload(args[1]));
    Atom *mode_atom = atom_prime_held_payload(args[2]);
    bool strict = atom_is_symbol(mode_atom, "strict");
    bool ignore_errors = atom_is_symbol(mode_atom, "ignore-errors");
    if (!raw_path || (!strict && !ignore_errors))
        return failed(arena, "fs:invalid-argument", "remove-tree", raw_path ? raw_path : "",
                      0, 0u, true, "expected a NUL-free path and strict or ignore-errors policy");

    char *clean_path = fs_tree_trim_trailing_slashes(raw_path);
    if (!clean_path)
        return os_failed(arena, "remove-tree", raw_path, ENOMEM, 0u, true);

    if (strcmp(clean_path, "/") == 0) {
        free(clean_path);
        if (ignore_errors)
            return atom_expr3(arena, atom_symbol(arena, "fs:tree-removed"),
                              atom_int(arena, 0), atom_int(arena, 1));
        return failed(arena, fault_kind(EBUSY), "remove-tree", "/", EBUSY, 0u, true,
                      "cannot remove root directory");
    }
    const char *slash = strrchr(clean_path, '/');
    const char *leaf = slash ? slash + 1 : clean_path;
    if (strcmp(leaf, ".") == 0 || strcmp(leaf, "..") == 0) {
        Atom *res = ignore_errors
            ? atom_expr3(arena, atom_symbol(arena, "fs:tree-removed"),
                         atom_int(arena, 0), atom_int(arena, 1))
            : failed(arena, fault_kind(EINVAL), "remove-tree", clean_path, EINVAL, 0u, true,
                     "cannot remove '.' or '..' directory entry");
        free(clean_path);
        return res;
    }

    FsTreeFrame *stack = NULL;
    size_t depth = 0u, cap = 0u;
    uint64_t removed = 0u, refused = 0u;
    int err = 0;
    const char *err_msg = NULL;
    bool interrupted = false;

    if (!fs_tree_enter_dir(root_dfd, clean_path, clean_path,
                           &stack, &depth, &cap, &err, &err_msg, &interrupted)) {
        if (interrupted) {
            free(clean_path);
            fs_tree_unwind_all(stack, depth);
            return NULL;
        }
        Atom *res = ignore_errors
            ? atom_expr3(arena, atom_symbol(arena, "fs:tree-removed"),
                         atom_int(arena, 0), atom_int(arena, 1))
            : (err_msg
                ? failed(arena, fault_kind(err), "remove-tree", clean_path, err, 0u, true, err_msg)
                : os_failed(arena, "remove-tree", clean_path, err, 0u, true));
        free(clean_path);
        fs_tree_unwind_all(stack, depth);
        return res;
    }
    free(clean_path);

    while (depth > 0u) {
        if (eval_native_interrupted()) {
            fs_tree_unwind_all(stack, depth);
            return NULL;
        }
        FsTreeFrame *top = &stack[depth - 1u];
        if (top->entry_index < top->entry_count) {
            FsTreeEntry *ent = &top->entries[top->entry_index++];
            char *child_path = joined_path(top->full_path, ent->name);
            if (!child_path) {
                int jerr = errno ? errno : ENOMEM;
                if (ignore_errors) {
                    refused++;
                    continue;
                }
                Atom *res = os_failed(arena, "remove-tree", top->full_path, jerr, removed, true);
                fs_tree_unwind_all(stack, depth);
                return res;
            }
            bool is_dir = false;
            if (ent->d_type == DT_DIR) {
                is_dir = true;
            } else if (ent->d_type == DT_UNKNOWN) {
                struct stat est;
                if (fstatat(top->fd, ent->name, &est, AT_SYMLINK_NOFOLLOW) < 0) {
                    int serr = errno;
                    if (ignore_errors) {
                        refused++;
                        free(child_path);
                        continue;
                    }
                    Atom *res = os_failed(arena, "remove-tree", child_path, serr, removed, true);
                    free(child_path);
                    fs_tree_unwind_all(stack, depth);
                    return res;
                }
                is_dir = S_ISDIR(est.st_mode);
            }
            if (is_dir) {
                err = 0;
                err_msg = NULL;
                interrupted = false;
                if (!fs_tree_enter_dir(top->fd, ent->name, child_path,
                                       &stack, &depth, &cap, &err, &err_msg, &interrupted)) {
                    if (interrupted) {
                        free(child_path);
                        fs_tree_unwind_all(stack, depth);
                        return NULL;
                    }
                    if (ignore_errors) {
                        refused++;
                        free(child_path);
                        continue;
                    }
                    Atom *res = err_msg
                        ? failed(arena, fault_kind(err), "remove-tree", child_path, err, removed, true, err_msg)
                        : os_failed(arena, "remove-tree", child_path, err, removed, true);
                    free(child_path);
                    fs_tree_unwind_all(stack, depth);
                    return res;
                }
                free(child_path);
                continue;
            }
            if (unlinkat(top->fd, ent->name, 0) < 0) {
                int uerr = errno;
                if (ignore_errors) {
                    refused++;
                } else {
                    Atom *res = os_failed(arena, "remove-tree", child_path, uerr, removed, true);
                    free(child_path);
                    fs_tree_unwind_all(stack, depth);
                    return res;
                }
            } else {
                removed++;
            }
            free(child_path);
            continue;
        }

        int close_st = close(top->fd);
        int close_err = errno;
        top->fd = -1;
        if (close_st < 0) {
            if (ignore_errors) {
                refused++;
            } else {
                Atom *res = os_failed(arena, "remove-tree", top->full_path, close_err, removed, true);
                fs_tree_unwind_all(stack, depth);
                return res;
            }
        }
        if (unlinkat(top->parent_fd, top->name, AT_REMOVEDIR) < 0) {
            int rerr = errno;
            if (ignore_errors) {
                refused++;
            } else {
                Atom *res = os_failed(arena, "remove-tree", top->full_path, rerr, removed, true);
                fs_tree_unwind_all(stack, depth);
                return res;
            }
        } else {
            removed++;
        }
        fs_tree_free_frame(top);
        depth--;
    }

    free(stack);
    return atom_expr3(arena, atom_symbol(arena, "fs:tree-removed"),
                      atom_int(arena, (int64_t)removed),
                      atom_int(arena, (int64_t)refused));
}

static Atom *fs_truncate_op(CettaLibraryContext *ctx, Arena *arena,
                            Atom **args, uint32_t nargs) {
    if (nargs != 2u || !args[0] || !args[1])
        return failed(arena, "fs:invalid-argument", "truncate", "", 0, 0u, true,
                      "expected (fs:truncate owner length-or-current)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], false, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "truncate", "", 0, 0u, false,
                      "expected a live writable file or stream owner");
    if (ref.stream) {
        if (!ref.stream->writable)
            return failed(arena, "fs:invalid-argument", "truncate", ref.path, 0,
                          ref.observed, true, "stream is not writable");
    } else if (!ref.writable) {
        return failed(arena, "fs:invalid-handle", "truncate", "", 0, 0u, false,
                      "expected a live writable file or stream owner");
    }
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "truncate", ref.path, EBADF, ref.observed, false);
    Atom *len_atom = atom_prime_held_payload(args[1]);
    bool use_current = atom_is_symbol(len_atom, "current");
    int64_t explicit_len = 0;
    if (!use_current) {
        if (!len_atom || len_atom->kind != ATOM_GROUNDED)
            return failed(arena, "fs:invalid-argument", "truncate", ref.path, 0,
                          ref.observed, ref.position_known,
                          "expected a nonnegative integer length or current");
        if (len_atom->ground.gkind == GV_BIGINT)
            return os_failed(arena, "truncate", ref.path, EOVERFLOW, ref.observed, ref.position_known);
        if (len_atom->ground.gkind != GV_INT || len_atom->ground.ival < 0)
            return failed(arena, "fs:invalid-argument", "truncate", ref.path, 0,
                          ref.observed, ref.position_known,
                          "expected a nonnegative integer length or current");
        explicit_len = len_atom->ground.ival;
        if ((int64_t)(off_t)explicit_len != explicit_len)
            return os_failed(arena, "truncate", ref.path, EOVERFLOW, ref.observed, ref.position_known);
    }
    if (ref.stream) {
        if (ref.stream->write_len > 0u) {
            int ferr = 0;
            bool intr = false;
            if (!stream_flush_writes(ref.stream, &ferr, &intr)) {
                if (intr) return NULL;
                return os_failed(arena, "truncate", ref.path, ferr, ref.stream->observed, false);
            }
        }
        if (ref.stream->read_end > ref.stream->read_pos) {
            int rerr = 0;
            if (!stream_discard_read_ahead(ref.stream, &rerr))
                return os_failed(arena, "truncate", ref.path, rerr, ref.stream->observed, false);
        }
    }
    off_t target = (off_t)explicit_len;
    if (use_current) {
        target = lseek(ref.fd, 0, SEEK_CUR);
        if (target < 0)
            return os_failed(arena, "truncate", ref.path, errno, ref.observed, ref.position_known);
    }
    int status;
    do status = ftruncate(ref.fd, target);
    while (status < 0 && errno == EINTR && !eval_native_interrupted());
    if (status < 0) {
        if (errno == EINTR && eval_native_interrupted()) return NULL;
        return os_failed(arena, "truncate", ref.path, errno, ref.observed, ref.position_known);
    }
    return atom_symbol(arena, "fs:truncated");
}

static bool fs_id_arg(Atom *atom, uint32_t *id_out, bool *overflow_out) {
    *overflow_out = false;
    atom = atom_prime_held_payload(atom);
    if (!atom || atom->kind != ATOM_GROUNDED) return false;
    if (atom->ground.gkind == GV_BIGINT) {
        *overflow_out = true;
        return false;
    }
    if (atom->ground.gkind != GV_INT) return false;
    int64_t v = atom->ground.ival;
    if (v == -1) {
        *id_out = (uint32_t)-1;
        return true;
    }
    if (v < -1 || v > (int64_t)UINT32_MAX) {
        *overflow_out = true;
        return false;
    }
    *id_out = (uint32_t)v;
    return true;
}

static Atom *fs_set_owner_op(CettaLibraryContext *ctx, Arena *arena,
                             Atom **args, uint32_t nargs) {
    if (nargs != 3u || !args[0] || !args[1] || !args[2])
        return failed(arena, "fs:invalid-argument", "set-owner", "", 0, 0u, true,
                      "expected (fs:set-owner owner uid gid)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], true, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "set-owner", "", 0, 0u, false,
                      "expected a live file, stream, or directory owner");
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "set-owner", ref.path, EBADF, ref.observed, false);
    uint32_t uid = 0u, gid = 0u;
    bool uid_ov = false, gid_ov = false;
    bool uid_ok = fs_id_arg(args[1], &uid, &uid_ov);
    bool gid_ok = fs_id_arg(args[2], &gid, &gid_ov);
    if (uid_ov || gid_ov)
        return os_failed(arena, "set-owner", ref.path, EOVERFLOW, ref.observed, ref.position_known);
    if (!uid_ok || !gid_ok)
        return failed(arena, "fs:invalid-argument", "set-owner", ref.path, 0,
                      ref.observed, ref.position_known, "expected integer uid and gid (or -1)");
    int status;
    do status = fchown(ref.fd, (uid_t)uid, (gid_t)gid);
    while (status < 0 && errno == EINTR && !eval_native_interrupted());
    if (status < 0) {
        if (errno == EINTR && eval_native_interrupted()) return NULL;
        return os_failed(arena, "set-owner", ref.path, errno, ref.observed, ref.position_known);
    }
    return atom_symbol(arena, "fs:owner-set");
}

/* os.readlink(path): the link's target, the bytes the system holds
 * (fs:os-decode gives the str Python decodes from them). */
static Atom *fs_read_link_op(Arena *arena, Atom **args, uint32_t nargs) {
    const char *path = nargs == 1u ? path_arg(args[0]) : NULL;
    if (!path)
        return failed(arena, "fs:invalid-argument", "read-link", "", 0, 0u, true,
                      "expected (fs:read-link path) with a NUL-free path");
    int code = 0;
    char *target = resolve_readlink(path, &code);
    if (!target) return os_failed(arena, "read-link", path, code, 0u, true);
    Atom *value = atom_expr2(arena, atom_symbol(arena, "fs:link-target"),
                             atom_string_n(arena, target, strlen(target)));
    free(target);
    return value;
}

#ifdef CETTA_FS_HAS_XATTR
/* The whole value of one attribute: 0 with a malloc'd buffer, else errno. */
static int fs_fgetxattr_all(int fd, const char *name, char **out, size_t *len) {
    for (unsigned attempt = 0u; attempt < 8u; ++attempt) {
        ssize_t needed = fgetxattr(fd, name, NULL, 0u);
        if (needed < 0) return errno;
        char *buf = malloc(needed ? (size_t)needed : 1u);
        if (!buf) return ENOMEM;
        ssize_t got = needed ? fgetxattr(fd, name, buf, (size_t)needed) : 0;
        if (got < 0) {
            int code = errno;
            free(buf);
            if (code == ERANGE) continue;
            return code;
        }
        *out = buf;
        *len = (size_t)got;
        return 0;
    }
    return ERANGE;
}
#endif

/* The access ACL of one open file given to another.  Linux copies the
 * system.posix_acl_access and system.nfs4_acl attributes, skipping one the
 * filesystem does not support and removing from the target one the source
 * lacks (the target may have inherited it from its directory); macOS uses
 * fcopyfile(COPYFILE_ACL).  This is how Python code copies an ACL on each. */
static Atom *fs_fd_copy_acl_op(CettaLibraryContext *ctx, Arena *arena,
                               Atom **args, uint32_t nargs) {
    if (nargs != 2u || !args[0] || !args[1])
        return failed(arena, "fs:invalid-argument", "fd-copy-acl", "", 0, 0u, true,
                      "expected (fs:fd-copy-acl source-owner target-owner)");
    FsFdRef source, target;
    FsFdRefStatus from = fs_resolve_fd_ref(ctx, args[0], true, true, &source);
    FsFdRefStatus to = fs_resolve_fd_ref(ctx, args[1], true, true, &target);
    if (from == FS_FD_REF_NONE || to == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "fd-copy-acl", "", 0, 0u, false,
                      "expected live file, stream, or directory owners");
    if (from == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "fd-copy-acl", source.path, EBADF, source.observed, false);
    if (to == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "fd-copy-acl", target.path, EBADF, target.observed, false);
#if defined(CETTA_FS_HAS_FCOPYFILE)
    if (fcopyfile(source.fd, target.fd, NULL, COPYFILE_ACL) < 0)
        return os_failed(arena, "fd-copy-acl", target.path, errno, target.observed, target.position_known);
    return atom_symbol(arena, "fs:acl-copied");
#elif defined(CETTA_FS_HAS_XATTR)
    static const char *const names[] = {"system.posix_acl_access", "system.nfs4_acl"};
    for (size_t i = 0u; i < sizeof(names) / sizeof(names[0]); i++) {
        char *value = NULL;
        size_t length = 0u;
        int code = fs_fgetxattr_all(source.fd, names[i], &value, &length);
        if (code == ENOTSUP) continue;
        if (code == ENODATA) {
            if (fremovexattr(target.fd, names[i]) < 0 && errno != ENODATA)
                return os_failed(arena, "fd-copy-acl", target.path, errno, target.observed, target.position_known);
            continue;
        }
        if (code)
            return os_failed(arena, "fd-copy-acl", source.path, code, source.observed, source.position_known);
        int status = fsetxattr(target.fd, names[i], value, length, 0);
        code = errno;
        free(value);
        if (status < 0)
            return os_failed(arena, "fd-copy-acl", target.path, code, target.observed, target.position_known);
    }
    return atom_symbol(arena, "fs:acl-copied");
#else
    return os_failed(arena, "fd-copy-acl", target.path, ENOTSUP, target.observed, target.position_known);
#endif
}

static Atom *fs_fd_getxattr_op(CettaLibraryContext *ctx, Arena *arena,
                               Atom **args, uint32_t nargs) {
    if (nargs != 2u || !args[0] || !args[1])
        return failed(arena, "fs:invalid-argument", "fd-getxattr", "", 0, 0u, true,
                      "expected (fs:fd-getxattr owner attribute-name)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], true, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "fd-getxattr", "", 0, 0u, false,
                      "expected a live file, stream, or directory owner");
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "fd-getxattr", ref.path, EBADF, ref.observed, false);
    const char *attr = path_arg(atom_prime_held_payload(args[1]));
    if (!attr)
        return failed(arena, "fs:invalid-argument", "fd-getxattr", ref.path, 0,
                      ref.observed, ref.position_known, "expected a NUL-free attribute name");
#ifdef CETTA_FS_HAS_XATTR
    int fd = ref.fd;
    for (unsigned attempt = 0u; attempt < 8u; ++attempt) {
        ssize_t needed = fgetxattr(fd, attr, NULL, 0u);
        if (needed < 0)
            return os_failed(arena, "fd-getxattr", ref.path, errno, ref.observed, ref.position_known);
        if (needed == 0)
            return atom_expr2(arena, atom_symbol(arena, "fs:xattr-value"), atom_string_n(arena, "", 0u));
        if ((size_t)needed > (size_t)CETTA_STRING_BYTES_MAX)
            return os_failed(arena, "fd-getxattr", ref.path, EOVERFLOW, ref.observed, ref.position_known);
        char *buf = malloc((size_t)needed);
        if (!buf)
            return os_failed(arena, "fd-getxattr", ref.path, ENOMEM, ref.observed, ref.position_known);
        ssize_t got = fgetxattr(fd, attr, buf, (size_t)needed);
        if (got < 0) {
            int code = errno;
            free(buf);
            if (code == ERANGE) continue;
            return os_failed(arena, "fd-getxattr", ref.path, code, ref.observed, ref.position_known);
        }
        Atom *res = atom_expr2(arena, atom_symbol(arena, "fs:xattr-value"),
                               atom_string_n(arena, buf, (size_t)got));
        free(buf);
        return res;
    }
    return os_failed(arena, "fd-getxattr", ref.path, ERANGE, ref.observed, ref.position_known);
#else
    (void)attr;
    return os_failed(arena, "fd-getxattr", ref.path, ENOTSUP, ref.observed, ref.position_known);
#endif
}

static Atom *fs_fd_setxattr_op(CettaLibraryContext *ctx, Arena *arena,
                               Atom **args, uint32_t nargs) {
    if (nargs != 3u || !args[0] || !args[1] || !args[2])
        return failed(arena, "fs:invalid-argument", "fd-setxattr", "", 0, 0u, true,
                      "expected (fs:fd-setxattr owner attribute-name value)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], true, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "fd-setxattr", "", 0, 0u, false,
                      "expected a live file, stream, or directory owner");
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "fd-setxattr", ref.path, EBADF, ref.observed, false);
    const char *attr = path_arg(atom_prime_held_payload(args[1]));
    if (!attr)
        return failed(arena, "fs:invalid-argument", "fd-setxattr", ref.path, 0,
                      ref.observed, ref.position_known, "expected a NUL-free attribute name");
    const char *val = NULL;
    size_t val_len = 0u;
    uint8_t *owned_val = NULL;
    int berr = 0;
    if (!fs_glob_bytes_arg(args[2], &val, &val_len, &owned_val, &berr)) {
        if (berr)
            return os_failed(arena, "fd-setxattr", ref.path, berr, ref.observed, ref.position_known);
        return failed(arena, "fs:invalid-argument", "fd-setxattr", ref.path, 0,
                      ref.observed, ref.position_known,
                      "expected a raw byte string or dense rank-1 U8 byte tensor value");
    }
#ifdef CETTA_FS_HAS_XATTR
    int status = fsetxattr(ref.fd, attr, val ? val : "", val_len, 0);
    int code = errno;
    free(owned_val);
    if (status < 0)
        return os_failed(arena, "fd-setxattr", ref.path, code, ref.observed, ref.position_known);
    return atom_symbol(arena, "fs:xattr-set");
#else
    free(owned_val);
    (void)attr;
    return os_failed(arena, "fd-setxattr", ref.path, ENOTSUP, ref.observed, ref.position_known);
#endif
}

static Atom *fs_fd_removexattr_op(CettaLibraryContext *ctx, Arena *arena,
                                  Atom **args, uint32_t nargs) {
    if (nargs != 2u || !args[0] || !args[1])
        return failed(arena, "fs:invalid-argument", "fd-removexattr", "", 0, 0u, true,
                      "expected (fs:fd-removexattr owner attribute-name)");
    FsFdRef ref;
    FsFdRefStatus st = fs_resolve_fd_ref(ctx, args[0], true, true, &ref);
    if (st == FS_FD_REF_NONE)
        return failed(arena, "fs:invalid-handle", "fd-removexattr", "", 0, 0u, false,
                      "expected a live file, stream, or directory owner");
    if (st == FS_FD_REF_CLOSED_FD)
        return os_failed(arena, "fd-removexattr", ref.path, EBADF, ref.observed, false);
    const char *attr = path_arg(atom_prime_held_payload(args[1]));
    if (!attr)
        return failed(arena, "fs:invalid-argument", "fd-removexattr", ref.path, 0,
                      ref.observed, ref.position_known, "expected a NUL-free attribute name");
#ifdef CETTA_FS_HAS_XATTR
    if (fremovexattr(ref.fd, attr) < 0)
        return os_failed(arena, "fd-removexattr", ref.path, errno, ref.observed, ref.position_known);
    return atom_symbol(arena, "fs:xattr-removed");
#else
    (void)attr;
    return os_failed(arena, "fd-removexattr", ref.path, ENOTSUP, ref.observed, ref.position_known);
#endif
}

/* ── Whole files ── */

static void file_fault(char *error, size_t error_size, const char *what) {
    if (error && error_size > 0u)
        snprintf(error, error_size, "cannot %s file: %s", what, strerror(errno));
}

/* Files share these locks by their identity. */
#define FILE_STEPS 32u
static pthread_rwlock_t file_steps[FILE_STEPS] = {
    [0 ... FILE_STEPS - 1u] = PTHREAD_RWLOCK_INITIALIZER
};

pthread_rwlock_t *cetta_fs_step_begin(int fd, bool write) {
    struct stat info;
    if (!cetta_outside_operation_active() || fstat(fd, &info) < 0 ||
        !S_ISREG(info.st_mode))
        return NULL;
    pthread_rwlock_t *step = &file_steps[
        ((uint64_t)info.st_ino ^ (uint64_t)info.st_dev) % FILE_STEPS];
    if ((write ? pthread_rwlock_wrlock(step) : pthread_rwlock_rdlock(step)) != 0)
        return NULL;
    return step;
}

void cetta_fs_step_end(pthread_rwlock_t *step) {
    int saved = errno;
    if (step) (void)pthread_rwlock_unlock(step);
    errno = saved;
}

char *cetta_fs_read_file(const char *path, size_t *len, char *error, size_t error_size) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        file_fault(error, error_size, "open");
        return NULL;
    }
    pthread_rwlock_t *step = cetta_fs_step_begin(fileno(fp), false);
    size_t used = 0u, cap = 4096u;
    char *bytes = malloc(cap);
    while (bytes) {
        if (cap - used < 4096u + 1u) {
            char *more = cap <= SIZE_MAX / 2u ? realloc(bytes, cap * 2u) : NULL;
            if (!more) { free(bytes); bytes = NULL; break; }
            bytes = more;
            cap *= 2u;
        }
        size_t got = fread(bytes + used, 1u, cap - used - 1u, fp);
        used += got;
        if (got == 0u) break;
    }
    cetta_fs_step_end(step);
    if (!bytes || ferror(fp)) {
        if (!bytes) errno = ENOMEM;
        file_fault(error, error_size, "read");
        free(bytes);
        fclose(fp);
        return NULL;
    }
    fclose(fp);
    bytes[used] = '\0';
    if (len) *len = used;
    return bytes;
}

/* The standard stream a device path names, or NULL.  Opening such a path
 * anew would truncate a redirected regular file under the program's own
 * output, so its text goes through the stream, in order with what the
 * program has printed. */
static FILE *standard_stream(const char *path) {
    if (strcmp(path, "/dev/stdout") == 0 || strcmp(path, "/dev/fd/1") == 0 ||
        strcmp(path, "/proc/self/fd/1") == 0)
        return stdout;
    if (strcmp(path, "/dev/stderr") == 0 || strcmp(path, "/dev/fd/2") == 0 ||
        strcmp(path, "/proc/self/fd/2") == 0)
        return stderr;
    return NULL;
}

bool cetta_fs_write_file(const char *path, const char *text, size_t len, bool append,
                         char *error, size_t error_size) {
    FILE *stream = standard_stream(path);
    if (stream) {
        if ((len > 0u && fwrite(text, 1u, len, stream) != len) || fflush(stream) != 0) {
            file_fault(error, error_size, "write");
            return false;
        }
        return true;
    }
    int fd = cetta_fs_open_owned(path, O_WRONLY | O_CREAT | (append ? O_APPEND : 0), 0666);
    if (fd < 0) {
        file_fault(error, error_size, "open");
        return false;
    }
    pthread_rwlock_t *step = cetta_fs_step_begin(fd, true);
    struct stat info;
    bool written = append || fstat(fd, &info) < 0 || !S_ISREG(info.st_mode) ||
                   ftruncate(fd, 0) == 0;
    written = written && stream_write_raw_all(fd, (const uint8_t *)text, len,
                                              NULL, NULL, NULL);
    cetta_fs_step_end(step);
    if (!written) {
        file_fault(error, error_size, "write");
        (void)close(fd);
        return false;
    }
    if (close(fd) != 0) {
        file_fault(error, error_size, "close");
        return false;
    }
    return true;
}

bool cetta_fs_make_directories(const char *path, mode_t mode) {
    size_t n = strlen(path);
    char *partial = n ? malloc(n + 1u) : NULL;
    if (!partial) return false;
    memcpy(partial, path, n + 1u);
    bool made = true;
    for (char *p = partial + 1; made && *p; p++) {
        if (*p != '/') continue;
        *p = '\0';
        made = mkdir(partial, mode) == 0 || errno == EEXIST;
        *p = '/';
    }
    made = made && (mkdir(partial, mode) == 0 || errno == EEXIST);
    free(partial);
    return made;
}

bool cetta_fs_exists(const char *path) {
    struct stat info;
    return stat(path, &info) == 0;
}

bool cetta_fs_call(CettaLibraryContext *ctx, Arena *arena, Atom *head,
                   Atom **args, uint32_t nargs, CettaCallOutcome *out) {
    if (!head || head->kind != ATOM_SYMBOL) return false;
    SymbolId op = atom_symbol_current_id(head);
    const char *name = op == g_builtin_syms.lib_fs_metadata ? "metadata" :
        op == g_builtin_syms.lib_fs_rename ? "rename" :
        op == g_builtin_syms.lib_fs_walk_open ? "walk-open" :
        op == g_builtin_syms.lib_fs_walk_current ? "walk-current" :
        op == g_builtin_syms.lib_fs_walk_step ? "walk-step" :
        op == g_builtin_syms.lib_fs_walk_metadata ? "walk-metadata" :
        op == g_builtin_syms.lib_fs_open_directory ? "open-directory" :
        op == g_builtin_syms.lib_fs_next_entry ? "next-entry" :
        op == g_builtin_syms.lib_fs_open_read ? "open-read" :
        op == g_builtin_syms.lib_fs_read_chunk ? "read-chunk" :
        op == g_builtin_syms.lib_fs_read_until ? "read-until" :
        op == g_builtin_syms.lib_fs_seek ? "seek" :
        op == g_builtin_syms.lib_fs_open_write ? "open-write" :
        op == g_builtin_syms.lib_fs_write_all ? "write-all" :
        op == g_builtin_syms.lib_fs_sync ? "sync" :
        op == g_builtin_syms.lib_fs_lock ? "lock" :
        op == g_builtin_syms.lib_fs_unlock ? "unlock" :
        op == g_builtin_syms.lib_fs_make_directories ? "make-directories" :
        op == g_builtin_syms.lib_fs_resolve_path ? "resolve-path" :
        op == g_builtin_syms.lib_fs_set_mode ? "set-mode" :
        op == g_builtin_syms.lib_fs_remove ? "remove" :
        op == g_builtin_syms.lib_fs_access ? "access" :
        op == g_builtin_syms.lib_fs_close ? "close" :
        op == g_builtin_syms.lib_fs_stat ? "stat" :
        op == g_builtin_syms.lib_fs_make_directory ? "make-directory" :
        op == g_builtin_syms.lib_fs_remove_directory ? "remove-directory" : NULL;
    if (!name) {
        bool abi = atom_is_symbol(head, "__cetta_lib_fs_landlock_abi");
        bool apply = atom_is_symbol(head, "__cetta_lib_fs_landlock_apply");
        bool glob_op = atom_is_symbol(head, "__cetta_lib_fs_glob");
        bool os_encode_op = atom_is_symbol(head, "__cetta_lib_fs_os_encode");
        bool os_decode_op = atom_is_symbol(head, "__cetta_lib_fs_os_decode");
        bool make_dir_op = atom_is_symbol(head, "__cetta_lib_fs_make_directory");
        bool stream_info_op = atom_is_symbol(head, "__cetta_lib_fs_stream_info");
        bool open_dir_at_op = atom_is_symbol(head, "__cetta_lib_fs_open_directory_at");
        bool make_dir_at_op = atom_is_symbol(head, "__cetta_lib_fs_make_directory_at");
        bool open_at_op = atom_is_symbol(head, "__cetta_lib_fs_open_at");
        bool fd_stat_op = atom_is_symbol(head, "__cetta_lib_fs_fd_stat");
        bool stat_at_op = atom_is_symbol(head, "__cetta_lib_fs_stat_at");
        bool rename_at_op = atom_is_symbol(head, "__cetta_lib_fs_rename_at");
        bool remove_at_op = atom_is_symbol(head, "__cetta_lib_fs_remove_at");
        bool remove_dir_at_op = atom_is_symbol(head, "__cetta_lib_fs_remove_directory_at");
        bool remove_tree_op = atom_is_symbol(head, "__cetta_lib_fs_remove_tree");
        bool truncate_op = atom_is_symbol(head, "__cetta_lib_fs_truncate");
        bool set_owner_op = atom_is_symbol(head, "__cetta_lib_fs_set_owner");
        bool fd_getxattr_op = atom_is_symbol(head, "__cetta_lib_fs_fd_getxattr");
        bool fd_setxattr_op = atom_is_symbol(head, "__cetta_lib_fs_fd_setxattr");
        bool fd_removexattr_op = atom_is_symbol(head, "__cetta_lib_fs_fd_removexattr");
        bool open_stream_op = atom_is_symbol(head, "__cetta_lib_fs_open_stream");
        bool flush_op = atom_is_symbol(head, "__cetta_lib_fs_flush");
        bool tell_op = atom_is_symbol(head, "__cetta_lib_fs_tell");
        bool open_temp_file_op = atom_is_symbol(head, "__cetta_lib_fs_open_temp_file");
        bool fd_number_op = atom_is_symbol(head, "__cetta_lib_fs_fd_number");
        bool read_link_op = atom_is_symbol(head, "__cetta_lib_fs_read_link");
        bool fd_copy_acl_op = atom_is_symbol(head, "__cetta_lib_fs_fd_copy_acl");
        if (!abi && !apply && !glob_op && !os_encode_op && !os_decode_op &&
            !make_dir_op && !stream_info_op && !open_dir_at_op && !make_dir_at_op &&
            !open_at_op && !fd_stat_op && !stat_at_op && !rename_at_op &&
            !remove_at_op && !remove_dir_at_op && !remove_tree_op &&
            !truncate_op && !set_owner_op &&
            !fd_getxattr_op && !fd_setxattr_op && !fd_removexattr_op &&
            !open_stream_op && !flush_op && !tell_op &&
            !open_temp_file_op && !fd_number_op && !read_link_op && !fd_copy_acl_op) return false;
        if (eval_native_interrupted()) {
            *out = cetta_call_interrupted();
            return true;
        }
        Atom *result = glob_op ? fs_glob(arena, args, nargs) :
            os_encode_op ? fs_os_encode_op(arena, args, nargs) :
            os_decode_op ? fs_os_decode_op(arena, args, nargs) :
            make_dir_op ? fs_make_directory_op(arena, args, nargs) :
            stream_info_op ? fs_stream_info_op(ctx, arena, args, nargs) :
            open_dir_at_op ? fs_open_directory_at_op(ctx, arena, args, nargs) :
            make_dir_at_op ? fs_make_directory_at_op(ctx, arena, args, nargs) :
            open_at_op ? fs_open_at_op(ctx, arena, args, nargs) :
            fd_stat_op ? fs_fd_stat_op(ctx, arena, args, nargs) :
            stat_at_op ? fs_stat_at_op(ctx, arena, args, nargs) :
            rename_at_op ? fs_rename_at_op(ctx, arena, args, nargs) :
            remove_at_op ? fs_remove_at_op(ctx, arena, args, nargs) :
            remove_dir_at_op ? fs_remove_directory_at_op(ctx, arena, args, nargs) :
            remove_tree_op ? fs_remove_tree_op(ctx, arena, args, nargs) :
            truncate_op ? fs_truncate_op(ctx, arena, args, nargs) :
            set_owner_op ? fs_set_owner_op(ctx, arena, args, nargs) :
            fd_getxattr_op ? fs_fd_getxattr_op(ctx, arena, args, nargs) :
            fd_setxattr_op ? fs_fd_setxattr_op(ctx, arena, args, nargs) :
            fd_removexattr_op ? fs_fd_removexattr_op(ctx, arena, args, nargs) :
            open_stream_op ? fs_open_stream_op(ctx, arena, args, nargs) :
            flush_op ? fs_flush_op(ctx, arena, args, nargs) :
            tell_op ? fs_tell_op(ctx, arena, args, nargs) :
            open_temp_file_op ? fs_open_temp_file_op(ctx, arena, args, nargs) :
            fd_number_op ? fs_fd_number_op(ctx, arena, args, nargs) :
            read_link_op ? fs_read_link_op(arena, args, nargs) :
            fd_copy_acl_op ? fs_fd_copy_acl_op(ctx, arena, args, nargs) :
            abi && nargs == 1u ? landlock_abi(arena) :
            apply && nargs == 2u ? landlock_apply(arena, args[0], args[1]) :
            os_failed(arena, "landlock-arguments", "", EINVAL, 0, true);
        *out = result ? cetta_call_completed_value(result) : cetta_call_interrupted();
        return true;
    }
    if (eval_native_interrupted()) { *out = cetta_call_interrupted(); return true; }
    Atom *value;
    uint32_t arity = op == g_builtin_syms.lib_fs_open_write ||
        op == g_builtin_syms.lib_fs_seek ? 3u :
        op == g_builtin_syms.lib_fs_metadata || op == g_builtin_syms.lib_fs_rename ||
        op == g_builtin_syms.lib_fs_stat ||
        op == g_builtin_syms.lib_fs_make_directory ||
        op == g_builtin_syms.lib_fs_read_chunk || op == g_builtin_syms.lib_fs_walk_step ||
        op == g_builtin_syms.lib_fs_walk_metadata || op == g_builtin_syms.lib_fs_write_all ||
        op == g_builtin_syms.lib_fs_lock || op == g_builtin_syms.lib_fs_make_directories ||
        op == g_builtin_syms.lib_fs_resolve_path ||
        op == g_builtin_syms.lib_fs_set_mode || op == g_builtin_syms.lib_fs_access ? 2u : 1u;
    if (op == g_builtin_syms.lib_fs_open_read && nargs == 2u) arity = 2u;
    if (op == g_builtin_syms.lib_fs_read_chunk && nargs == 3u) arity = 3u;
    if (op == g_builtin_syms.lib_fs_read_until) arity = 3u;
    if (op == g_builtin_syms.lib_fs_make_directories && nargs == 4u) arity = 4u;
    const char *path = nargs ? path_arg(args[0]) : NULL;
    uint64_t observed = 0u;
    bool position_known = true;
    if (nargs != arity) goto argument;
    if (op == g_builtin_syms.lib_fs_rename) {
        const char *target = path_arg(args[1]);
        if (!path || !target) goto argument;
        value = rename(path, target) == 0 ? atom_unit(arena)
            : os_failed(arena, name, path, errno, 0u, true);
        goto completed;
    }
    if (op == g_builtin_syms.lib_fs_remove || op == g_builtin_syms.lib_fs_remove_directory) {
        if (!path) goto argument;
        int status = op == g_builtin_syms.lib_fs_remove ? unlink(path) : rmdir(path);
        value = status == 0 ? atom_unit(arena) : os_failed(arena, name, path, errno, 0u, true);
        goto completed;
    }
    if (op == g_builtin_syms.lib_fs_make_directory) {
        if (!path || args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_INT ||
            args[1]->ground.ival < 0 || args[1]->ground.ival > 07777) goto argument;
        value = mkdir(path, (mode_t)args[1]->ground.ival) == 0 ? atom_unit(arena)
            : os_failed(arena, name, path, errno, 0u, true);
        goto completed;
    }
    if (op == g_builtin_syms.lib_fs_stat) {
        if (!path) goto argument;
        if (!atom_is_symbol(args[1], "follow") && !atom_is_symbol(args[1], "no-follow"))
            goto argument;
        value = full_stat(arena, path, atom_is_symbol(args[1], "follow"));
        goto completed;
    }
    if (op == g_builtin_syms.lib_fs_access) {
        int permissions;
        if (!path || !access_mode(args[1], &permissions)) goto argument;
        value = access(path, permissions) == 0 ? atom_true(arena) : atom_false(arena);
        goto completed;
    }
    /* os.chmod(path, mode), which follows a symbolic link; an owner's mode is
     * set below, as os.fchmod sets it. */
    if (op == g_builtin_syms.lib_fs_set_mode && path) {
        mode_t mode;
        if (!mode_arg(args[1], &mode)) goto argument;
        int status;
        do status = chmod(path, mode);
        while (status < 0 && errno == EINTR && !eval_native_interrupted());
        value = status < 0 ? os_failed(arena, name, path, errno, 0u, true)
                           : atom_symbol(arena, "fs:mode-set");
        goto completed;
    }
    if (op == g_builtin_syms.lib_fs_resolve_path) {
        ResolveMode mode;
        if (atom_is_symbol(args[1], "strict")) mode = RESOLVE_STRICT;
        else if (atom_is_symbol(args[1], "non-strict")) mode = RESOLVE_NON_STRICT;
        else if (atom_is_symbol(args[1], "keep-cycles")) mode = RESOLVE_KEEP_CYCLES;
        else goto argument;
        if (!path) goto argument;
        value = resolve_path_op(arena, path, mode);
        goto completed;
    }
    if (op == g_builtin_syms.lib_fs_open_write || op == g_builtin_syms.lib_fs_make_directories) {
        int flags = 0;
        mode_t mode;
        bool writer = op == g_builtin_syms.lib_fs_open_write;
        if (!path || (writer && !writer_flags(args[1], &flags)) ||
            !mode_arg(args[writer ? 2 : 1], &mode)) goto argument;
        if (writer) {
            value = open_cursor(ctx, arena, path, writer_kind, flags, mode, false);
        } else {
            bool parents = true;
            bool exist_ok = true;
            if (nargs == 4u) {
                if (args[2]->kind == ATOM_GROUNDED && args[2]->ground.gkind == GV_BOOL)
                    parents = args[2]->ground.bval;
                else if (atom_is_symbol(args[2], "True") || atom_is_symbol(args[2], "true")) parents = true;
                else if (atom_is_symbol(args[2], "False") || atom_is_symbol(args[2], "false")) parents = false;
                else goto argument;
                if (args[3]->kind == ATOM_GROUNDED && args[3]->ground.gkind == GV_BOOL)
                    exist_ok = args[3]->ground.bval;
                else if (atom_is_symbol(args[3], "True") || atom_is_symbol(args[3], "true")) exist_ok = true;
                else if (atom_is_symbol(args[3], "False") || atom_is_symbol(args[3], "false")) exist_ok = false;
                else goto argument;
            }
            value = make_directories_ex(arena, path, mode, parents, exist_ok);
        }
        goto completed;
    }
    if (op == g_builtin_syms.lib_fs_metadata || op == g_builtin_syms.lib_fs_open_read ||
        op == g_builtin_syms.lib_fs_open_directory || op == g_builtin_syms.lib_fs_walk_open) {
        if (!path) goto argument;
        if (op == g_builtin_syms.lib_fs_metadata) {
            if (atom_is_symbol(args[1], "content-sha256")) {
                bool interrupted = false;
                value = hash_file(arena, path, &interrupted);
                if (interrupted || eval_native_interrupted()) { *out = cetta_call_interrupted(); return true; }
                goto completed;
            }
            bool follow;
            MetadataExtra extra;
            if (!link_mode(args[1], &follow, &extra)) goto argument;
            value = metadata(arena, path, follow, extra);
        } else if (op == g_builtin_syms.lib_fs_walk_open) value = open_walk(ctx, arena, path);
        else if (op == g_builtin_syms.lib_fs_open_directory)
            value = open_cursor(ctx, arena, path, directory_kind, O_RDONLY | O_DIRECTORY, 0, false);
        else {
            bool reject_directory = false;
            if (nargs == 2u) {
                if (!atom_is_symbol(args[1], "file")) goto argument;
                reject_directory = true;
            }
            value = open_cursor(ctx, arena, path, file_kind, O_RDONLY, 0, reject_directory);
        }
        goto completed;
    }
    uint64_t id;
    if (op == g_builtin_syms.lib_fs_walk_current || op == g_builtin_syms.lib_fs_walk_step ||
        op == g_builtin_syms.lib_fs_walk_metadata ||
        (op == g_builtin_syms.lib_fs_close && cetta_native_handle_arg(args[0], walk_kind, &id))) {
        FsWalk *walk = cetta_native_handle_get_owned(ctx, walk_kind, args[0]);
        if (!walk || !cetta_native_handle_arg(args[0], walk_kind, &id)) goto handle;
        path = walk->root; observed = walk->observed;
        position_known = !walk->fault || walk->fault_position_known;
        if (op == g_builtin_syms.lib_fs_close) value = close_walk(ctx, arena, walk, id);
        else if (op == g_builtin_syms.lib_fs_walk_step) value = walk_step(arena, walk, args[1]);
        else if (op == g_builtin_syms.lib_fs_walk_metadata) {
            bool follow;
            MetadataExtra extra;
            if (!link_mode(args[1], &follow, &extra)) goto argument;
            value = walk_metadata(arena, walk, follow, extra);
        } else value = walk_current(arena, walk);
        goto completed;
    }
    if (op != g_builtin_syms.lib_fs_next_entry &&
        cetta_native_handle_arg(atom_prime_held_payload(args[0]), stream_kind, &id)) {
        FsStream *stream = cetta_native_handle_get(ctx, stream_kind, id);
        if (!stream || !stream->cell) goto handle;
        path = stream->cell->path ? stream->cell->path : "";
        observed = stream->observed;
        position_known = true;
        if (op == g_builtin_syms.lib_fs_close) {
            value = stream_close_op(ctx, arena, stream, id);
        } else if (op == g_builtin_syms.lib_fs_write_all) {
            const char *raw = NULL;
            size_t len = 0u;
            uint8_t *owned_buf = NULL;
            int berr = 0;
            Atom *payload = atom_prime_held_payload(args[1]);
            if (payload && payload->kind == ATOM_SYMBOL && (raw = atom_name_cstr(payload))) {
                len = strlen(raw);
            } else if (!fs_glob_bytes_arg(args[1], &raw, &len, &owned_buf, &berr)) {
                if (berr) {
                    value = os_failed(arena, name, path, berr, observed, true);
                    goto completed;
                }
                goto argument;
            }
            value = stream_write_op(arena, stream, (const uint8_t *)(raw ? raw : ""), len);
            free(owned_buf);
        } else if (op == g_builtin_syms.lib_fs_sync) {
            int fd = stream->cell->fd;
            if (fd < 0) value = os_failed(arena, name, path, EBADF, observed, false);
            else {
                int status;
                do status = fsync(fd);
                while (status < 0 && errno == EINTR && !eval_native_interrupted());
                value = status < 0
                    ? (errno == EINTR && eval_native_interrupted() ? NULL
                       : os_failed(arena, name, path, errno, observed, true))
                    : atom_symbol(arena, "fs:synced");
            }
        } else if (op == g_builtin_syms.lib_fs_set_mode) {
            mode_t mode;
            if (!mode_arg(atom_prime_held_payload(args[1]), &mode)) goto argument;
            int fd = stream->cell->fd;
            if (fd < 0) value = os_failed(arena, name, path, EBADF, observed, false);
            else {
                int status;
                do status = fchmod(fd, mode);
                while (status < 0 && errno == EINTR && !eval_native_interrupted());
                value = status < 0
                    ? (errno == EINTR && eval_native_interrupted() ? NULL
                       : os_failed(arena, name, path, errno, observed, true))
                    : atom_symbol(arena, "fs:mode-set");
            }
        } else if (op == g_builtin_syms.lib_fs_lock || op == g_builtin_syms.lib_fs_unlock) {
            int operation = LOCK_UN;
            if (op == g_builtin_syms.lib_fs_lock) {
                Atom *lm = atom_prime_held_payload(args[1]);
                bool exclusive = atom_is_symbol(lm, "exclusive") || atom_is_symbol(lm, "exclusive-nowait");
                bool nowait = atom_is_symbol(lm, "exclusive-nowait") || atom_is_symbol(lm, "shared-nowait");
                if (!exclusive && !nowait && !atom_is_symbol(lm, "shared")) goto argument;
                operation = (exclusive ? LOCK_EX : LOCK_SH) | (nowait ? LOCK_NB : 0);
            }
            int fd = stream->cell->fd;
            if (fd < 0) value = os_failed(arena, name, path, EBADF, observed, false);
            else {
                int status = file_lock(stream->cell, operation);
                if (status < 0 && (operation & LOCK_NB) && errno == EWOULDBLOCK)
                    value = atom_symbol(arena, "fs:held");
                else if (status < 0)
                    value = (errno == EINTR && eval_native_interrupted()) ? NULL
                        : os_failed(arena, name, path, errno, observed, true);
                else
                    value = atom_symbol(arena, operation == LOCK_UN ? "fs:unlocked" : "fs:locked");
            }
        } else if (op == g_builtin_syms.lib_fs_seek) {
            int whence;
            if (!seek_whence(atom_prime_held_payload(args[2]), &whence)) goto argument;
            Atom *off_atom = atom_prime_held_payload(args[1]);
            if (off_atom && off_atom->kind == ATOM_GROUNDED && off_atom->ground.gkind == GV_BIGINT) {
                value = os_failed(arena, "seek", path, EOVERFLOW, observed, true);
            } else if (off_atom && off_atom->kind == ATOM_GROUNDED && off_atom->ground.gkind == GV_INT) {
                value = stream_seek_op(arena, stream, off_atom->ground.ival, whence);
            } else goto argument;
        } else {
            Atom *req_atom = atom_prime_held_payload(args[1]);
            if (!req_atom || req_atom->kind != ATOM_GROUNDED ||
                req_atom->ground.gkind != GV_INT || req_atom->ground.ival < 0) goto argument;
            if (nargs == 3u) {
                Atom *off_atom = atom_prime_held_payload(args[2]);
                if (!off_atom || off_atom->kind != ATOM_GROUNDED ||
                    off_atom->ground.gkind != GV_INT || off_atom->ground.ival < 0) goto argument;
                value = stream_read_at_op(arena, stream, req_atom->ground.ival, off_atom->ground.ival);
            } else {
                value = stream_read_op(arena, stream, req_atom->ground.ival);
            }
        }
        goto completed;
    }
    const char *kind = op == g_builtin_syms.lib_fs_next_entry ? directory_kind :
        op == g_builtin_syms.lib_fs_write_all ? writer_kind : file_kind;
    /* Read-write owners support every file reader and writer operation. */
    if (op != g_builtin_syms.lib_fs_next_entry &&
        cetta_native_handle_arg(args[0], read_write_kind, &id))
        kind = read_write_kind;
    /* Closing, seeking, syncing, mode setting and locking take a reader or a writer alike. */
    if ((op == g_builtin_syms.lib_fs_close || op == g_builtin_syms.lib_fs_seek ||
         op == g_builtin_syms.lib_fs_sync || op == g_builtin_syms.lib_fs_set_mode ||
         op == g_builtin_syms.lib_fs_lock || op == g_builtin_syms.lib_fs_unlock) &&
        cetta_native_handle_arg(args[0], writer_kind, &id))
        kind = writer_kind;
    if ((op == g_builtin_syms.lib_fs_close || op == g_builtin_syms.lib_fs_sync) &&
        cetta_native_handle_arg(args[0], directory_kind, &id))
        kind = directory_kind;
    FsCursor *cursor = cetta_native_handle_get_owned(ctx, kind, args[0]);
    if (!cursor || !cetta_native_handle_arg(args[0], kind, &id)) goto handle;
    path = cursor->path;
    observed = cursor->observed;
    position_known = !cursor->fault && !cursor->limit_fault;
    if (op == g_builtin_syms.lib_fs_close) {
        if (cursor->directory) {
            int status = closedir(cursor->directory);
            int code = errno;
            cursor->directory = NULL;
            cursor->fd = -1;
            value = status < 0 ? os_failed(arena, name, cursor->path, code, cursor->observed, true)
                              : atom_symbol(arena, "fs:closed");
        } else if (cursor->cell) {
            int fd = cursor->cell->fd;
            cursor->owns_fd = false;
            cursor->fd = -1;
            if (fd < 0) {
                value = os_failed(arena, name, cursor->path, EBADF, cursor->observed, true);
            } else {
                int status = close(fd);
                int code = errno;
                cursor->cell->fd = -1;
                value = status < 0 ? os_failed(arena, name, cursor->path, code, cursor->observed, true)
                                  : atom_symbol(arena, "fs:closed");
            }
        } else {
            int status = close(cursor->fd);
            int code = errno;
            cursor->fd = -1;
            value = status < 0 ? os_failed(arena, name, cursor->path, code, cursor->observed, true)
                              : atom_symbol(arena, "fs:closed");
        }
        (void)cetta_native_handle_close(ctx, kind, id);
    } else if (op == g_builtin_syms.lib_fs_next_entry) value = next_entry(arena, cursor);
    else if (op == g_builtin_syms.lib_fs_read_until) {
        if (args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_INT ||
            args[1]->ground.ival < 0 || args[1]->ground.ival > 255 ||
            args[2]->kind != ATOM_GROUNDED || args[2]->ground.gkind != GV_INT ||
            args[2]->ground.ival < 1)
            goto argument;
        bool read_interrupted = false;
        value = read_until(arena, cursor, (int)args[1]->ground.ival,
                           args[2]->ground.ival, &read_interrupted);
        if (read_interrupted) {
            *out = cetta_call_interrupted();
            return true;
        }
    } else if (op == g_builtin_syms.lib_fs_write_all) {
        const char *text = NULL;
        size_t len = 0u;
        if (args[1]->kind == ATOM_GROUNDED && args[1]->ground.gkind == GV_STRING) {
            text = args[1]->ground.sval;
            len = atom_string_len(args[1]);
        } else if (args[1]->kind == ATOM_SYMBOL && (text = atom_name_cstr(args[1]))) {
            len = strlen(text);
        }
        if (!text) goto argument;
        value = write_all(arena, cursor, text, len);
    } else if (op == g_builtin_syms.lib_fs_sync) value = sync_cursor(arena, cursor);
    else if (op == g_builtin_syms.lib_fs_set_mode) {
        mode_t mode;
        if (!mode_arg(args[1], &mode)) goto argument;
        value = set_mode_cursor(arena, cursor, mode);
    }
    else if (op == g_builtin_syms.lib_fs_lock) {
        bool exclusive = atom_is_symbol(args[1], "exclusive") || atom_is_symbol(args[1], "exclusive-nowait");
        bool nowait = atom_is_symbol(args[1], "exclusive-nowait") || atom_is_symbol(args[1], "shared-nowait");
        if (!exclusive && !nowait && !atom_is_symbol(args[1], "shared")) goto argument;
        value = lock_cursor(arena, cursor, (exclusive ? LOCK_EX : LOCK_SH) | (nowait ? LOCK_NB : 0));
    } else if (op == g_builtin_syms.lib_fs_unlock) value = lock_cursor(arena, cursor, LOCK_UN);
    else if (op == g_builtin_syms.lib_fs_seek) {
        int whence;
        if (!seek_whence(args[2], &whence)) goto argument;
        if (args[1]->kind == ATOM_GROUNDED && args[1]->ground.gkind == GV_BIGINT) {
            value = cursor->fault
                ? os_failed(arena, "seek", cursor->path, cursor->fault, cursor->observed, false)
                : os_failed(arena, "seek", cursor->path, EOVERFLOW, cursor->observed, true);
        } else if (args[1]->kind == ATOM_GROUNDED && args[1]->ground.gkind == GV_INT) {
            value = seek_cursor(arena, cursor, kind, args[1]->ground.ival, whence);
        } else goto argument;
    } else {
        if (args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_INT ||
            args[1]->ground.ival < 0) goto argument;
        if (nargs == 3u) {
            if (args[2]->kind != ATOM_GROUNDED || args[2]->ground.gkind != GV_INT ||
                args[2]->ground.ival < 0) goto argument;
            value = read_chunk_at(arena, cursor, args[1]->ground.ival, args[2]->ground.ival);
        } else {
            bool read_interrupted = false;
            value = read_chunk(arena, cursor, args[1]->ground.ival, &read_interrupted);
            if (read_interrupted) {
                *out = cetta_call_interrupted();
                return true;
            }
        }
    }
    goto completed;
handle:
    value = failed(arena, "fs:invalid-handle", name, "", 0, 0u, false,
                   "expected a live filesystem owner of the requested kind");
    goto completed;
argument:
    value = failed(arena, "fs:invalid-argument", name, path, 0, observed, position_known,
                   "expected a path, owner, file policy, delimiter byte, nonnegative byte count, signed offset, "
                   "seek whence (set/current/end), text, write flags, access permissions, mode, "
                   "lock mode or follow/no-follow (or -modified, -permissions) policy");
completed:
    *out = value ? cetta_call_completed_value(value) : cetta_call_interrupted();
    return true;
}
