#define _XOPEN_SOURCE 700
#include "internal.h"
#include "text_source.h"
#include "utf8.h"
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <math.h>
#include <pwd.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

static Name piece(Pl *p, Name first, Name end) {
    size_t n = end - first;
    char *text = pl_raw(p->heap, n + 1);
    memcpy(text, first, n);
    text[n] = 0;
    return text;
}

static Name path_text(Pl *p, Term *value) {
    Name text = pl_text_of(p, value, PL_TEXT_LIST, "string");
    if (text && strstr(text, "\xc0\x80")) {
        pl_domain(p, "source_sink", value);
        return NULL;
    }
    return text;
}

static Name join(Pl *p, Name dir, Name file) {
    size_t n = strlen(dir);
    if (*file == '/')
        return file;
    size_t len = n + strlen(file) + 2;
    char *s = pl_raw(p->heap, len);
    snprintf(s, len, "%s%s%s", dir, n && dir[n - 1] == '/' ? "" : "/", file);
    return s;
}

static Name directory(Pl *p, Name file) {
    if (!*file)
        return ".";
    char parent[PATH_MAX];
    if (!cetta_text_path_parent_dir(parent, sizeof(parent), file)) {
        pl_error(p, "representation_error", "max_path_length", NULL);
        return NULL;
    }
    size_t n = strlen(parent);
    while (n > 1 && parent[n - 1] == '/')
        --n;
    return piece(p, parent, parent + n);
}

static Name basename_of(Pl *p, Name file) {
    Name end = file + strlen(file);
    while (end != file && end[-1] == '/')
        --end;
    if (end == file)
        return *file ? "/" : "";
    Name start = end;
    while (start != file && start[-1] != '/')
        --start;
    return piece(p, start, end);
}

static Name extend(Pl *p, Name stem, Name ext) {
    if (*ext == '.')
        ++ext;
    if (!*ext)
        return stem;
    size_t len = strlen(stem) + strlen(ext) + 2;
    char *result = pl_raw(p->heap, len);
    snprintf(result, len, "%s.%s", stem, ext);
    return result;
}

/* The dot before the extension of the file NAME, or NULL. */
static Name extension_dot(Name name) {
    Name slash = strrchr(name, '/');
    return strrchr(slash ? slash + 1 : name, '.');
}
static bool extension(Pl *p, Term *stem, Term *ext, Term *file) {
    if (pl_tag(file) == VARIABLE) {
        Name base = pl_atomic_text(p, stem);
        Name suffix = base ? pl_atomic_text(p, ext) : NULL;
        if (!suffix)
            return false;
        /* A name that has the extension keeps it. A dot at its start only
         * hides the file. */
        Name dot = extension_dot(base);
        bool extended = dot && dot != base && dot[-1] != '/' &&
                        !strcmp(dot + 1, suffix + (*suffix == '.'));
        return unify(p, file, atom(p, extended ? base : extend(p, base, suffix)));
    }
    Name name = pl_atomic_text(p, file);
    if (!name)
        return false;
    Name dot = extension_dot(name), suffix = dot ? dot + 1 : "";
    if (pl_tag(ext) == VARIABLE) {
        if (!unify(p, ext, atom(p, suffix)))
            return false;
    } else {
        Name expected = pl_atomic_text(p, ext);
        if (!expected || strcmp(suffix, expected + (*expected == '.')))
            return false;
    }
    return unify(p, stem, atom(p, dot ? piece(p, name, dot) : name));
}

/* Normalize path components without requiring the final file to exist.
 * Resolving a symlink would change the meaning of a later relative import. */
Name pl_absolute_path(Pl *p, Name base, Name path) {
    if (*path != '/') {
        if (!base || *base != '/') {
            char cwd[PATH_MAX];
            if (!getcwd(cwd, sizeof(cwd))) {
                pl_error(p, "system_error", NULL, NULL);
                return NULL;
            }
            base = join(p, cwd, base ? base : ".");
        }
        path = join(p, base, path);
    }
    char *s = pl_raw(p->heap, strlen(path) + 2);
    size_t n = 1;
    s[0] = '/';
    while (*path) {
        while (*path == '/')
            ++path;
        size_t count = strcspn(path, "/");
        if (count == 2 && !memcmp(path, "..", 2)) {
            while (n > 1 && s[n - 1] != '/')
                --n;
            if (n > 1)
                --n;
        } else if (count && (count != 1 || *path != '.')) {
            if (n > 1)
                s[n++] = '/';
            memcpy(s + n, path, count);
            n += count;
        }
        path += count;
    }
    s[n] = 0;
    return s;
}

static bool access_mode(Pl *p, Term *t, int *mode) {
    if (!is_atom(t))
        return pl_type(p, "atom", t);
    if (has(t, "read", 0))
        *mode = R_OK;
    else if (has(t, "write", 0) || has(t, "append", 0))
        *mode = W_OK;
    else if (has(t, "execute", 0))
        *mode = X_OK;
    else if (has(t, "exist", 0))
        *mode = F_OK;
    else if (has(t, "none", 0))
        *mode = -1;
    else
        return pl_domain(p, "io_mode", t);
    return true;
}

static bool file_test(Name path, bool dir) {
    struct stat s;
    return !stat(path, &s) && (dir ? S_ISDIR(s.st_mode) : S_ISREG(s.st_mode));
}
/* A file that does not exist can be written where its directory can. */
static bool accessible(Pl *p, Name path, int mode) {
    if (mode < 0 || !access(path, mode))
        return true;
    if (mode != W_OK || errno != ENOENT)
        return false;
    Name dir = directory(p, path);
    return dir && !access(dir, W_OK);
}

/* Text from the system, whose bytes need not be UTF-8. */
static Term *system_atom(Pl *p, const char *bytes) {
    size_t n = strlen(bytes);
    uint32_t c, width;
    size_t i = 0;
    while (i < n && cetta_utf8_decode_one((const uint8_t *)bytes, n, i, &c, &width))
        i += width;
    if (i == n)
        return atom(p, bytes);
    char *text = pl_raw(p->heap, 2 * n + 1), *at = text;
    for (const unsigned char *b = (const unsigned char *)bytes; *b; b++) {
        if (*b >= 0x80)
            *at++ = (char)(0xc0 | *b >> 6);
        *at++ = (char)(*b < 0x80 ? *b : 0x80 | (*b & 0x3f));
    }
    *at = 0;
    return atom(p, text);
}
/* Report errno for an operation on a file, with the system's own words. */
static bool refused(Pl *p, Name operation, Name type, Term *file) {
    int why = errno;
    switch (why) {
    case EACCES:
    case EPERM:
    case EROFS:
    case EBUSY:
    case EISDIR:
    case ENOTEMPTY:
    case ETXTBSY: pl_permission(p, operation, type, file); break;
    case EMFILE:
    case ENFILE: pl_error(p, "resource_error", "max_files", NULL); break;
    case EINVAL:
        if (!type) {
            pl_error(p, "system_error", NULL, NULL);
            break;
        }
        /* fall through */
    default: pl_error(p, "existence_error", type, file);
    }
    Term *context = arg(p->error, 1);
    if (has(context, "context", 2))
        unify(p, arg(context, 1), atom(p, strerror(why)));
    return false;
}

/* Files and directories made for temporary use go when the session ends. */
typedef struct PlTemporary {
    struct PlTemporary *next;
    char name[];
} Temporary;
void pl_free_temporary(Pl *p) {
    for (Temporary *t = p->temporary, *next; t; t = next) {
        next = t->next;
        remove(t->name);
        free(t);
    }
    p->temporary = NULL;
}
static Name temporary(Pl *p, Name base, Name ending) {
    Name dir = pl_temporary_directory(p);
    size_t len = strlen(dir) + strlen(base) + strlen(ending) + 64;
    Temporary *t = malloc(sizeof(*t) + len);
    if (!t)
        pl_exhausted();
    int n = snprintf(t->name, len, "%s/cetta_", dir);
    for (Name c = base; *c; c++)
        t->name[n++] = *c == '/' ? '_' : *c;
    snprintf(t->name + n, len - (size_t)n, "%s%d_%u%s", *base ? "_" : "", (int)getpid(),
             ++p->temporaries, ending);
    t->next = p->temporary;
    p->temporary = t;
    return t->name;
}
static bool temporary_file(Pl *p, Term *extension, Term *out) {
    Name ext = path_text(p, extension);
    if (!ext)
        return false;
    Name file = temporary(p, "", !*ext || *ext == '.' ? ext : extend(p, "", ext));
    int fd = open(file, O_CREAT | O_EXCL | O_WRONLY | O_CLOEXEC, 0600);
    if (fd < 0)
        return refused(p, "create", "file", atom(p, file));
    close(fd);
    return unify(p, out, atom(p, file));
}
/* absolute_path(Directory, Path, Absolute): what Path means in Directory. A
 * final slash stays, and a path with a scheme (x://y) is absolute. */
static bool absolute_path(Pl *p, Term *base, Term *path, Term *out) {
    Name dir = path_text(p, base), name = dir ? path_text(p, path) : NULL;
    if (!name)
        return false;
    size_t n = strlen(name), scheme = strcspn(name, ":/");
    if (scheme > 1 && !strncmp(name + scheme, "://", 3))
        return unify(p, out, atom(p, name));
    Name full = pl_absolute_path(p, dir, name);
    if (full && full[1] && (!n || name[n - 1] == '/'))
        full = join(p, full, "");
    return full && unify(p, out, atom(p, full));
}
static bool link_to(Pl *p, Term *old, Term *new, bool symbolic) {
    Name from = path_text(p, old), to = from ? path_text(p, new) : NULL;
    if (!to)
        return false;
    if (!(symbolic ? symlink(from, to) : link(from, to)))
        return true;
    return errno == EEXIST ? pl_permission(p, "create", "file", new)
                           : refused(p, "create", "file", symbolic ? new : old);
}
/* A time to give a file: seconds, now, or another atom to leave it. */
static bool file_time(Pl *p, Term *x, struct timespec *time) {
    if (is_atom(x)) {
        *time = (struct timespec){0, strcmp(pl_name(x), "now") ? UTIME_OMIT : UTIME_NOW};
        return true;
    }
    Term *value = variable(p);
    if (!pl_compute(p, value, unary(p, "float", x)))
        return false;
    double s = pl_f64(deref(value)), whole = floor(s);
    if (!(fabs(s) < 1e18))
        return pl_domain(p, "time_stamp", x);
    *time = (struct timespec){(time_t)whole, (long)((s - whole) * 1e9)};
    return true;
}
static Term *seconds(Pl *p, struct timespec time) {
    return real(p, (double)time.tv_sec + (double)time.tv_nsec * 1e-9);
}
/* What library(filesex) asks about a file, and changes in it. */
static bool file_service(Pl *p, Term *call, bool *found) {
    bool get_mode = has(call, "file_mode", 2), set_mode = has(call, "set_file_mode", 2);
    bool get_times = has(call, "file_times", 4), set_times = has(call, "set_file_times", 3);
    bool resolve = has(call, "real_path", 2);
    if (!(*found = get_mode || set_mode || get_times || set_times || resolve))
        return false;
    Term *x = arg(call, 0), *y = arg(call, 1);
    Name path = path_text(p, x);
    if (!path)
        return false;
    if (resolve) {
        char full[PATH_MAX];
        return realpath(path, full) ? unify(p, y, system_atom(p, full))
                                    : refused(p, "access", "file", x);
    }
    if (set_mode)
        return !chmod(path, (mode_t)pl_i64(y)) || refused(p, "change", "file", x);
    struct timespec times[2];
    if (set_times)
        return file_time(p, y, &times[0]) && file_time(p, arg(call, 2), &times[1]) &&
               (!utimensat(AT_FDCWD, path, times, 0) || refused(p, "change", "file", x));
    struct stat s;
    if (stat(path, &s))
        return refused(p, "access", "file", x);
    if (get_mode)
        return unify(p, y, integer(p, s.st_mode & 07777));
    return unify(p, y, seconds(p, s.st_atim)) && unify(p, arg(call, 2), seconds(p, s.st_mtim)) &&
           unify(p, arg(call, 3), seconds(p, s.st_ctim));
}
/* What library code asks of the file system. */
bool pl_path_service(Pl *p, Term *call, bool *found) {
    bool done = file_service(p, call, found);
    if (*found)
        return done;
    *found = true;
    if (has(call, "link_file", 3))
        return link_to(p, arg(call, 0), arg(call, 1), has(arg(call, 2), "symbolic", 0));
    if (has(call, "temporary_file", 2))
        return temporary_file(p, arg(call, 0), arg(call, 1));
    if (has(call, "absolute_path", 3))
        return absolute_path(p, arg(call, 0), arg(call, 1), arg(call, 2));
    if (has(call, "library_directory", 1))
        return p->library_root && unify(p, arg(call, 0), atom(p, p->library_root));
    if (has(call, "home_directory", 2)) {
        const struct passwd *entry = getpwnam(pl_name(arg(call, 0)));
        return entry && unify(p, arg(call, 1), system_atom(p, entry->pw_dir));
    }
    if (has(call, "change_directory", 1)) {
        Name path = path_text(p, arg(call, 0));
        return path && (!*path || !chdir(path) || refused(p, "chdir", "directory", arg(call, 0)));
    }
    *found = false;
    return false;
}

static bool files_in(Pl *p, Term *dir, Name path, Term *out) {
    DIR *d = opendir(path);
    if (!d) {
        struct stat s;
        bool other = errno == ENOTDIR && !stat(path, &s);
        errno = other ? ENOTDIR : errno;
        return refused(p, "read", other ? "directory" : "file", dir);
    }
    Term *list = nil(p);
    for (struct dirent *e; (e = readdir(d));)
        list = cons(p, system_atom(p, e->d_name), list);
    closedir(d);
    return unify(p, out, list);
}
/* The text of a symbolic link, and the file it finally leads to. */
static bool link_of(Pl *p, Name path, Term *out, Term *target) {
    char text[PATH_MAX], found[PATH_MAX];
    ssize_t n = readlink(path, text, sizeof(text) - 1);
    if (n < 0)
        return false;
    text[n] = 0;
    Name dir = realpath(path, found) ? NULL : directory(p, path);
    return unify(p, out, system_atom(p, text)) &&
           unify(p, target, system_atom(p, dir ? join(p, dir, text) : found));
}
static bool wait_for(Pl *p, Term *seconds) {
    if (!pl_number(pl_tag(seconds)))
        return pl_type(p, "float", seconds);
    Term *value = variable(p);
    if (!pl_compute(p, value, unary(p, "float", seconds)))
        return false;
    double s = pl_f64(deref(value));
    struct timespec left = {(time_t)s, (long)((s - (double)(time_t)s) * 1e9)};
    while (s > 0 && nanosleep(&left, &left) && errno == EINTR)
        ;
    return true;
}
static bool environment(Pl *p, Term *call, Term *x) {
    bool set = has(call, "setenv", 2);
    Name name = pl_text_of(p, x, PL_TEXT_LIST | PL_TEXT_NUMBER, "string");
    Name value = !name ? NULL
                 : set ? pl_text_of(p, arg(call, 1), PL_TEXT_LIST | PL_TEXT_NUMBER, "string")
                       : name;
    if (!value)
        return false;
    if (has(call, "getenv", 2))
        return (value = getenv(name)) && unify(p, arg(call, 1), system_atom(p, value));
    return !(set ? setenv(name, value, 1) : unsetenv(name)) || refused(p, NULL, NULL, NULL);
}
static bool one_file(Name path, Name other) {
    struct stat a, b;
    return !strcmp(path, other) ||
           (!stat(path, &a) && !stat(other, &b) && a.st_dev == b.st_dev && a.st_ino == b.st_ino);
}
/* Operations on files that change them or look at more than their names. */
static bool file_system(Pl *p, Term *call, Term *x, bool *found) {
    *found = true;
    if (has(call, "sleep", 1))
        return wait_for(p, x);
    if (has(call, "getenv", 2) || has(call, "setenv", 2) || has(call, "unsetenv", 1))
        return environment(p, call, x);
    bool directory = has(call, "tmp_directory", 2);
    if (directory || has(call, "tmp_file", 2)) {
        Name base = pl_text_of(p, x, PL_TEXT_LIST | PL_TEXT_NUMBER, "string");
        if (!base)
            return false;
        Name name = temporary(p, base, "");
        if (directory && mkdir(name, 0700))
            return refused(p, "create", "directory", atom(p, name));
        return unify(p, arg(call, 1), atom(p, name));
    }
    bool rename_it = has(call, "rename_file", 2), read_it = has(call, "directory_files", 2);
    bool two = rename_it || has(call, "same_file", 2);
    bool size = has(call, "size_file", 2);
    if (!two && !size && !read_it && !has(call, "time_file", 2) && !has(call, "read_link", 3) &&
        !has(call, "delete_file", 1) && !has(call, "delete_directory", 1) &&
        !has(call, "make_directory", 1)) {
        *found = false;
        return false;
    }
    Name path = path_text(p, x), other = path && two ? path_text(p, arg(call, 1)) : NULL;
    if (!path || (two && !other))
        return false;
    if (two) {
        bool same = one_file(path, other);
        if (!rename_it)
            return same;
        if (same)
            return pl_permission(p, "rename", "file", x);
        return !rename(path, other) || refused(p, "rename", "file", x);
    }
    if (read_it)
        return files_in(p, x, path, arg(call, 1));
    if (has(call, "read_link", 3))
        return link_of(p, path, arg(call, 1), arg(call, 2));
    if (pl_arity(call) == 2) {
        struct stat s;
        if (stat(path, &s))
            return refused(p, size ? "size" : "time", "file", x);
        return unify(p, arg(call, 1), size ? integer(p, s.st_size) : seconds(p, s.st_mtim));
    }
    if (has(call, "make_directory", 1))
        return !mkdir(path, 0777) || refused(p, "create", "directory", x);
    if (has(call, "delete_directory", 1))
        return !rmdir(path) || refused(p, "delete", "directory", x);
    return !remove(path) || refused(p, "delete", "file", x);
}

/* Divide a path at a slash into a directory and a file, one of which can be
 * given. */
static bool divided(Pl *p, Term *dir, Term *file, Term *whole) {
    Name path = path_text(p, whole);
    if (!path)
        return false;
    size_t n = strlen(path);
    if (pl_tag(dir) != VARIABLE) {
        Name start = path_text(p, dir);
        if (!start)
            return false;
        size_t len = strlen(start);
        if (!len || !strcmp(start, "."))
            return *path != '/' && unify(p, file, atom(p, path));
        if (strncmp(path, start, len) || (start[len - 1] != '/' && path[len] != '/'))
            return false;
        return unify(p, file, atom(p, path + len + (start[len - 1] != '/')));
    }
    if (pl_tag(file) != VARIABLE) {
        Name end = path_text(p, file);
        size_t len = end ? strlen(end) : 0;
        if (!end || len > n || strcmp(path + n - len, end))
            return false;
        size_t left = n - len;
        if (len && left && *end != '/' && path[left - 1] != '/')
            return false;
        if (left > 1 && *end != '/' && path[left - 1] == '/')
            --left;
        return unify(p, dir, atom(p, piece(p, path, path + left)));
    }
    Name parent = directory(p, path);
    return parent && unify(p, dir, atom(p, parent)) && unify(p, file, atom(p, basename_of(p, path)));
}
bool pl_path_builtin(Pl *p, Term *call, bool *found) {
    Term *x = arg(call, 0);
    bool done = file_system(p, call, x, found);
    if (*found)
        return done;
    *found = true;
    if (pl_arity(call) == 1) {
        Name path = path_text(p, x);
        if (!path)
            return false;
        if (has(call, "is_absolute_file_name", 1))
            return *path == '/';
        return file_test(path, has(call, "exists_directory", 1));
    }
    Term *y = arg(call, 1);
    if (has(call, "file_name_extension", 3))
        return extension(p, x, y, arg(call, 2));
    if (has(call, "directory_file_path", 3)) {
        Term *z = arg(call, 2);
        if (pl_tag(x) == VARIABLE || pl_tag(y) == VARIABLE)
            return divided(p, x, y, z);
        Name dir = path_text(p, x);
        Name name = dir ? path_text(p, y) : NULL;
        bool here = name && (!*dir || (*dir == '.' && !dir[1]));
        return name && unify(p, z, here || *name == '/' ? atom(p, name)
                                                        : atom(p, join(p, dir, name)));
    }
    if (has(call, "access_file", 2)) {
        Name path = path_text(p, x);
        int mode = 0;
        return path && access_mode(p, y, &mode) && accessible(p, path, mode);
    }
    Name path = pl_atomic_text(p, x);
    if (!path)
        return false;
    Name result = has(call, "file_directory_name", 2) ? directory(p, path) : basename_of(p, path);
    return result && unify(p, y, atom(p, result));
}
