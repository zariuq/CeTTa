#define _XOPEN_SOURCE 700
#include "activation.h"
#include "streams.h"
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

/* The built-ins about files and the environment. A path is an atom, a string or
 * a list of codes or characters. Its parts are told apart by the names alone.
 * What a path leads to is for the system to say, and its words for a refusal go
 * into the context of the error. */

static bool gives(Pl *p, Atom *x, Name text) {
    return meet(p, x, pl_text_atom(p, false, text, strlen(text)));
}
/* The first N bytes of LEFT, and two more texts after them. */
static Name joined(Pl *p, Name left, size_t n, Name between, Name right) {
    size_t gap = strlen(between), end = strlen(right);
    char *text = pl_raw(&p->scratch, n + gap + end + 1);
    memcpy(text, left, n);
    memcpy(text + n, between, gap);
    memcpy(text + n + gap, right, end + 1);
    return text;
}
/* An absolute FILE is the same in every directory. */
static Name join(Pl *p, Name dir, Name file) {
    size_t n = strlen(dir);
    return *file == '/' ? file : joined(p, dir, n, n && dir[n - 1] == '/' ? "" : "/", file);
}
/* The directory of a path is what comes before its last name. */
static Name directory(Pl *p, Name path) {
    Name end = path + strlen(path);
    while (end != path && end[-1] == '/')
        --end;
    while (end != path && end[-1] != '/')
        --end;
    while (end != path && end[-1] == '/')
        --end;
    return end != path ? joined(p, path, (size_t)(end - path), "", "") : *path == '/' ? "/" : ".";
}
static Name last_name(Pl *p, Name path) {
    Name end = path + strlen(path);
    while (end != path && end[-1] == '/')
        --end;
    if (end == path)
        return *path ? "/" : "";
    Name start = end;
    while (start != path && start[-1] != '/')
        --start;
    return joined(p, start, (size_t)(end - start), "", "");
}
/* A path without the parts that say nothing: an empty one, ".", and a name with
 * the ".." after it. Asking where a symbolic link leads would change what a later
 * relative path means. A slash at the end stays. */
static Name tidy(Pl *p, Name path) {
    char *text = pl_raw(&p->scratch, strlen(path) + 2);
    bool root = *path == '/';
    size_t n = root, fixed = n; /* no ".." takes away what is FIXED */
    text[0] = '/';
    while (*path) {
        size_t count = strcspn(path, "/");
        bool up = count == 2 && !memcmp(path, "..", 2);
        if (up && (root || n > fixed)) {
            while (n > fixed && text[--n] != '/')
                ;
        } else if (count && (count != 1 || *path != '.')) {
            if (n && text[n - 1] != '/')
                text[n++] = '/';
            memcpy(text + n, path, count);
            n += count;
            if (up)
                fixed = n;
        }
        path += count;
        if (*path == '/' && !*++path && n && text[n - 1] != '/')
            text[n++] = '/';
    }
    text[n] = 0;
    return text;
}
/* The length of the scheme that a path begins with, as in http://x, or 0. */
static size_t scheme(Name path) {
    size_t n = strspn(path, "abcdefghijklmnopqrstuvwxyz");
    return n > 1 && !strncmp(path + n, "://", 3) ? n + 3 : 0;
}
static bool starts_at_root(Name path) {
    return *path == '/' || scheme(path);
}

/* Preserve the original output slots and options. A hook is a normal
 * Prolog call. It may suspend, raise an exception or itself open a file. */
bool pl_route_iri(Pl *p, const PlCall *call, Name path) {
    if (!pl_swi(p) || !scheme(path))
        return false;
    const PlSignature *sig = call->signature;
    Atom *args[PL_CALL_ARITY];
    for (unsigned i = 0; i < sig->arity; ++i)
        args[i] = pl_settle(p, call->args[i]);
    Atom *request = pl_term_of(p, sig->name, args, sig->arity);
    Atom *hook = pl_term(p, "$iri", request);
    return pl_replace_call(p, call, pl_term(p, ":", pl_module_atom(p, p->system), hook));
}

/* The context of the error says what it is due to. */
bool pl_due_to(Pl *p, Term *why) {
    if (!p->error)
        pl_error(p, "system_error", NULL, NULL);
    Term *context = arg(p->error, 1);
    if (has(context, "context", 2))
        unify(p, arg(context, 1), why);
    return false;
}
bool pl_because(Pl *p, Name words) {
    return pl_due_to(p, atom(p, words));
}
/* Report errno for an operation on a file. */
static bool told(Pl *p, Name operation, Name type, Atom *file) {
    int why = errno;
    switch (why) {
    case EACCES:
    case EPERM:
    case EROFS:
    case ENOTEMPTY:
    case ETXTBSY: pl_atom_permission(p, operation, type, file); break;
    case ENOMEM: pl_exhausted();
    case EIO: return pl_io_error(p, file, operation, why);
    case EMFILE:
    case ENFILE: pl_error(p, "resource_error", "max_files", NULL); break;
    case ENAMETOOLONG: pl_error(p, "representation_error", "max_path_length", NULL); break;
    case ELOOP: pl_error(p, "representation_error", "max_symbolic_links", NULL); break;
    default: pl_atom_existence(p, type, file);
    }
    return pl_because(p, strerror(why));
}
/* While the flag fileerrors is false, most operations just fail. */
bool pl_refused(Pl *p, Name operation, Name type, Atom *file) {
    int why = errno;
    Name tells = pl_swi(p) ? pl_flag_atom(p, "fileerrors") : NULL;
    errno = why;
    return !(tells && !strcmp(tells, "false")) && told(p, operation, type, file);
}
bool pl_may_change_process(Pl *p, Name operation, Name type, Atom *culprit) {
    return !p->guest || pl_atom_permission(p, operation, type, culprit) ||
           pl_because(p, "the process belongs to a program that does not allow it");
}
/* The text of an argument that names a file. */
static Name path_of(Pl *p, Atom *x) {
    Name path = pl_system_text(p, x, PL_TEXT_LIST, "string");
    if (path && strlen(path) >= PATH_MAX) {
        pl_error(p, "representation_error", "max_path_length", NULL);
        return NULL;
    }
    return path;
}
/* Text from the system. Each byte is a character if they are not UTF-8. */
Atom *pl_system_atom(Pl *p, const char *bytes) {
    size_t n = strlen(bytes), i = 0;
    uint32_t c, width;
    while (i < n && cetta_utf8_decode_one((const uint8_t *)bytes, n, i, &c, &width))
        i += width;
    if (i == n)
        return pl_text_atom(p, false, bytes, n);
    uint8_t *text = pl_raw(&p->scratch, 2 * n);
    size_t len = 0;
    for (i = 0; i < n; ++i)
        len += cetta_utf8_encode((unsigned char)bytes[i], text + len);
    return pl_text_atom(p, false, (const char *)text, len);
}

static bool is_absolute(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]);
    return path && starts_at_root(path);
}
enum { DIRECTORY = 1 };
/* file_directory_name(Path, Directory) and file_base_name(Path, Name) */
static bool path_part(Pl *p, const PlCall *call) {
    Name path = pl_system_text(p, call->args[0], PL_TEXT_LIST | PL_TEXT_NUMBER, "string");
    if (!path)
        return false;
    Name part = call->signature->variant == DIRECTORY ? directory(p, path) : last_name(p, path);
    return strlen(part) >= PATH_MAX ? pl_error(p, "representation_error", "max_path_length", NULL)
                                    : gives(p, call->args[1], part);
}
/* The dot before the extension of the file NAME, or NULL. */
static Name extension_dot(Name name) {
    Name slash = strrchr(name, '/');
    return strrchr(slash ? slash + 1 : name, '.');
}
/* file_name_extension(Base, Extension, Name). The extension can have its dot. */
static bool extension(Pl *p, const PlCall *call) {
    Atom *base = call->args[0], *ext = call->args[1], *file = call->args[2];
    unsigned allow = PL_TEXT_LIST | PL_TEXT_NUMBER;
    if (pl_is_open(p, file)) {
        Name stem = pl_system_text(p, base, allow, "string");
        Name end = stem ? pl_system_text(p, ext, allow, "string") : NULL;
        if (!end)
            return false;
        end += *end == '.';
        /* A name that has the extension keeps it. A dot at its start only hides
         * the file. */
        Name dot = extension_dot(stem);
        if (!*end || (dot && dot != stem && dot[-1] != '/' && !strcmp(dot + 1, end)))
            return meet(p, file, base);
        return gives(p, file, joined(p, stem, strlen(stem), ".", end));
    }
    Name name = pl_system_text(p, file, allow, "string"), dot = name ? extension_dot(name) : NULL;
    if (!name)
        return false;
    if (pl_is_open(p, ext)) {
        if (!gives(p, ext, dot ? dot + 1 : ""))
            return false;
    } else {
        Name end = cetta_term_is_nil(pl_value(p, ext), p->lists) ? "[]" : pl_system_text(p, ext, allow, NULL);
        if (!end || (dot ? strcmp(dot + 1, end + (*end == '.')) : *end))
            return false;
    }
    return dot ? gives(p, base, joined(p, name, (size_t)(dot - name), "", "")) : meet(p, base, file);
}
/* Divide a path at a slash into a directory and a file, one of which can be
 * given. */
static bool divided(Pl *p, Atom *dir, Atom *file, Atom *whole) {
    Name start = pl_is_open(p, dir) ? "" : pl_system_text(p, dir, PL_TEXT_NUMBER, "atom");
    Name end = !start || pl_is_open(p, file) ? "" : pl_system_text(p, file, PL_TEXT_NUMBER, "string");
    Name path = start && end ? pl_system_text(p, whole, 0, "string") : NULL;
    if (!path)
        return false;
    if (!pl_is_open(p, dir)) {
        size_t len = strlen(start);
        if (!len || !strcmp(start, "."))
            return !starts_at_root(path) && meet(p, file, whole);
        bool slash = start[len - 1] == '/';
        return !strncmp(path, start, len) && (slash || path[len] == '/') &&
               gives(p, file, path + len + !slash);
    }
    if (!pl_is_open(p, file)) {
        size_t n = strlen(path), len = strlen(end);
        if (len > n || strcmp(path + n - len, end))
            return false;
        size_t left = n - len;
        if (len && left && *end != '/' && path[left - 1] != '/')
            return false;
        if (left > 1 && *end != '/' && path[left - 1] == '/')
            --left;
        return gives(p, dir, joined(p, path, left, "", ""));
    }
    return gives(p, dir, directory(p, path)) && gives(p, file, last_name(p, path));
}
/* directory_file_path(Directory, File, Path) */
static bool directory_file(Pl *p, const PlCall *call) {
    Atom *const *args = call->args;
    if (pl_is_open(p, args[0]) || pl_is_open(p, args[1]))
        return divided(p, args[0], args[1], args[2]);
    Name file = pl_system_text(p, args[1], 0, "string");
    Name dir = !file                  ? NULL
               : starts_at_root(file) ? ""
                                      : pl_system_text(p, args[0], PL_TEXT_NUMBER, "atom");
    if (!dir)
        return false;
    return !*dir || !strcmp(dir, ".") ? meet(p, args[2], args[1])
                                      : gives(p, args[2], join(p, dir, file));
}
/* What PATH means in the directory BASE, or in the working directory. */
Name pl_absolute_path(Pl *p, Name base, Name path) {
    if (*path != '/') {
        if (!base || *base != '/') {
            char here[PATH_MAX];
            if (!getcwd(here, sizeof(here))) {
                pl_because(p, strerror(errno));
                return NULL;
            }
            base = join(p, here, base ? base : ".");
        }
        path = join(p, base, path);
    }
    return tidy(p, path);
}
/* $absolute_path(Directory, Path, Absolute) */
static bool absolute_path(Pl *p, const PlCall *call) {
    Name dir = path_of(p, call->args[0]), path = dir ? path_of(p, call->args[1]) : NULL;
    if (!path)
        return false;
    size_t n = scheme(path);
    path = n ? joined(p, path, n, "", tidy(p, path + n)) : pl_absolute_path(p, dir, path);
    return path && gives(p, call->args[2], path);
}

static bool exists(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]);
    if (path && pl_route_iri(p, call, path))
        return true;
    struct stat s;
    return path && !stat(path, &s) &&
           (call->signature->variant == DIRECTORY ? S_ISDIR(s.st_mode) : S_ISREG(s.st_mode));
}
static bool access_file(Pl *p, const PlCall *call) {
    enum { NONE = -1 };
    static const struct { Name name; int mode; } modes[] = {
        {"read", R_OK},  {"write", W_OK}, {"append", W_OK}, {"execute", X_OK},
        {"exist", F_OK}, {"none", NONE},  {"search", X_OK}};
    Atom *given = pl_value(p, call->args[1]);
    if (given->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", call->args[1]);
    Name path = path_of(p, call->args[0]);
    if (!path)
        return false;
    size_t i = 0, count = sizeof(modes) / sizeof(*modes);
    while (i < count && !pl_has(given, modes[i].name, 0))
        ++i;
    if (i == count)
        return pl_atom_domain(p, "io_mode", call->args[1]);
    int mode = modes[i].mode;
    /* A file that does not exist can be written where its directory can. */
    return mode == NONE || pl_route_iri(p, call, path) || !access(path, mode) ||
           (mode == W_OK && errno == ENOENT && !access(directory(p, path), W_OK));
}
enum { DELETE_FILE, DELETE_DIRECTORY, MAKE_DIRECTORY, ENTER_DIRECTORY };
static bool change_one(Pl *p, const PlCall *call) {
    static const struct { Name operation, type; } words[] = {
        [DELETE_FILE] = {"delete", "file"},
        [DELETE_DIRECTORY] = {"delete", "directory"},
        [MAKE_DIRECTORY] = {"create", "directory"},
        [ENTER_DIRECTORY] = {"chdir", "directory"}};
    unsigned what = call->signature->variant;
    Name path = path_of(p, call->args[0]);
    if (!path || (what == ENTER_DIRECTORY &&
                  !pl_may_change_process(p, "chdir", "directory", call->args[0])))
        return false;
    int failed = what == DELETE_FILE        ? remove(path)
                 : what == DELETE_DIRECTORY ? rmdir(path)
                 : what == MAKE_DIRECTORY   ? mkdir(path, 0777)
                 : *path                    ? chdir(path)
                                            : 0;
    return !failed || pl_refused(p, words[what].operation, words[what].type, call->args[0]);
}
enum { RENAME = 1 };
static bool two_files(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]), other = path ? path_of(p, call->args[1]) : NULL;
    if (!other)
        return false;
    struct stat a, b;
    bool same = !strcmp(path, other) || (!stat(path, &a) && !stat(other, &b) &&
                                         a.st_dev == b.st_dev && a.st_ino == b.st_ino);
    if (call->signature->variant != RENAME)
        return same;
    if (same) {
        pl_atom_permission(p, "rename", "file", call->args[0]);
        return pl_because(p, "same file");
    }
    return !rename(path, other) || pl_refused(p, "rename", "file", call->args[0]);
}
Atom *pl_time_atom(Pl *p, struct timespec time) {
    return pl_float_atom(p, (double)time.tv_sec + (double)time.tv_nsec * 1e-9);
}
enum { SIZE = 1 };
static bool file_fact(Pl *p, const PlCall *call) {
    bool size = call->signature->variant == SIZE;
    Name path = path_of(p, call->args[0]);
    struct stat s;
    if (!path)
        return false;
    if (pl_route_iri(p, call, path))
        return true;
    if (stat(path, &s))
        return pl_refused(p, size ? "size" : "time", "file", call->args[0]);
    return meet(p, call->args[1], size ? pl_integer_atom(p, s.st_size) : pl_time_atom(p, s.st_mtim));
}
/* directory_files(Directory, Names). Nothing asks for memory while the directory
 * is open. If there is too little for the names, it is read again. */
static bool directory_files(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]);
    if (!path)
        return false;
    size_t room = 4096, len, count;
    char *names;
    do {
        names = pl_raw(&p->scratch, room);
        DIR *d = opendir(path);
        if (!d) {
            struct stat s;
            bool other = errno == ENOTDIR && !stat(path, &s);
            errno = other ? ENOTDIR : errno;
            return told(p, "read", other ? "directory" : "file", call->args[0]);
        }
        len = count = 0;
        errno = 0;
        for (struct dirent *e; (e = readdir(d)); ++count) {
            size_t n = strlen(e->d_name) + 1;
            if (len <= room && n <= room - len)
                memcpy(names + len, e->d_name, n);
            len += n;
        }
        int why = errno;
        closedir(d);
        if (why == ENOMEM)
            pl_exhausted();
        if (why)
            return pl_io_error(p, call->args[0], "read", why);
    } while (len > room && (room = 2 * len));
    Atom **items = pl_raw(&p->scratch, (count + 1) * sizeof(*items));
    for (size_t i = 0; i < count; ++i, names += strlen(names) + 1)
        items[i] = pl_system_atom(p, names);
    return meet(p, call->args[1], pl_atom_list(p, items, count, NULL));
}
/* What is written in a symbolic link, or NULL. */
static Name link_text(Pl *p, Name path) {
    char text[PATH_MAX];
    ssize_t n = readlink(path, text, sizeof(text));
    return n < 0 ? NULL : joined(p, text, (size_t)n, "", "");
}
/* read_link(Link, Text, File): the file that the last of the links leads to. It
 * need not exist. */
static bool read_link(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]), before = path, text = path ? link_text(p, path) : NULL;
    if (!text || !meet(p, call->args[1], pl_system_atom(p, text)))
        return false;
    for (size_t n = 1; text; ++n) {
        if (*text != '/' && strchr(path, '/'))
            text = tidy(p, join(p, directory(p, path), text));
        path = *text ? text : ".";
        if (!strcmp(path, before))
            return pl_atom_permission(p, "dereference", "symlink", call->args[0]);
        if (!(n & (n - 1)))
            before = path;
        text = link_text(p, path);
    }
    return meet(p, call->args[2], pl_system_atom(p, path));
}
/* $link_file(Old, New, Type) */
static bool link_file(Pl *p, const PlCall *call) {
    Atom *old = call->args[0], *new = call->args[1];
    bool symbolic = pl_has(pl_value(p, call->args[2]), "symbolic", 0);
    Name from = path_of(p, old), to = from ? path_of(p, new) : NULL;
    if (!to)
        return false;
    if (!(symbolic ? symlink(from, to) : link(from, to)))
        return true;
    if (errno != EEXIST)
        return pl_refused(p, "create", "file", symbolic ? new : old);
    pl_atom_permission(p, "create", "file", new);
    return pl_because(p, strerror(EEXIST));
}
static bool real_path(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]);
    char full[PATH_MAX];
    return path && (realpath(path, full) ? meet(p, call->args[1], pl_system_atom(p, full))
                                         : pl_refused(p, "access", "file", call->args[0]));
}

/* Files and directories made for temporary use go when the session ends. */
struct PlTemporaryFile {
    struct PlTemporaryFile *next;
    char name[];
};
static void forget_temporary(Pl *p) {
    struct PlTemporaryFile *t = p->temporary;
    p->temporary = t->next;
    free(t);
}
void pl_free_temporary(Pl *p) {
    for (; p->temporary; forget_temporary(p))
        remove(p->temporary->name);
}
/* A name that no file has. */
static Name temporary(Pl *p, Name base, Name ending) {
    Name dir = pl_temporary_directory(p);
    size_t len = strlen(dir) + strlen(base) + strlen(ending) + 64;
    struct PlTemporaryFile *t = malloc(sizeof(*t) + len);
    if (!t)
        pl_exhausted();
    size_t n = (size_t)snprintf(t->name, len, "%s/cetta_", dir);
    for (Name c = base; *c; c++)
        t->name[n++] = *c == '/' ? '_' : *c;
    struct stat s;
    do
        snprintf(t->name + n, len - n, "%s%d_%u%s", *base ? "_" : "", (int)getpid(),
                 ++p->temporaries, ending);
    while (!lstat(t->name, &s));
    t->next = p->temporary;
    p->temporary = t;
    return t->name;
}
/* The new file or directory could not be made. It is not ours to remove. */
static bool no_temporary(Pl *p, Name type) {
    int why = errno;
    Atom *name = pl_system_atom(p, p->temporary->name);
    forget_temporary(p);
    errno = why;
    return pl_refused(p, "create", type, name);
}
/* tmp_file(Base, Name) and tmp_directory(Base, Name) */
static bool temporary_name(Pl *p, const PlCall *call) {
    Name base = pl_system_text(p, call->args[0], PL_TEXT_LIST | PL_TEXT_NUMBER, "string");
    if (!base)
        return false;
    Name name = temporary(p, base, "");
    if (call->signature->variant == DIRECTORY && mkdir(name, 0700))
        return no_temporary(p, "directory");
    return gives(p, call->args[1], name);
}
/* $temporary_file(Extension, Name) */
static bool temporary_file(Pl *p, const PlCall *call) {
    Name ext = pl_system_text(p, call->args[0], PL_TEXT_LIST, "string");
    if (!ext)
        return false;
    Name name = temporary(p, "", *ext && *ext != '.' ? joined(p, ".", 1, "", ext) : ext);
    int fd = open(name, O_CREAT | O_EXCL | O_WRONLY | O_CLOEXEC, 0600);
    if (fd < 0)
        return no_temporary(p, "file");
    close(fd);
    return gives(p, call->args[1], name);
}

/* What library(filesex) reads and changes besides. */
static bool file_mode(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]);
    struct stat s;
    return path && (stat(path, &s) ? told(p, "access", "file", call->args[0])
                                   : meet(p, call->args[1], pl_integer_atom(p, s.st_mode & 07777)));
}
static bool set_file_mode(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]);
    int64_t mode;
    return path && pl_int_argument(p, call->args[1], &mode) &&
           (!chmod(path, (mode_t)mode) || told(p, "change", "file", call->args[0]));
}
/* $file_times(File, Accessed, Modified, Changed) */
static bool file_times(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]);
    struct stat s;
    if (!path)
        return false;
    return stat(path, &s) ? told(p, "access", "file", call->args[0])
                          : meet(p, call->args[1], pl_time_atom(p, s.st_atim)) &&
                                meet(p, call->args[2], pl_time_atom(p, s.st_mtim)) &&
                                meet(p, call->args[3], pl_time_atom(p, s.st_ctim));
}
/* A time to give a file: seconds, now, or another atom to leave it. */
static bool file_time(Pl *p, Atom *x, struct timespec *time) {
    Atom *v = pl_value(p, x);
    if (v->kind == ATOM_SYMBOL) {
        *time = (struct timespec){0, pl_has(v, "now", 0) ? UTIME_NOW : UTIME_OMIT};
        return true;
    }
    double s;
    if (!pl_float_argument(p, x, "float", &s))
        return false;
    if (!(fabs(s) < 1e18))
        return pl_atom_domain(p, "time_stamp", x);
    double whole = floor(s);
    *time = (struct timespec){(time_t)whole, (long)((s - whole) * 1e9)};
    return true;
}
/* $set_file_times(File, Accessed, Modified) */
static bool set_file_times(Pl *p, const PlCall *call) {
    Name path = path_of(p, call->args[0]);
    struct timespec times[2];
    return path && file_time(p, call->args[1], &times[0]) && file_time(p, call->args[2], &times[1]) &&
           (!utimensat(AT_FDCWD, path, times, 0) || told(p, "change", "file", call->args[0]));
}
static bool library_directory(Pl *p, const PlCall *call) {
    return p->library_root && gives(p, call->args[0], p->library_root);
}
/* $home_directory(User, Directory) */
static bool home_directory(Pl *p, const PlCall *call) {
    Name user = pl_system_text(p, call->args[0], 0, "string");
    const struct passwd *known = user ? getpwnam(user) : NULL;
    return known && meet(p, call->args[1], pl_system_atom(p, known->pw_dir));
}

static bool get_environment(Pl *p, const PlCall *call) {
    Name name = pl_system_text(p, call->args[0], PL_TEXT_LIST | PL_TEXT_NUMBER, "string");
    Name value = name ? getenv(name) : NULL;
    return value && meet(p, call->args[1], pl_system_atom(p, value));
}
/* setenv(Name, Value) and unsetenv(Name) */
static bool set_environment(Pl *p, const PlCall *call) {
    unsigned allow = PL_TEXT_LIST | PL_TEXT_NUMBER;
    bool set = call->signature->arity == 2;
    Name name = pl_system_text(p, call->args[0], allow, "string");
    Name value = name && set ? pl_system_text(p, call->args[1], allow, "string") : name;
    if (!value || !pl_may_change_process(p, set ? "setenv" : "unsetenv", "variable", call->args[0]))
        return false;
    return !(set ? setenv(name, value, 1) : unsetenv(name)) || pl_because(p, strerror(errno));
}
static bool wait_for(Pl *p, const PlCall *call) {
    double s;
    if (!pl_float_argument(p, call->args[0], "float", &s))
        return false;
    if (!(s > 0))
        return true;
    double end = pl_seconds() + s;
    if (!pl_work_sleep(p, end) && pl_wait(p, NULL, 0, s) >= 0)
        return true;
    const Goal *g = call->goal;
    Goal *later = pl_goal(p, WAIT_CLOCK, g->next, g->handler, g->cut);
    later->work.deadline = end;
    p->run.asked = later;
    return true;
}

const PlSignature pl_file_operations[] = {
    {"is_absolute_file_name", 1, PL_COMMAND, .holds = is_absolute},
    {"file_directory_name", 2, PL_COMMAND, .holds = path_part, .variant = DIRECTORY},
    {"file_base_name", 2, PL_COMMAND, .holds = path_part},
    {"file_name_extension", 3, PL_COMMAND, .holds = extension},
    {"directory_file_path", 3, PL_COMMAND, .holds = directory_file},
    {"exists_file", 1, PL_PAUSES, .holds = exists},
    {"exists_directory", 1, PL_PAUSES, .holds = exists, .variant = DIRECTORY},
    {"access_file", 2, PL_PAUSES, .holds = access_file},
    {"delete_file", 1, PL_COMMAND, .holds = change_one, .variant = DELETE_FILE},
    {"delete_directory", 1, PL_COMMAND, .holds = change_one, .variant = DELETE_DIRECTORY},
    {"make_directory", 1, PL_COMMAND, .holds = change_one, .variant = MAKE_DIRECTORY},
    {"rename_file", 2, PL_COMMAND, .holds = two_files, .variant = RENAME},
    {"win_rename_file", 2, PL_COMMAND, .holds = two_files, .variant = RENAME},
    {"same_file", 2, PL_COMMAND, .holds = two_files},
    {"size_file", 2, PL_PAUSES, .holds = file_fact, .variant = SIZE},
    {"time_file", 2, PL_PAUSES, .holds = file_fact},
    {"directory_files", 2, PL_COMMAND, .holds = directory_files},
    {"read_link", 3, PL_COMMAND, .holds = read_link},
    {"tmp_file", 2, PL_COMMAND, .holds = temporary_name},
    {"tmp_directory", 2, PL_COMMAND, .holds = temporary_name, .variant = DIRECTORY},
    {"getenv", 2, PL_COMMAND, .holds = get_environment},
    {"setenv", 2, PL_COMMAND, .holds = set_environment},
    {"unsetenv", 1, PL_COMMAND, .holds = set_environment},
    {"sleep", 1, PL_PAUSES, .holds = wait_for},
    {"$absolute_path", 3, PL_COMMAND, .holds = absolute_path},
    {"$chdir", 1, PL_COMMAND, .holds = change_one, .variant = ENTER_DIRECTORY},
    {"$file_mode", 2, PL_COMMAND, .holds = file_mode},
    {"$file_times", 4, PL_COMMAND, .holds = file_times},
    {"$home_directory", 2, PL_COMMAND, .holds = home_directory},
    {"$library_directory", 1, PL_COMMAND, .holds = library_directory},
    {"$link_file", 3, PL_COMMAND, .holds = link_file},
    {"$real_path", 2, PL_COMMAND, .holds = real_path},
    {"$set_file_mode", 2, PL_COMMAND, .holds = set_file_mode},
    {"$set_file_times", 3, PL_COMMAND, .holds = set_file_times},
    {"$temporary_file", 2, PL_COMMAND, .holds = temporary_file},
    {0}};
