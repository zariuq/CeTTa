#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include "text_source.h"
#include <sys/stat.h>
#include <unistd.h>

static Name piece(Pl *p, Name first, Name end) {
    size_t n = end - first;
    char *text = pl_raw(p->heap, n + 1);
    memcpy(text, first, n);
    text[n] = 0;
    return text;
}

static Name path_text(Pl *p, Term *value) {
    Name text;
    if (pl_is_cell(p, value) || pl_is_nil(p, value)) {
        Term **xs;
        size_t n;
        if (!pl_items(p, value, false, &xs, &n))
            return NULL;
        char *buf = pl_raw(p->heap, n * 4 + 1), *tail = buf;
        for (size_t i = 0; i < n; ++i) {
            int code = pl_character(p, xs[i], !is_atom(xs[i]));
            if (code < 0)
                return NULL;
            pl_utf8(tail, code);
            tail += strlen(tail);
        }
        *tail = 0;
        text = buf;
    } else if (is_atom(value) || pl_tag(value) == PL_TEXT_STRING)
        text = pl_as_text(p, value);
    else {
        pl_type(p, "string", value);
        return NULL;
    }
    if (strstr(text, "\xc0\x80")) {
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

static bool extension(Pl *p, Term *stem, Term *ext, Term *file) {
    if (pl_tag(file) == VARIABLE) {
        Name base = pl_atomic_text(p, stem);
        Name suffix = base ? pl_atomic_text(p, ext) : NULL;
        return suffix && unify(p, file, atom(p, extend(p, base, suffix)));
    }
    Name name = pl_atomic_text(p, file);
    if (!name)
        return false;
    Name slash = strrchr(name, '/'), dot = strrchr(slash ? slash + 1 : name, '.');
    Name suffix = dot ? dot + 1 : "";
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

static bool file_test(Name path, bool dir, int mode) {
    if (!dir && mode < 0)
        return true;
    struct stat s;
    if (stat(path, &s))
        return false;
    if (dir ? !S_ISDIR(s.st_mode) : !S_ISREG(s.st_mode))
        return false;
    return mode <= 0 || !access(path, mode);
}

typedef struct {
    Name base;
    int mode;
    bool dir, all, fail;
    Name *extensions;
    size_t count;
} Search;

static bool options(Pl *p, Term *opts, Search *s) {
    Term **args;
    size_t n;
    if (!pl_items(p, opts, false, &args, &n))
        return false;
    static Name source[] = {"pl", "prolog", "qlf", ""};
    for (size_t i = 0; i < n; ++i) {
        Term *opt = args[i];
        if (pl_tag(opt) == VARIABLE)
            return pl_instantiation(p);
        if (pl_arity(opt) != 1)
            return pl_domain(p, "file_option", opt);
        Term *x = arg(opt, 0);
        if (pl_tag(x) == VARIABLE)
            return pl_instantiation(p);
        if (has(opt, "relative_to", 1)) {
            Name path = path_text(p, x);
            if (!path)
                return false;
            size_t len = strlen(path);
            s->base = (len && path[len - 1] == '/') || file_test(path, true, F_OK)
                          ? path
                          : directory(p, path);
            if (!s->base)
                return false;
        } else if (has(opt, "access", 1)) {
            if (!access_mode(p, x, &s->mode))
                return false;
        } else if (has(opt, "file_errors", 1)) {
            if (!has(x, "error", 0) && !has(x, "fail", 0))
                return pl_domain(p, "file_errors", x);
            s->fail = has(x, "fail", 0);
        } else if (has(opt, "solutions", 1)) {
            if (!has(x, "first", 0) && !has(x, "all", 0))
                return pl_domain(p, "solutions", x);
            s->all = has(x, "all", 0);
        } else if (has(opt, "file_type", 1)) {
            s->dir = has(x, "directory", 0);
            if (has(x, "prolog", 0) || has(x, "source", 0)) {
                s->extensions = source;
                s->count = 4;
            } else if (!s->dir && !has(x, "regular", 0) && !has(x, "txt", 0))
                return pl_domain(p, "file_type", x);
        } else if (has(opt, "extensions", 1)) {
            Term **items;
            if (!pl_items(p, x, false, &items, &s->count))
                return false;
            s->extensions = pl_raw(p->heap, sizeof(Name) * s->count);
            for (size_t k = 0; k < s->count; ++k)
                if (!(s->extensions[k] = path_text(p, items[k])))
                    return false;
        } else if (!has(opt, "expand", 1) || !has(x, "false", 0))
            return pl_domain(p, "file_option", opt);
    }
    return true;
}

static bool search_path(Pl *p, Goal *g, Term *call) {
    Term *spec = arg(call, 0), *out = arg(call, 1);
    Search s = {.mode = -1};
    if (pl_arity(call) == 3 && !options(p, arg(call, 2), &s))
        return false;
    Name request;
    if (has(spec, "library", 1)) {
        Name relative = pl_library_name(p, arg(spec, 0), 0);
        request = relative && p->library_root ? join(p, p->library_root, relative) : NULL;
    } else
        request = path_text(p, spec);
    if (!request)
        return p->error || s.fail ? false : pl_error(p, "existence_error", "source_sink", spec);
    Name name = pl_absolute_path(p, s.base, request);
    if (!name)
        return false;
    Rows rows = {0};
    for (size_t i = 0; i < (s.count ? s.count : 1); ++i) {
        Name ext = s.count ? s.extensions[i] : "";
        if (*ext == '.')
            ++ext;
        size_t n = strlen(name), m = strlen(ext);
        bool has_ext = n > m && name[n - m - 1] == '.' && !strcmp(name + n - m, ext);
        Name result = has_ext ? name : extend(p, name, ext);
        if (!file_test(result, s.dir, s.mode))
            continue;
        Term *value = atom(p, result);
        if (!s.all)
            return unify(p, out, value);
        pl_add_row(p, &rows, spec, value, arg(call, 2));
    }
    if (rows.first)
        return pl_rows(p, g, rows);
    return s.fail ? false : pl_error(p, "existence_error", "source_sink", spec);
}

bool pl_path_builtin(Pl *p, Goal *g, bool *found) {
    Term *call = deref(g->term), *x = arg(call, 0);
    *found = true;
    if (!strcmp(pl_name(call), "absolute_file_name"))
        return search_path(p, g, call);
    if (pl_arity(call) == 1) {
        Name path = path_text(p, x);
        if (!path)
            return false;
        if (has(call, "is_absolute_file_name", 1))
            return *path == '/';
        return file_test(path, has(call, "exists_directory", 1), F_OK);
    }
    Term *y = arg(call, 1);
    if (has(call, "file_name_extension", 3))
        return extension(p, x, y, arg(call, 2));
    if (has(call, "directory_file_path", 3)) {
        Term *z = arg(call, 2);
        if (pl_tag(x) == VARIABLE || pl_tag(y) == VARIABLE) {
            Name path = path_text(p, z);
            Name dir = path ? directory(p, path) : NULL;
            return dir && unify(p, x, atom(p, dir)) && unify(p, y, atom(p, basename_of(p, path)));
        }
        Name dir = path_text(p, x);
        Name name = dir ? path_text(p, y) : NULL;
        return name && unify(p, z, *name == '/' ? y : atom(p, join(p, dir, name)));
    }
    if (has(call, "access_file", 2)) {
        Name path = path_text(p, x);
        int mode;
        return path && access_mode(p, y, &mode) && (mode < 0 || !access(path, mode));
    }
    Name path = pl_atomic_text(p, x);
    if (!path)
        return false;
    Name result = has(call, "file_directory_name", 2) ? directory(p, path) : basename_of(p, path);
    return result && unify(p, y, atom(p, result));
}
