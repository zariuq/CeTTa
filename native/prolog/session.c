#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include "binding/frame_schema.h"
#include "u64_index.h"
#include <unistd.h>
#include <sys/stat.h>
#include <errno.h>

static Stream *standard(Pl *p, FILE *f, Name alias, Name mode) {
    Stream *s = pl_alloc(&p->db, sizeof(*s));
    s->file = f;
    s->input.file = f;
    s->input.line = 1;
    s->id = ++p->stream_id;
    s->alias = intern(p, alias);
    s->mode = intern(p, mode);
    s->eof_action = intern(p, "reset");
    s->standard = true;
    s->next = p->streams;
    p->streams = s;
    return s;
}
CettaTermDomain *cetta_prolog_term_domain(Pl *p) {
    return p ? p->domain : NULL;
}

Pl *cetta_prolog_new(FILE *in, FILE *out, FILE *err, CettaProfileId profile) {
    CettaTermDomain *domain = cetta_term_domain_new_default(false);
    if (!domain)
        return NULL;
    Pl *p = cetta_prolog_new_in_domain(domain, in, out, err, profile);
    if (p)
        p->owns_domain = true;
    cetta_term_domain_release(domain);
    return p;
}

Pl *cetta_prolog_new_in_domain(CettaTermDomain *domain, FILE *in, FILE *out, FILE *err,
                               CettaProfileId profile) {
    if (profile != CETTA_PROFILE_PROLOG_ISO && profile != CETTA_PROFILE_PROLOG_ISO_STRICT)
        return NULL;
    Pl *p = calloc(1, sizeof(*p));
    if (!p)
        return NULL;
    if (!cetta_term_domain_retain(domain)) {
        free(p);
        return NULL;
    }
    p->domain = domain;
    p->symbols = cetta_term_domain_symbols(domain);
    p->clauses = malloc(sizeof(*p->clauses));
    if (!p->clauses) {
        cetta_term_domain_release(p->domain);
        free(p);
        return NULL;
    }
    p->clauses->epoch = 1;
    p->clauses->older = NULL;
    p->heap = &p->spaces[0];
    p->saved = &p->spaces[1];
    Arena *arenas[] = {&p->clauses->arena, &p->db, p->heap, p->saved, &p->scratch};
    for (size_t i = 0; i < sizeof(arenas) / sizeof(*arenas); i++) {
        if (arena_try_init_detached(arenas[i]))
            continue;
        while (i)
            arena_free(arenas[--i]);
        free(p->clauses);
        cetta_term_domain_release(p->domain);
        free(p);
        return NULL;
    }
    p->recovery = cetta_native_memory_new(UINT64_MAX);
    if (!p->recovery) {
        cetta_prolog_free(p);
        return NULL;
    }
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        cetta_prolog_free(p);
        return NULL;
    }
    p->strict = profile == CETTA_PROFILE_PROLOG_ISO_STRICT;
    p->lists.cell = symbol_try_intern_cstr(p->symbols, ".");
    p->lists.nil = symbol_try_intern_cstr(p->symbols, "[]");
    if (!p->lists.cell || !p->lists.nil)
        pl_exhausted();
    p->list_cons = symbol_bytes(p->symbols, p->lists.cell);
    p->fact = (Code){.op = SUCCEED, .term = pl_constant(p, "true")};
    p->conversion = true;
    p->double_quotes = intern(p, "codes");
    /* Construct this once, before a query can exhaust its workspace. */
    pl_error(p, "resource_error", "memory", NULL);
    p->memory_error = pl_copy(p, &p->db, p->error, false);
    p->error = NULL;
    arena_reset(p->heap, (ArenaMark){0});
    p->unknown = intern(p, "error");
    p->debug = intern(p, "off");
    p->budget = -1;
    p->err = err;
    p->in = p->user_in = standard(p, in, "user_input", "read");
    p->out = p->user_out = standard(p, out, "user_output", "append");
    standard(p, err, "user_error", "append");
    pl_operators(p);
    if (!pl_space_new(p))
        pl_exhausted();
    pl_leave(&guard);
    return p;
}
void cetta_prolog_free(Pl *p) {
    if (!p)
        return;
    pl_recall(p);
    for (Stream *s = p->streams; s; s = s->next)
        if (s->file && !s->standard)
            fclose(s->file);
    pl_drop(p->run.vars.items);
    free(p->run.choices);
    free(p->run.trail);
    pl_free_collections(p);
    pl_close_scan(p);
    pl_free_index(p);
    pl_space_free(p);
    pl_release_older(p, 0);
    arena_free(&p->clauses->arena);
    free(p->clauses);
    arena_free(&p->db);
    arena_free(p->saved);
    arena_free(p->heap);
    arena_free(&p->scratch);
    bindings_frame_schema_release(p->reader_schema);
    cetta_native_memory_release(p->recovery);
    cetta_term_domain_release(p->domain);
    free(p);
}
void cetta_prolog_close(Pl *p) {
    pl_recall(p);
    pl_close_scan(p);
    pl_prune(p, 0);
    p->run.trailed = p->run.vars.len = 0;
    p->context = NULL;
    p->context_arity = 0;
    p->run.todo = NULL;
    p->active = false;
    p->error = NULL;
    p->run.projection = NULL;
    arena_reset(p->heap, (ArenaMark){0});
    arena_reset(p->saved, (ArenaMark){0});
    arena_reset(&p->scratch, (ArenaMark){0});
    p->borrowed_epoch = 0;
    pl_release_older(p, 0);
    if (pl_reclaim_due(p)) {
        PlGuard guard;
        pl_enter(p, &guard);
        if (!setjmp(guard.jump))
            pl_collect_clauses(p, 0);
        else {
            pl_discard_build(p);
            arena_reset(p->heap, (ArenaMark){0});
            arena_reset(&p->scratch, (ArenaMark){0});
        }
        pl_leave(&guard);
    }
}
static void diagnostic(Pl *p, Input *in) {
    if (in && in->origin)
        fprintf(p->err, "%s:%u:%u: ", in->origin, in->error_line ? in->error_line : in->line,
                in->error_line ? in->error_column : in->column);
    fputs("ERROR: ", p->err);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump))
        fputs("error(resource_error(memory),/('$query',0))", p->err);
    else if (p->error)
        pl_write(p, p->err, p->error, true, true, false);
    else
        fputs("query failed", p->err);
    pl_leave(&guard);
    fputc('\n', p->err);
}
static bool display_answer(Pl *p) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_leave(&guard);
        diagnostic(p, NULL);
        return false;
    }
    pl_bindings(p, stdout);
    pl_leave(&guard);
    return true;
}
static int run(Pl *p, bool print, bool interactive) {
    bool any = false;
    int64_t left = p->budget;
    for (;;) {
        uint64_t before = p->run.steps;
        PlStatus state = cetta_prolog_next(p, left);
        if (left >= 0)
            left -= (int64_t)(p->run.steps - before);
        switch (state) {
        case PL_PENDING: fputs("pending\n", p->err); return 3;
        case PL_HALT: return p->exit_code;
        case PL_EXCEPTION: diagnostic(p, NULL); return 2;
        case PL_DONE:
            if (print) {
                fputs("false.\n", stdout);
                fflush(stdout);
            }
            return any ? 0 : 1;
        case PL_ANSWER:
            if (!print)
                return 0;
            if (!display_answer(p))
                return 2;
            if (interactive) {
                fputs(" ", stdout);
                fflush(stdout);
                Input *in = &p->user_in->input;
                /* Only the first answer can inherit the query's line
                 * ending. On a redo, Return is itself the user's answer. */
                bool layout = !any && in->buffered;
                int c = pl_get(in);
                while (layout && (c == ' ' || c == '\t' || c == '\r'))
                    c = pl_get(in);
                if (layout && c == '\n')
                    c = pl_get(in);
                int more = c == ';';
                while (c != EOF && c != '\n')
                    c = pl_get(in);
                if (!more) {
                    fputs(".\n", stdout);
                    return 0;
                }
            } else
                fputs(" ;\n", stdout);
            any = true;
            fflush(stdout);
            break;
        }
    }
}

/* An include splices into the same text. An ensure_loaded directive
 * starts a separate text, possibly defining the very same predicate. */
enum { DYNAMIC = 1, MULTIFILE = 2, DISCONTIGUOUS = 4, HAS_CLAUSES = 8 };
typedef struct {
    struct Init *first, *last;
    Pred *previous;
    CettaU64Index index;
    uint8_t *flags;
    size_t count, capacity;
} Unit;

static uint8_t *local_flags(Pl *p, Unit *u, Pred *pred) {
    uint32_t i;
    if (cetta_u64_index_find(&u->index, (uintptr_t)pred, &i))
        return &u->flags[i];
    if (u->count >= UINT32_MAX || cetta_u64_index_insert(&u->index, (uintptr_t)pred, u->count) !=
                                      CETTA_GSLT_U32_INDEX_INSERTED_V1) {
        pl_error(p, "resource_error", "source_predicates", NULL);
        return NULL;
    }
    PUSH(u->flags, u->count, u->capacity, 0);
    return &u->flags[u->count - 1];
}

static bool declaration(Pl *p, Unit *u, Term *x, unsigned kind) {
    if (has(x, ".", 2) || has(x, "[]", 0)) {
        Term **indicators;
        size_t count;
        if (!pl_items(p, x, false, &indicators, &count))
            return false;
        for (size_t i = 0; i < count; i++) {
            if (!has(indicators[i], "/", 2))
                return pl_type(p, "predicate_indicator", indicators[i]);
            if (!declaration(p, u, indicators[i], kind))
                return false;
        }
        return true;
    }
    if (has(x, ",", 2))
        return declaration(p, u, arg(x, 0), kind) && declaration(p, u, arg(x, 1), kind);
    Pred *pred = pl_by_indicator(p, x, true);
    if (!pred)
        return false;
    if (p->strict) {
        uint8_t *flags = local_flags(p, u, pred);
        if (!flags)
            return false;
        if ((*flags & HAS_CLAUSES) && !(*flags & kind))
            return pl_permission(p, "declare", "late_declaration", x);
        if (kind == DYNAMIC && pred->sourced && !pred->dynamic)
            return pl_permission(p, "modify", "static_procedure", x);
        *flags |= kind;
    }
    pred->defined = true;
    if (kind == DYNAMIC)
        pl_dynamic(p, pred);
    return true;
}

static bool source_clause(Pl *p, Unit *u, Term *term) {
    Term *head = has(term, ":-", 2) ? arg(term, 0) : term;
    if (!p->strict || pl_tag(head) != FUNCTOR)
        return pl_add(p, term, false, false);
    Pred *pred = pl_pred(p, pl_name(head), pl_arity(head), true);
    if (pred == u->previous)
        return pl_add(p, term, false, false);
    uint8_t *flags = local_flags(p, u, pred);
    if (!flags)
        return false;
    Name missing = NULL;
    if (*flags & HAS_CLAUSES) {
        if (!(*flags & DISCONTIGUOUS))
            missing = "discontiguous";
    } else if (pred->sourced && (!pred->multifile || !(*flags & MULTIFILE)))
        missing = "multifile";
    else if (pred->dynamic && !(*flags & DYNAMIC))
        missing = "dynamic";
    if (missing)
        return pl_permission(p, "define", missing, pl_indicator(p, pred->name, pred->arity));
    if (!pl_add(p, term, false, false))
        return false;
    *flags |= HAS_CLAUSES;
    pred->sourced = true;
    pred->multifile = (*flags & MULTIFILE) != 0;
    u->previous = pred;
    return true;
}

typedef struct Init {
    Term *term;
    struct Init *next;
} Init;
typedef struct PlSource {
    dev_t device;
    ino_t inode;
    struct PlSource *next;
} Source;

/* File identity is independent of spelling. Record it before entering the
 * source so a recursive ensure_loaded sees the active load. */
static bool seen_source(Pl *p, FILE *file) {
    struct stat s;
    if (fstat(fileno(file), &s))
        return false;
    for (Source *f = p->files; f; f = f->next)
        if (f->device == s.st_dev && f->inode == s.st_ino)
            return true;
    Source *f = pl_raw(&p->db, sizeof(*f));
    *f = (Source){s.st_dev, s.st_ino, p->files};
    p->files = f;
    return false;
}
/* A source goal can run arbitrarily long. Preserve the reader's term,
 * its query variables and the pending initializers across collection. */
static int source_goal(Pl *p, Term *goal, bool print) {
    ArenaMark saved = arena_mark(p->saved);
    if (!print || !pl_open_parsed(p, goal))
        pl_begin(p, goal);
    p->load_mark = mark(p);
    int rc = run(p, print, false);
    if (rc != 3) {
        pl_close_scan(p);
        p->run.projection = NULL;
        if (!p->error)
            arena_reset(p->saved, saved);
    }
    return rc;
}
static int load_unit(Pl *p, Input *in, unsigned level);
static int load(Pl *p, Input *in, unsigned level, Unit *unit, bool initialize);
static int sentences(Pl *p, Input *in, unsigned level, Unit *unit) {
    if (!level && in->file)
        seen_source(p, in->file);
    while (!p->halt) {
        Mark m = mark(p);
        Vars vars = {0};
        Term *t = pl_read(p, in, &vars);
        bool query = t && !p->strict && has(t, "?-", 1);
        if (query) {
            pl_drop(p->run.vars.items);
            pl_keep(vars.items);
            p->run.vars = vars;
        } else
            pl_drop(vars.items);
        if (!t) {
            if (p->error) {
                diagnostic(p, in);
                return 2;
            }
            break;
        }
        if (!p->strict && has(t, "end_of_file", 0))
            break;
        if (has(t, ":-", 1) || query) {
            Term *d = arg(t, 0);
            if (!has(d, "include", 1))
                unit->previous = NULL;
            unsigned kind = has(d, "dynamic", 1)         ? DYNAMIC
                            : has(d, "multifile", 1)     ? MULTIFILE
                            : has(d, "discontiguous", 1) ? DISCONTIGUOUS
                                                         : 0;
            if (kind) {
                if (!declaration(p, unit, arg(d, 0), kind)) {
                    diagnostic(p, in);
                    return 2;
                }
            } else if (has(d, "initialization", 1)) {
                Init *item = pl_alloc(p->saved, sizeof(*item));
                item->term = pl_copy(p, p->saved, arg(d, 0), false);
                if (unit->last)
                    unit->last->next = item;
                else
                    unit->first = item;
                unit->last = item;
            } else if (has(d, "include", 1) || has(d, "ensure_loaded", 1)) {
                Term *name = arg(d, 0);
                if (!file_name(name) || level >= 128) {
                    if (!is_atom(name))
                        pl_type(p, "atom", name);
                    else if (!file_name(name))
                        pl_domain(p, "source_sink", name);
                    else
                        pl_error(p, "resource_error", "include_depth", NULL);
                    diagnostic(p, in);
                    return 2;
                }
                Name slash = strrchr(in->origin, '/');
                size_t len =
                    slash && pl_name(name)[0] != '/' ? (size_t)(slash - in->origin + 1) : 0;
                char *path = pl_raw(p->heap, len + strlen(pl_name(name)) + sizeof(".pl"));
                memcpy(path, in->origin, len);
                strcpy(path + len, pl_name(name));
                FILE *file = fopen(path, "r");
                if (!file && errno == ENOENT) {
                    const char *separator = strrchr(path, '/');
                    if (!strchr(separator ? separator + 1 : path, '.')) {
                        strcat(path, ".pl");
                        file = fopen(path, "r");
                    }
                }
                if (!file) {
                    fprintf(p->err, "cannot open %s: %s\n", path, strerror(errno));
                    return 2;
                }
                p->opening = file;
                Input nested = {.file = file, .origin = intern(p, path), .line = 1};
                bool include = has(d, "include", 1);
                bool seen = seen_source(p, file);
                p->opening = NULL;
                int rc = 0;
                if (include)
                    rc = load(p, &nested, level + 1, unit, false);
                else if (!seen)
                    rc = load_unit(p, &nested, level + 1);
                fclose(file);
                if (rc)
                    return rc;
            } else {
                if (p->strict && !has(d, "op", 3) && !has(d, "char_conversion", 2) &&
                    !has(d, "set_prolog_flag", 2)) {
                    pl_error(p, "syntax_error", "directive", NULL);
                    diagnostic(p, in);
                    return 2;
                }
                int rc = source_goal(p, d, query);
                if (rc >= 2 || p->halt)
                    return rc;
                if (rc == 1)
                    fprintf(p->err, "%s:%u: warning: directive failed\n", in->origin, in->line);
            }
        } else if (!source_clause(p, unit, t)) {
            diagnostic(p, in);
            return 2;
        }
        pl_prune(p, 0);
        p->active = false;
        p->run.vars.len = 0;
        pl_reset(p, m);
    }
    return p->exit_code;
}

static int initializers(Pl *p, Unit *unit) {
    for (Init *i = unit->first; i && !p->halt; i = i->next) {
        Mark saved = mark(p);
        int rc = source_goal(p, pl_copy(p, p->heap, i->term, false), false);
        if (rc)
            return rc;
        p->active = false;
        pl_prune(p, 0);
        pl_reset(p, saved);
    }
    return p->exit_code;
}
/* Each included file has a guard so control returns to the caller
 * that owns its stream, including when a nested reader runs out of space. */
static int load(Pl *p, Input *in, unsigned level, Unit *unit, bool initialize) {
    PlGuard guard;
    pl_enter(p, &guard);
    int result;
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        diagnostic(p, in);
        result = 2;
    } else {
        result = sentences(p, in, level, unit);
        if (!result && initialize)
            result = initializers(p, unit);
    }
    pl_leave(&guard);
    return result;
}
static int load_unit(Pl *p, Input *in, unsigned level) {
    Unit unit = {0};
    int result = load(p, in, level, &unit, true);
    cetta_u64_index_free(&unit.index);
    free(unit.flags);
    return result;
}
int cetta_prolog_load(Pl *p, const char *path, const char *text) {
    if (p->active)
        return 2;
    cetta_prolog_close(p);
    Input in = {.origin = path ? path : "<source>", .text = text, .line = 1};
    if (!text) {
        in.file = path ? fopen(path, "r") : NULL;
        if (!in.file) {
            fprintf(p->err, "cannot read Prolog file: %s\n", strerror(errno));
            return 2;
        }
    }
    int result = load_unit(p, &in, 0);
    if (in.file)
        fclose(in.file);
    if (result != 3)
        cetta_prolog_close(p);
    return result;
}
static int read_query(Pl *p, Input *in, bool single) {
    if (p->active)
        return 2;
    /* The REPL closes each query before returning to the prompt. */
    if (single)
        cetta_prolog_close(p);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_keep(p->run.vars.items);
        pl_memory_fault(p, &guard);
        p->active = false;
    } else {
        Term *goal = pl_read(p, in, &p->run.vars);
        pl_keep(p->run.vars.items);
        if (single && !p->error) {
            if (!goal)
                pl_error(p, "syntax_error", "empty_query", NULL);
            else {
                Vars extra = {0};
                Term *more = pl_read(p, in, &extra);
                pl_drop(extra.items);
                if (more)
                    pl_error(p, "syntax_error", "extra_input", NULL);
            }
        }
        if (!p->error && goal && (single || !has(goal, "end_of_file", 0))) {
            Term *query = has(goal, "?-", 1) ? arg(goal, 0) : goal;
            if (!pl_open_parsed(p, query))
                pl_begin(p, query);
        }
    }
    pl_leave(&guard);
    return p->error && !p->active ? 2 : 0;
}
int cetta_prolog_query(Pl *p, const char *text) {
    Input in = {.text = text, .line = 1, .origin = "<query>"};
    CettaTermDomainScope scope = {0};
    if (p->symbols != g_symbols && !cetta_term_domain_enter(p->domain, &scope))
        return 2;
    int status = read_query(p, &in, true);
    cetta_term_domain_leave(&scope);
    return status;
}
static int repl(Pl *p) {
    bool interactive = isatty(fileno(p->user_in->file));
    Input *in = &p->user_in->input;
    while (!p->halt) {
        if (interactive) {
            fputs("?- ", stdout);
            fflush(stdout);
        }
        if (read_query(p, in, false)) {
            diagnostic(p, in);
            cetta_prolog_close(p);
            continue;
        }
        if (!p->active)
            break;
        int rc = run(p, true, interactive);
        if (rc == 3)
            return rc;
        cetta_prolog_close(p);
    }
    return p->exit_code;
}
int cetta_prolog_cli(const char *file, const char *source, const char *query, int interactive,
                     int64_t budget, CettaProfileId profile) {
    Pl *p = cetta_prolog_new(stdin, stdout, stderr, profile);
    if (!p)
        return 2;
    CettaTermDomainScope scope = {0};
    if (!cetta_term_domain_enter(p->domain, &scope)) {
        cetta_prolog_free(p);
        return 2;
    }
    p->budget = budget;
    int rc = file || source ? cetta_prolog_load(p, file, source) : 0;
    if (!rc && !p->halt && query) {
        Input in = {.text = query, .line = 1, .origin = "<query>"};
        rc = read_query(p, &in, true);
        if (rc)
            diagnostic(p, &in);
        else
            rc = run(p, true, false);
    }
    if (!rc && !p->halt && interactive)
        rc = repl(p);
    cetta_term_domain_leave(&scope);
    cetta_prolog_free(p);
    return rc;
}
