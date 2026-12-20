#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include "petta_runtime.h"
#include "foreign.h"
#include "binding/frame_schema.h"
#include "src/library.h"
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
    if (profile != CETTA_PROFILE_PROLOG_ISO && profile != CETTA_PROFILE_PROLOG_ISO_STRICT &&
        profile != CETTA_PROFILE_PROLOG_SWI)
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
    p->profile = profile;
    if (pl_swi(p))
        p->extension = pl_swi_builtin;
    p->strict = profile == CETTA_PROFILE_PROLOG_ISO_STRICT;
    p->lists.nil_is_term = pl_swi(p);
    p->lists.cell = symbol_try_intern_cstr(p->symbols, pl_swi(p) ? "[|]" : ".");
    p->lists.nil = symbol_try_intern_cstr(p->symbols, "[]");
    if (!p->lists.cell || !p->lists.nil)
        pl_exhausted();
    p->list_cons = symbol_bytes(p->symbols, p->lists.cell);
    p->list_nil = symbol_bytes(p->symbols, p->lists.nil);
    p->fact = (Code){.op = SUCCEED, .term = pl_constant(p, "true")};
    p->conversion = true;
    p->double_quotes = intern(p, profile == CETTA_PROFILE_PROLOG_SWI ? "string" : "codes");
    /* Construct this once, before a query can exhaust its workspace. */
    pl_error(p, "resource_error", "memory", NULL);
    p->memory_error = pl_copy(p, &p->db, p->error, false);
    p->error = NULL;
    arena_reset(p->heap, (ArenaMark){0});
    p->unknown = intern(p, "error");
    p->debug = intern(p, "off");
    p->budget = -1;
    cetta_wall_time(&p->statistics.started);
    p->statistics.last_wall = p->statistics.started;
    p->autoload_enabled = true;
    p->err = err;
    p->in = p->user_in = standard(p, in, "user_input", "read");
    p->out = p->user_out = standard(p, out, "user_output", "append");
    standard(p, err, "user_error", "append");
    pl_operators(p);
    p->atom_epoch = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
    if (!pl_space_new(p))
        pl_exhausted();
    pl_leave(&guard);
    return p;
}
void pl_free_execution(Pl *p) {
    pl_finish_query(p);
    pl_prune(p, 0);
    pl_free_delays(p);
    pl_drop(p->run.vars.items);
    free(p->labels.items);
    if (p->globals) {
        pl_forget_updates(p->globals);
        free(p->globals->history);
        if (p->globals->transfer)
            arena_free(p->globals->transfer);
    }
    free(p->run.choices);
    free(p->run.trail);
    pl_free_collections(p);
    pl_tables_free(p);
    pl_close_scan(p);
    pl_free_index(p);
    arena_free(p->saved);
    arena_free(p->heap);
}
void cetta_prolog_free(Pl *p) {
    if (!p)
        return;
    pl_recall(p);
    pl_free_execution(p);
    PL_OBSERVE_FREE(p);
    pl_host_free(p);
    for (Stream *s = p->streams; s; s = s->next)
        if (s->file && !s->standard)
            fclose(s->file);
    free(p->name_symbols);
    free(p->journal.items);
    if (p->random_state)
        cetta_petta_runtime_state_free(p->random_state);
    pl_space_free(p);
    pl_release_older(p, 0);
    arena_free(&p->clauses->arena);
    free(p->clauses);
    arena_free(&p->db);
    arena_free(&p->scratch);
    bindings_frame_schema_release(p->reader_schema);
    if (p->python)
        cetta_foreign_runtime_free(p->python);
    cetta_native_memory_release(p->recovery);
    cetta_term_domain_release(p->domain);
    free(p);
}
void cetta_prolog_close(Pl *p) {
    pl_recall(p);
    pl_finish_query(p);
    PL_OBSERVE_END(p);
    pl_free_delays(p);
    pl_close_scan(p);
    pl_prune(p, 0);
    p->labels.count = 0;
    /* A failed query has no root alternative to undo its last
     * variable bindings. Preserve only non-backtrackable writes. */
    if (p->globals && p->run.finished && (p->run.failed || p->error)) {
        Mark released = mark(p);
        released.trail = 0;
        released.assignments = 0;
        pl_reset(p, released);
    }
    p->run.trailed = p->run.vars.len = 0;
    p->context = NULL;
    p->context_arity = 0;
    p->run.todo = NULL;
    p->run.snapshot = NULL;
    p->active = false;
    p->error = NULL;
    p->run.projection = NULL;
    arena_reset(p->saved, (ArenaMark){0});
    pl_save_globals(p);
    arena_reset(&p->scratch, pl_scratch_floor(p));
    pl_release_older(p, p->borrowed_epoch);
    if (pl_reclaim_due(p)) {
        PlGuard guard;
        pl_enter(p, &guard);
        if (!setjmp(guard.jump))
            pl_collect_clauses(p, p->borrowed_epoch);
        else {
            pl_discard_build(p);
            arena_reset(p->heap, p->globals ? p->globals->frozen.heap : (ArenaMark){0});
            arena_reset(&p->scratch, pl_scratch_floor(p));
        }
        pl_leave(&guard);
    }
}
static void diagnostic(Pl *p, Input *in) {
    if (p->deferring)
        return;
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
/* A caller asks for every answer, for one answer per request, or for
 * the first answer only. Whether answers are shown is a separate choice.
 * Neither decides which implementation executes the goal. */
typedef enum { ALL_ANSWERS, ON_REQUEST, FIRST_ANSWER } Request;

static int run(Pl *p, Request request, bool show) {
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
            if (show) {
                fputs("false.\n", stdout);
                fflush(stdout);
            }
            return any ? 0 : 1;
        case PL_ANSWER:
            if (show && !display_answer(p))
                return 2;
            /* The machine has already committed to this answer. */
            if (request == FIRST_ANSWER)
                return 0;
            if (request == ON_REQUEST) {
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
            } else if (show)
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
    Name module;
    Name test_unit, outer_module, origin;
    CettaU64Index index;
    uint8_t *flags;
    size_t count, capacity;
    /* The unit comes from CeTTa's library directory. */
    bool library;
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
    if (pl_is_cell(p, x) || pl_is_nil(p, x)) {
        Term **indicators;
        size_t count;
        if (!pl_items(p, x, false, &indicators, &count))
            return false;
        for (size_t i = 0; i < count; i++) {
            if (!pl_swi(p) && !has(indicators[i], "/", 2))
                return pl_type(p, "predicate_indicator", indicators[i]);
            if (!declaration(p, u, indicators[i], kind))
                return false;
        }
        return true;
    }
    if (has(x, ",", 2))
        return declaration(p, u, arg(x, 0), kind) && declaration(p, u, arg(x, 1), kind);
    if (u->module && !has(x, ":", 2))
        x = binary(p, ":", atom(p, u->module), x);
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
    if (pl_swi(p) && kind == MULTIFILE)
        pred->multifile = true;
    return true;
}

static bool source_clause(Pl *p, Unit *u, Term *term) {
    if (pl_swi(p) && has(term, "-->", 2)) {
        term = pl_expand_dcg(p, term);
        if (!term)
            return false;
    }
    Term *head = has(term, ":-", 2) ? arg(term, 0) : term;
    if (u->test_unit && has(head, "test", 1)) {
        Term *test = binary(p, "test", arg(head, 0), nil(p));
        term = head == term ? test : binary(p, ":-", test, arg(term, 1));
        head = test;
    }
    if (u->module)
        term = binary(p, ":", atom(p, u->module), term);
    if (!p->strict || pl_tag(head) != FUNCTOR)
        return pl_add(p, term, false, PL_SOURCE);
    Pred *pred = pl_pred(p, pl_name(head), pl_arity(head), true);
    if (pred == u->previous)
        return pl_add(p, term, false, PL_SOURCE);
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
    if (!pl_add(p, term, false, PL_SOURCE))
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
    Name module, origin;
    struct PlSource *next;
} Source;

/* File identity is independent of spelling. Record it before entering the
 * source so a recursive ensure_loaded sees the active load. */
static Source *find_source(Pl *p, FILE *file, bool record) {
    struct stat s;
    if (fstat(fileno(file), &s))
        return NULL;
    for (Source *f = p->files; f; f = f->next)
        if (f->device == s.st_dev && f->inode == s.st_ino)
            return f;
    if (!record)
        return NULL;
    Source *f = pl_raw(&p->db, sizeof(*f));
    *f = (Source){.device = s.st_dev, .inode = s.st_ino, .next = p->files};
    p->files = f;
    return f;
}
/* Every parsed goal starts here. Only the goal and its inputs decide
 * whether a shared activation can run it. A first-answer request
 * commits on the same machine in either representation. A query keeps
 * the reader's names for display. Any other goal has no names to show
 * and never inherits those of an earlier query. */
static void prepare_goal(Pl *p, Term *goal, bool first, bool named) {
    if (!named)
        p->run.vars.len = 0;
    if (!pl_open_parsed(p, goal, NULL, first, !named))
        pl_begin(p, goal, first);
}

/* A source goal can run arbitrarily long. Preserve the reader's term,
 * its query variables and the pending initializers across collection.
 * A ?- query enumerates and shows its answers. A directive or an
 * initializer asks for its first answer and shows nothing. */
static int source_goal(Pl *p, Term *goal, PlEntryKind kind) {
    if (p->deferring) {
        /* Reader settings affect the very next sentence. User code goes
         * on the caller's continuation and spends its ordinary budget. */
        if (has(goal, "op", 3) || has(goal, "set_prolog_flag", 2) ||
            has(goal, "char_conversion", 2)) {
            Goal action = {.op = CALL, .term = goal};
            bool found = false;
            return pl_builtin(p, &action, &found) && found ? 0 : 2;
        }
        Init *i = pl_alloc(p->saved, sizeof(*i));
        i->term = pl_copy(p, p->saved, goal, false);
        i->next = p->pending_init;
        p->pending_init = i;
        return 0;
    }
    bool query = kind == PL_ENTRY_QUERY;
    ArenaMark saved = arena_mark(p->saved);
    PL_OBSERVE_BEGIN(p, kind, goal);
    prepare_goal(p, goal, !query, query);
    p->load_mark = mark(p);
    int rc = run(p, query ? ALL_ANSWERS : FIRST_ANSWER, query);
    if (p->globals && !rc && !query)
        pl_finish_assignments(p->globals, p->load_mark.assignments, true);
    if (rc != 3) {
        PL_OBSERVE_END(p);
        pl_close_scan(p);
        p->run.projection = NULL;
        if (!p->error)
            arena_reset(p->saved, saved);
    }
    return rc;
}
static int load_unit(Pl *p, Input *in, unsigned level, bool library);
static int load(Pl *p, Input *in, unsigned level, Unit *unit, bool initialize);
static bool meta_declaration(Pl *p, Unit *u, Term *d) {
    if (has(d, ",", 2))
        return meta_declaration(p, u, arg(d, 0)) && meta_declaration(p, u, arg(d, 1));
    if (pl_tag(d) != FUNCTOR)
        return pl_type(p, "callable", d);
    uint64_t mask = 0;
    for (unsigned i = 0; i < pl_arity(d); i++) {
        Term *a = arg(d, i);
        if (has(a, "?", 0) || has(a, "+", 0) || has(a, "-", 0) || has(a, "@", 0))
            continue;
        if (!(has(a, ":", 0) || has(a, "//", 0) || (pl_tag(a) == INTEGER && pl_i64(a) >= 0)))
            return pl_domain(p, "meta_argument_specifier", a);
        if (i >= 64)
            return pl_error(p, "representation_error", "max_arity", NULL);
        mask |= UINT64_C(1) << i;
    }
    Pred *pred = pl_pred_in(p, u->module, pl_name(d), pl_arity(d), true);
    pred->meta_arguments = mask;
    return true;
}
static bool module_header(Pl *p, Unit *unit, Source *source, Term *d) {
    Term *name = arg(d, 0), **exports;
    size_t n;
    if (!is_atom(name))
        return pl_type(p, "atom", name);
    if (unit->module || has(name, "user", 0))
        return pl_permission(p, "redefine", "module", name);
    if (!pl_items(p, arg(d, 1), false, &exports, &n))
        return false;
    unit->module = pl_name(name);
    if (source)
        source->module = unit->module;
    if (unit->library)
        pl_remember_library_module(p, unit->module);
    for (size_t i = 0; i < n; ++i) {
        Pred *pred = pl_by_indicator(p, binary(p, ":", name, exports[i]), true);
        if (!pred)
            return false;
        pred->exported = true;
    }
    return true;
}

static bool import_module(Pl *p, Unit *unit, Name module, Term *spec, Term *selection) {
    if (!module)
        return pl_domain(p, "module_file", spec);
    if (module == unit->module)
        return true;
    bool except = selection && has(selection, "except", 1);
    Term **items;
    size_t count = 0;
    if (selection && !pl_items(p, except ? arg(selection, 0) : selection, false, &items, &count))
        return false;
    Pred **selected = pl_raw(p->heap, (count + 1) * sizeof(*selected));
    for (size_t i = 0; i < count; ++i) {
        Term *key = binary(p, ":", atom(p, module), items[i]);
        Pred *pred = pl_by_indicator(p, key, false);
        if (!pred || !pred->exported)
            return p->error ? false : pl_error(p, "existence_error", "exported_procedure", key);
        selected[i] = pred;
    }
    /* Resolve one predicate identity in both modules. In particular
     * importing a dynamic relation does not copy its occurrences. */
    for (size_t i = 0; i < PL_PRED_BUCKETS; ++i)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next) {
            if (pred->module != module || !pred->exported)
                continue;
            bool listed = false;
            for (size_t k = 0; k < count; ++k)
                listed |= selected[k] == pred;
            if (selection && listed == except)
                continue;
            Pred *alias = pl_pred_in(p, unit->module, pred->name, pred->arity, true);
            Pred *definition = pred->imported ? pred->imported : pred;
            if (alias->defined && alias->imported != definition) {
                /* As in SWI-Prolog, use_module/1 imports weakly: an existing
                 * local definition stays. A selected import is a name clash. */
                Name target = unit->module ? unit->module : "user";
                if (!selection && !alias->imported) {
                    fprintf(p->err,
                            "warning: local definition of %s:%s/%u overrides weak import from %s\n",
                            target, pred->name, pred->arity, module);
                    continue;
                }
                return pl_permission_term(p, unary(p, "import_into", atom(p, target)),
                                          "procedure",
                                          binary(p, ":", atom(p, module),
                                                 pl_indicator(p, pred->name, pred->arity)));
            }
            if (alias->imported != definition)
                alias->weak = !selection;
            else if (selection)
                alias->weak = false;
            alias->imported = definition;
            alias->defined = true;
        }
    return true;
}

/* Library specifications resolve within CeTTa's library directory.
 * Ordinary relative sources resolve beside the file that requested them. */
Name pl_library_name(Pl *p, Term *spec, unsigned depth) {
    if (depth > 64)
        return NULL;
    if (has(spec, "/", 2)) {
        Name left = pl_library_name(p, arg(spec, 0), depth + 1);
        Name right = pl_library_name(p, arg(spec, 1), depth + 1);
        if (!left || !right)
            return NULL;
        size_t n = strlen(left) + strlen(right) + 2;
        char *joined = pl_raw(p->heap, n);
        snprintf(joined, n, "%s/%s", left, right);
        return joined;
    }
    if (!file_name(spec) || !*pl_name(spec) || strchr(pl_name(spec), '/') || has(spec, ".", 0) ||
        has(spec, "..", 0))
        return NULL;
    return pl_name(spec);
}
static FILE *open_source(Pl *p, Name origin, Name name, bool lib, Input *nested) {
    Name slash = strrchr(origin, '/');
    size_t length = lib                       ? strlen(p->library_root)
                    : slash && name[0] != '/' ? (size_t)(slash - origin + 1)
                                              : 0;
    char *path = pl_raw(p->heap, length + strlen(name) + sizeof(".pl"));
    memcpy(path, lib ? p->library_root : origin, length);
    strcpy(path + length, name);
    FILE *file = fopen(path, "r");
    /* A unit can have a subdirectory of the same name. On systems
     * where opening the directory succeeds, try the source suffix
     * before handing the stream to the reader. */
    struct stat st;
    if (file && !fstat(fileno(file), &st) && S_ISDIR(st.st_mode)) {
        fclose(file);
        file = NULL;
        errno = EISDIR;
    }
    if (!file && (errno == ENOENT || errno == EISDIR)) {
        const char *separator = strrchr(path, '/');
        if (!strchr(separator ? separator + 1 : path, '.')) {
            strcat(path, ".pl");
            file = fopen(path, "r");
        }
    }

    nested->origin = path;
    if (file) {
        p->opening = file;
        *nested = (Input){.file = file, .origin = intern(p, path), .line = 1};
    }
    return file;
}

static int load_request(Pl *p, Input *in, unsigned level, Unit *unit, Term *d, Term *spec) {
    bool include = has(d, "include", 1);
    bool use = has(d, "use_module", 1) || has(d, "use_module", 2);
    if (pl_swi(p) && has(d, "load_files", 2)) {
        Term **items, *ref = NULL;
        size_t n;
        if (!pl_items(p, arg(d, 1), false, &items, &n))
            return 2;
        for (size_t i = 0; i < n; ++i) {
            if (has(items[i], "stream", 1))
                ref = arg(items[i], 0);
            else {
                if (pl_tag(items[i]) == VARIABLE)
                    pl_instantiation(p);
                else
                    pl_domain(p, "load_option", items[i]);
                return 2;
            }
        }
        if (ref) {
            Stream *stream = pl_select_stream(p, ref, true, 0);
            if (!stream)
                return 2;
            Name origin = pl_as_text(p, spec);
            if (!origin)
                return 2;
            Name old = stream->input.origin;
            stream->input.origin = intern(p, origin);
            int rc = load_unit(p, &stream->input, level + 1, false);
            stream->input.origin = old;
            return rc;
        }
    }
    if (pl_swi(p) && !include && (pl_is_cell(p, spec) || pl_is_nil(p, spec))) {
        size_t n;
        Term **items;
        if (!pl_items(p, spec, false, &items, &n))
            return 2;
        for (size_t i = 0; i < n; ++i) {
            if (pl_is_cell(p, items[i])) {
                pl_type(p, "source_sink", items[i]);
                return 2;
            }
            int rc = load_request(p, in, level, unit, d, items[i]);
            if (rc)
                return rc;
        }
        return 0;
    }
    bool lib = pl_swi(p) && has(spec, "library", 1);
    Name name = lib                                           ? pl_library_name(p, arg(spec, 0), 0)
                : file_name(spec)                             ? pl_name(spec)
                : pl_swi(p) && pl_tag(spec) == PL_TEXT_STRING ? pl_as_text(p, spec)
                                                              : NULL;
    if (name && strstr(name, "\xc0\x80"))
        name = NULL;
    if (!name || level >= 128 || (lib && !p->library_root)) {
        if (level >= 128)
            pl_error(p, "resource_error", "include_depth", NULL);
        else if (lib)
            pl_error(p, "existence_error", "source_sink", spec);
        else if (!is_atom(spec))
            pl_type(p, "atom", spec);
        else
            pl_domain(p, "source_sink", spec);
        return 2;
    }
    if (use && lib && pl_arity(d) == 1 && !unit->module) {
        if (!strcmp(name, "readutil")) {
            p->libraries |= PL_READUTIL;
            return 0;
        }
        if (!strcmp(name, "pcre") && pl_host_arity("re_replace", 0) == 4) {
            p->libraries |= PL_PCRE;
            return 0;
        }
    }
    Input nested = {0};
    FILE *file = open_source(p, in->origin, name, lib, &nested);
    if (!file) {
        if (pl_swi(p))
            pl_error(p, "existence_error", "source_sink", spec);
        else
            fprintf(p->err, "cannot open %s: %s\n", nested.origin, strerror(errno));
        return 2;
    }
    Source *source = find_source(p, file, false);
    p->opening = NULL;
    int rc = 0;
    if (include)
        rc = load(p, &nested, level + 1, unit, false);
    else if (!source || (pl_swi(p) && (has(d, "consult", 1) || has(d, "load_files", 2))))
        rc = load_unit(p, &nested, level + 1, lib);
    if (!source && !rc)
        source = find_source(p, file, false);
    fclose(file);
    if (!rc && use &&
        !import_module(p, unit, source ? source->module : NULL, spec,
                       pl_arity(d) == 2 ? arg(d, 1) : NULL))
        return 2;
    return rc;
}
/* Autoload declarations remember their lexical origin. A declaration
 * without a selection consults the module header only when a missing
 * predicate actually needs resolution. */
typedef struct PlAutoload {
    struct PlAutoload *next;
    Name module, origin;
    Term *spec, *exports;
    bool explicit;
} Autoload;

static bool declares(Pl *p, Term *exports, Name name, unsigned arity) {
    for (Term *l = exports; l && pl_is_cell(p, l); l = arg(l, 1)) {
        Term *pi = arg(l, 0);
        if (!has(pi, "/", 2) && !has(pi, "//", 2))
            continue;
        Term *n = arg(pi, 0), *a = arg(pi, 1);
        if (is_atom(n) && pl_name(n) == name && pl_tag(a) == INTEGER &&
            pl_i64(a) == (int64_t)arity - (has(pi, "//", 2) ? 2 : 0))
            return true;
    }
    return false;
}

bool pl_auto_declared(Pl *p, Name module, Name name, unsigned arity) {
    for (Autoload *a = p->autoload; a; a = a->next)
        if (a->module == module && a->explicit && declares(p, a->exports, name, arity))
            return true;
    return false;
}

static bool autoload_declaration(Pl *p, Input *in, unsigned level, Unit *u, Term *d) {
    Term *spec = arg(d, 0), *selection = pl_arity(d) == 2 ? arg(d, 1) : NULL;
    if (!p->autoload_enabled) {
        Term *use =
            selection ? binary(p, "use_module", spec, selection) : unary(p, "use_module", spec);
        return load_request(p, in, level, u, use, spec) == 0;
    }
    if (selection) {
        Term **items;
        size_t n;
        if (!pl_items(p, selection, false, &items, &n))
            return false;
        for (size_t i = 0; i < n; ++i) {
            Term *pi = items[i];
            if (!(has(pi, "/", 2) || has(pi, "//", 2)) || !is_atom(arg(pi, 0)) ||
                pl_tag(arg(pi, 1)) != INTEGER || pl_i64(arg(pi, 1)) < 0 ||
                pl_i64(arg(pi, 1)) > PL_MAX_ARITY)
                return pl_type(p, "predicate_indicator", pi);
            unsigned k = (unsigned)pl_i64(arg(pi, 1)) + (has(pi, "//", 2) ? 2 : 0);
            if (pl_auto_declared(p, u->module, pl_name(arg(pi, 0)), k))
                return pl_permission(p, "redefine", "autoload", pi);
        }
    }
    Autoload *a = pl_alloc(&p->db, sizeof(*a));
    a->origin = intern(p, in->origin);
    a->module = u->module;
    a->spec = pl_copy(p, &p->db, spec, false);
    a->explicit = selection != NULL;
    if (selection)
        a->exports = pl_copy(p, &p->db, selection, false);
    Autoload **end = &p->autoload;
    while (*end)
        end = &(*end)->next;
    *end = a;
    return true;
}

static bool discover(Pl *p, Autoload *a) {
    bool lib = has(a->spec, "library", 1);
    Name name = lib                  ? pl_library_name(p, arg(a->spec, 0), 0)
                : file_name(a->spec) ? pl_name(a->spec)
                                     : NULL;
    Input in = {0};
    FILE *file =
        name && (!lib || p->library_root) ? open_source(p, a->origin, name, lib, &in) : NULL;
    if (!file)
        return false;
    Vars vars = {0};
    Term *header = pl_read(p, &in, &vars);
    pl_drop(vars.items);
    fclose(file);
    p->opening = NULL;
    if (!header || !has(header, ":-", 1) || !has(arg(header, 0), "module", 2))
        return false;
    Term *exports = arg(arg(header, 0), 1);
    if (!pl_items(p, exports, false, NULL, NULL))
        return false;
    a->exports = pl_copy(p, &p->db, exports, false);
    return true;
}

/* Source elaboration shares the session's database and operator state.
 * A running goal loads a unit without recursively starting a new cursor,
 * resetting its choices or losing its cut. The unit's directives and
 * initializers wait as copies in the saved arena, latest first, to run
 * as first-answer calls ahead of the rest of the goal. */
static bool load_pending(Pl *p, Name module, Name origin, Term *d, Init **pending) {
    Unit u = {.module = module};
    Input in = {.origin = origin};
    PlGuard guard;
    pl_enter(p, &guard);
    p->deferring = true;
    p->pending_init = NULL;
    int rc;
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        rc = 2;
    } else
        rc = load_request(p, &in, 0, &u, d, arg(d, 0));
    p->deferring = false;
    *pending = p->pending_init;
    p->pending_init = NULL;
    pl_leave(&guard);
    cetta_u64_index_free(&u.index);
    free(u.flags);
    return !rc && !p->error;
}
/* A goal running on cells stacks them as once/1 calls. */
static bool load_into_query(Pl *p, Goal *g, Name module, Name origin, Term *d, bool retry) {
    ArenaMark saved = arena_mark(p->saved);
    Init *pending;
    if (!load_pending(p, module, origin, d, &pending))
        return false;
    Goal *next = retry ? g : g->next;
    for (Init *i = pending; i; i = i->next) {
        PL_OBSERVE(p, PL_SEEN_NESTED_CELL);
        next = pl_goal(p, CALL, unary(p, "once", pl_copy(p, p->heap, i->term, false)), next,
                       g->handler, g->cut);
    }
    arena_reset(p->saved, saved);
    p->run.todo = next;
    return true;
}

static Name load_origin(Pl *p) {
    return p->source_origin ? p->source_origin : "<query>";
}
bool pl_load_goal(Pl *p, Goal *g, Term *d) {
    return load_into_query(p, g, NULL, load_origin(p), d, false);
}
/* A goal running in a shared activation loads a unit. Its directives and
 * initializers come back in source order. They stay valid until
 * pl_end_load releases them. */
bool pl_begin_load(Pl *p, Term *d, Term ***goals, size_t *n, ArenaMark *mark) {
    *mark = arena_mark(p->saved);
    *goals = NULL;
    *n = 0;
    Init *pending;
    if (!load_pending(p, NULL, load_origin(p), d, &pending))
        return false;
    for (Init *i = pending; i; i = i->next)
        ++*n;
    *goals = *n ? pl_raw(p->saved, *n * sizeof(**goals)) : NULL;
    size_t k = *n;
    for (Init *i = pending; i; i = i->next)
        (*goals)[--k] = i->term;
    return true;
}
void pl_end_load(Pl *p, ArenaMark mark) {
    arena_reset(p->saved, mark);
}

/* The autoload declaration in MODULE that provides NAME/ARITY, if any. */
static Autoload *providing(Pl *p, Name module, Name name, unsigned arity) {
    for (int pass = 1; pass >= 0; --pass) {
        for (Autoload *a = p->autoload; a; a = a->next) {
            if (a->module != module || a->explicit != pass)
                continue;
            if (!a->exports && !discover(p, a)) {
                if (p->error)
                    return NULL;
                continue;
            }
            if (declares(p, a->exports, name, arity))
                return a;
        }
    }
    return NULL;
}
static Term *autoload_request(Pl *p, Autoload *a, Name name, unsigned arity) {
    return binary(p, "use_module", a->spec, cons(p, pl_indicator(p, name, arity), nil(p)));
}
static bool provided(Pl *p, Name module, Name name, unsigned arity) {
    Pred *pred = pl_pred_in(p, module, name, arity, false);
    return (pred && pred->defined) ||
           pl_error(p, "existence_error", "procedure", pl_indicator(p, name, arity));
}
bool pl_auto_call(Pl *p, Goal *g, Name module, Name name, unsigned arity) {
    Autoload *a = providing(p, module, name, arity);
    /* As SWI-Prolog's autoload index does, user's declarations also load
     * into another module whose own declarations do not provide it. */
    if (!a && module && !p->error)
        a = providing(p, NULL, name, arity);
    if (!a)
        return false;
    if (!load_into_query(p, g, module, a->origin, autoload_request(p, a, name, arity), true))
        return false;
    return provided(p, module, name, arity);
}
/* The same lazy load for an unqualified call in a shared activation:
 * 0 when no declaration provides the predicate, 1 after loading it, with
 * the loaded unit's goals as for pl_begin_load, and -1 when the load
 * fails. The call is to be retried after those goals. */
int pl_begin_autoload(Pl *p, Name name, unsigned arity, Term ***goals, size_t *n,
                      ArenaMark *mark) {
    *mark = arena_mark(p->saved);
    *goals = NULL;
    *n = 0;
    Autoload *a = providing(p, NULL, name, arity);
    if (!a)
        return p->error ? -1 : 0;
    Init *pending;
    if (!load_pending(p, NULL, a->origin, autoload_request(p, a, name, arity), &pending) ||
        !provided(p, NULL, name, arity))
        return -1;
    for (Init *i = pending; i; i = i->next)
        ++*n;
    *goals = *n ? pl_raw(p->saved, *n * sizeof(**goals)) : NULL;
    size_t k = *n;
    for (Init *i = pending; i; i = i->next)
        (*goals)[--k] = i->term;
    return 1;
}
bool pl_auto_reflection(Pl *p, Goal *g, Term *t) {
    /* A reference already determines the occurrence. Its head and
     * module are output patterns, which can both be free. */
    if (has(t, "clause", 3) && pl_tag(arg(t, 2)) != VARIABLE)
        return false;
    Term *head = arg(t, 0);
    Name module = NULL;
    head = pl_strip_module(p, head, &module);
    if (!head || pl_tag(head) != FUNCTOR)
        return false;
    if (pl_reserved(p, pl_name(head), pl_arity(head)))
        return false;
    Pred *pred = pl_pred_in(p, module, pl_name(head), pl_arity(head), false);
    return (!pred || !pred->defined) && pl_auto_call(p, g, module, pl_name(head), pl_arity(head));
}

/* Program hooks survive the load arena. The CLI runs them after
 * command-line goals, then invokes only the last main declaration. */
static bool schedule_init(Pl *p, Unit *unit, Term *d) {
    Term *when = pl_arity(d) == 2 ? arg(d, 1) : NULL;
    if (when && !is_atom(when))
        return pl_type(p, "atom", when);
    Term *goal = pl_module_body(p, unit->module, arg(d, 0));
    if (!goal)
        return false;
    if (when && has(when, "main", 0)) {
        p->main_goal = pl_copy(p, &p->db, goal, false);
        return true;
    }
    bool program = when && has(when, "program", 0);
    if (when && !program && !has(when, "after_load", 0))
        return pl_domain(p, "initialization_type", when);
    Arena *pool = program ? &p->db : p->saved;
    Init *item = pl_alloc(pool, sizeof(*item));
    item->term = pl_copy(p, pool, goal, false);
    Init **first = program ? &p->startup : &unit->first;
    Init **last = program ? &p->last_startup : &unit->last;
    if (*last)
        (*last)->next = item;
    else
        *first = item;
    *last = item;
    return true;
}

/* A test unit is a lexical module. Ordinary clause reflection can then
 * enumerate the tests in source order without a second execution protocol. */
static bool test_boundary(Pl *p, Input *in, unsigned level, Unit *u, Term *d) {
    Term *name = arg(d, 0);
    if (!is_atom(name))
        return pl_type(p, "atom", name);
    if (has(d, "end_tests", 1)) {
        if (u->test_unit != pl_name(name))
            return pl_error(p, "existence_error", "test_unit", name);
        u->module = u->outer_module;
        u->test_unit = u->outer_module = NULL;
        return true;
    }
    if (u->test_unit)
        return pl_permission(p, "open", "test_unit", name);
    if (pl_arity(d) == 2 && !pl_is_nil(p, arg(d, 1)))
        return pl_domain(p, "test_unit_options", arg(d, 1));
    Term *library = unary(p, "library", atom(p, "plunit"));
    if (load_request(p, in, level, u, unary(p, "use_module", library), library))
        return false;
    size_t size = sizeof("plunit_") + strlen(pl_name(name));
    char *module = pl_raw(p->heap, size);
    snprintf(module, size, "plunit_%s", pl_name(name));
    u->test_unit = pl_name(name);
    u->outer_module = u->module;
    u->module = intern(p, module);
    Term *registration = binary(p, "unit_module", name, atom(p, module));
    return pl_add(p, binary(p, ":", atom(p, "plunit"), registration), false, PL_SOURCE);
}

static int sentences(Pl *p, Input *in, unsigned level, Unit *unit) {
    Source *source = in->file ? find_source(p, in->file, true) : NULL;
    if (pl_swi(p)) {
        if (in->file) {
            Name path = pl_absolute_path(p, NULL, in->origin);
            if (!path)
                return 2;
            in->origin = intern(p, path);
        }
        p->source_origin = intern(p, in->origin);
        if (!unit->origin)
            unit->origin = p->source_origin;
        p->source_unit = unit->origin;
        if (source) {
            /* The name can also survive replacement of the file itself. */
            Name previous = source->origin;
            for (Source *s = p->files; !previous && s; s = s->next)
                if (s->origin == p->source_origin) previous = s->origin;
            if (previous && !unit->library)
                pl_begin_reload(p, previous);
            source->origin = p->source_origin;
        }
        Name sep = strrchr(in->origin, '/');
        if (!sep)
            p->source_directory = intern(p, ".");
        else {
            size_t length = sep == in->origin ? 1 : (size_t)(sep - in->origin);
            char *dir = pl_raw(p->heap, length + 1);
            memcpy(dir, in->origin, length);
            dir[length] = 0;
            p->source_directory = intern(p, dir);
        }
    }
    while (!p->halt) {
        Mark m = mark(p);
        Vars vars = {0};
        Term *t = pl_read(p, in, &vars);
        p->source_line = in->term_line;
        bool query = t && !p->strict && has(t, "?-", 1);
        if (query && !p->deferring) {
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
            unsigned kind = (has(d, "dynamic", 1) || (pl_swi(p) && has(d, "thread_local", 1)))
                                ? DYNAMIC
                            : has(d, "multifile", 1)     ? MULTIFILE
                            : has(d, "discontiguous", 1) ? DISCONTIGUOUS
                                                         : 0;
            if (pl_swi(p) && has(d, "module", 2)) {
                if (!module_header(p, unit, source, d)) {
                    diagnostic(p, in);
                    return 2;
                }
            } else if (pl_swi(p) && (has(d, "begin_tests", 1) || has(d, "begin_tests", 2) ||
                                      has(d, "end_tests", 1))) {
                if (!test_boundary(p, in, level, unit, d)) {
                    diagnostic(p, in);
                    return 2;
                }
            } else if (pl_swi(p) && has(d, "table", 1)) {
                Term *indicator = arg(d, 0);
                if (unit->module)
                    indicator = binary(p, ":", atom(p, unit->module), indicator);
                if (!pl_table_declare(p, indicator, true)) {
                    diagnostic(p, in);
                    return 2;
                }
            } else if (pl_swi(p) && has(d, "meta_predicate", 1)) {
                if (!meta_declaration(p, unit, arg(d, 0))) {
                    diagnostic(p, in);
                    return 2;
                }
            } else if (kind) {
                if (!declaration(p, unit, arg(d, 0), kind)) {
                    diagnostic(p, in);
                    return 2;
                }
            } else if (has(d, "initialization", 1) || (pl_swi(p) && has(d, "initialization", 2))) {
                if (pl_arity(d) == 2 && has(arg(d, 1), "now", 0)) {
                    Term *goal = pl_module_body(p, unit->module, arg(d, 0));
                    if (!goal) {
                        diagnostic(p, in);
                        return 2;
                    }
                    int rc = source_goal(p, goal, PL_ENTRY_INITIALIZER);
                    if (rc || p->halt)
                        return rc;
                } else if (!schedule_init(p, unit, d)) {
                    diagnostic(p, in);
                    return 2;
                }
            } else if (pl_swi(p) && (has(d, "autoload", 1) || has(d, "autoload", 2))) {
                if (!autoload_declaration(p, in, level, unit, d)) {
                    diagnostic(p, in);
                    return 2;
                }
            } else if (has(d, "include", 1) || has(d, "ensure_loaded", 1) ||
                       (pl_swi(p) && (has(d, "use_module", 1) || has(d, "use_module", 2) ||
                                     has(d, "load_files", 2)))) {
                int rc = load_request(p, in, level, unit, d, arg(d, 0));
                if (rc) {
                    if (p->error)
                        diagnostic(p, in);
                    return rc;
                }
            } else {
                if (p->strict && !has(d, "op", 3) && !has(d, "char_conversion", 2) &&
                    !has(d, "set_prolog_flag", 2)) {
                    pl_error(p, "syntax_error", "directive", NULL);
                    diagnostic(p, in);
                    return 2;
                }
                if (unit->module && !(d = pl_module_body(p, unit->module, d))) {
                    diagnostic(p, in);
                    return 2;
                }
                int rc = source_goal(p, d, query ? PL_ENTRY_QUERY : PL_ENTRY_DIRECTIVE);
                if (rc >= 2 || p->halt)
                    return rc;
                if (rc == 1)
                    fprintf(p->err, "%s:%u: warning: directive failed\n", in->origin, in->line);
            }
        } else if (!source_clause(p, unit, t)) {
            diagnostic(p, in);
            return 2;
        }
        if (!p->deferring) {
            pl_prune(p, 0);
            p->active = false;
            p->run.vars.len = 0;
        }
        pl_reset(p, m);
    }
    return p->exit_code;
}

static int initializers(Pl *p, Unit *unit) {
    for (Init *i = unit->first; i && !p->halt; i = i->next) {
        Mark saved = mark(p);
        int rc = source_goal(p, pl_copy(p, p->heap, i->term, false), PL_ENTRY_INITIALIZER);
        if (rc)
            return rc;
        if (!p->deferring) {
            p->active = false;
            pl_prune(p, 0);
        }
        pl_reset(p, saved);
    }
    return p->exit_code;
}
/* Each included file has a guard so control returns to the caller
 * that owns its stream, including when a nested reader runs out of space. */
static int load(Pl *p, Input *in, unsigned level, Unit *unit, bool initialize) {
    PlGuard guard;
    Name directory = p->source_directory, origin = p->source_origin, owner = p->source_unit;
    unsigned line = p->source_line;
    struct PlReload *outer = p->reload;
    p->reload = NULL;
    pl_enter(p, &guard);
    int result;
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        diagnostic(p, in);
        result = 2;
    } else {
        result = sentences(p, in, level, unit);
        if (!result && initialize && unit->test_unit) {
            pl_error(p, "syntax_error", "end_tests", NULL);
            diagnostic(p, in);
            result = 2;
        }
        if (!result)
            pl_finish_reload(p);
        if (!result && initialize)
            result = initializers(p, unit);
    }
    pl_release_reload(p->reload);
    p->reload = outer;
    p->source_directory = directory;
    p->source_origin = origin;
    p->source_unit = owner;
    p->source_line = line;
    pl_leave(&guard);
    return result;
}
static int load_unit(Pl *p, Input *in, unsigned level, bool library) {
    Unit unit = {.library = library};
    int result = load(p, in, level, &unit, true);
    cetta_u64_index_free(&unit.index);
    free(unit.flags);
    return result;
}
int cetta_prolog_load(Pl *p, const char *path, const char *text) {
    if (p->active)
        return 2;
    cetta_prolog_close(p);
    PL_OBSERVE_LOAD(p, true);
    Input in = {.origin = path ? path : "<source>", .text = text, .line = 1};
    if (!text) {
        in.file = path ? fopen(path, "r") : NULL;
        if (!in.file) {
            fprintf(p->err, "cannot read Prolog file: %s\n", strerror(errno));
            return 2;
        }
    }
    int result = load_unit(p, &in, 0, false);
    if (in.file)
        fclose(in.file);
    if (result != 3)
        cetta_prolog_close(p);
    PL_OBSERVE_LOAD(p, false);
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
            PL_OBSERVE_BEGIN(p, PL_ENTRY_QUERY, query);
            prepare_goal(p, query, false, true);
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
        int rc = run(p, interactive ? ON_REQUEST : ALL_ANSWERS, true);
        if (rc == 3)
            return rc;
        cetta_prolog_close(p);
    }
    return p->exit_code;
}
static int startup_goal(Pl *p, Term *goal, PlEntryKind kind) {
    cetta_prolog_close(p);
    PlGuard guard;
    pl_enter(p, &guard);
    int rc;
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        rc = 2;
    } else {
        rc = source_goal(p, pl_copy(p, p->heap, goal, false), kind);
    }
    pl_leave(&guard);
    return rc;
}

/* Both source entry points use the same library catalog. The list
 * module is available by qualification before any unqualified import. */
int pl_swi_libraries(Pl *p, const char *root) {
    char path[PATH_MAX + sizeof("/lib/prolog/lists.pl")];
    if (!root || !*root)
        return 0;
    int n = snprintf(path, sizeof(path), "%s/lib/prolog/", root);
    if (n < 0 || (size_t)n + sizeof("lists.pl") > sizeof(path))
        return 2;
    SymbolId id = symbol_try_intern_cstr(p->symbols, path);
    if (!id)
        return 2;
    p->library_root = symbol_bytes(p->symbols, id);
    memcpy(path + n, "lists.pl", sizeof("lists.pl"));
    if (access(path, R_OK))
        return 0;
    return cetta_prolog_load(p, NULL,
        ":- use_module(library(lists), []). :- autoload(library(lists)). "
        ":- autoload(library(occurs)). :- autoload(library(terms)). "
        ":- autoload(library(apply)). :- autoload(library(pairs)). "
        ":- autoload(library(assoc)). :- autoload(library(gensym)). "
        ":- autoload(library(yall)). :- autoload(library(ordsets)). "
        ":- autoload(library(solution_sequences)).");
}

int cetta_prolog_cli(const char *executable, const char *file, const char *source,
                     const char *query, int interactive, int64_t budget, CettaProfileId profile,
                     int argc, char *const *argv) {
    Pl *p = cetta_prolog_new(stdin, stdout, stderr, profile);
    if (!p)
        return 2;
    CettaTermDomainScope scope = {0};
    if (!cetta_term_domain_enter(p->domain, &scope)) {
        cetta_prolog_free(p);
        return 2;
    }
    p->budget = budget;
    p->exclusive_writer = true;
    p->argc = argc;
    p->argv = argv;
    int rc = 0;
    char root[PATH_MAX];
    if (pl_swi(p) && cetta_library_root_for_exec_path(executable, root, sizeof root))
        rc = pl_swi_libraries(p, root);
    if (!rc && (file || source))
        rc = cetta_prolog_load(p, file, source);
    if (!rc && !p->halt && query) {
        Input in = {.text = query, .line = 1, .origin = "<query>"};
        rc = read_query(p, &in, true);
        if (rc)
            diagnostic(p, &in);
        else
            rc = run(p, ALL_ANSWERS, true);
    }
    for (Init *i = p->startup; !rc && !p->halt && i; i = i->next)
        rc = startup_goal(p, i->term, PL_ENTRY_INITIALIZER);
    if (!rc && !p->halt && p->main_goal)
        rc = startup_goal(p, p->main_goal, PL_ENTRY_MAIN);
    if (!rc && !p->halt && interactive)
        rc = repl(p);
    cetta_term_domain_leave(&scope);
    cetta_prolog_free(p);
    return rc;
}
