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

static void drop_loads(Pl *, const struct PlLoad *);
static void declare_hooks(Pl *);
static Stream *standard(Pl *p, FILE *f, Name alias, Name mode) {
    Stream *s = pl_alloc(&p->db, sizeof(*s));
    s->file = f;
    s->input.file = f;
    s->input.line = 1;
    s->id = ++p->stream_id;
    s->mode = intern(p, mode);
    s->eof_action = intern(p, "reset");
    s->encoding = intern(p, "utf8");
    s->standard = true;
    s->next = p->streams;
    p->streams = s;
    pl_name_stream(p, s, intern(p, alias));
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
    p->clauses->read = false;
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
    p->syntax = pl_plain_syntax(p);
    /* Construct this once, before a query can exhaust its workspace. */
    pl_error(p, "resource_error", "memory", NULL);
    p->memory_error = pl_copy(p, &p->db, p->error, false);
    p->error = NULL;
    arena_reset(p->heap, (ArenaMark){0});
    p->unknown = intern(p, "error");
    p->type_check = intern(p, "loose");
    p->budget = -1;
    cetta_wall_time(&p->statistics.started);
    p->statistics.last_wall = p->statistics.started;
    p->autoload_enabled = true;
    p->err = err;
    p->in = p->user_in = standard(p, in, "user_input", "read");
    p->out = p->user_out = standard(p, out, "user_output", "append");
    p->prompt = profile == CETTA_PROFILE_PROLOG_SWI ? intern(p, "|: ") : NULL;
    standard(p, err, "user_error", "append");
    pl_operators(p);
    if (pl_swi(p))
        declare_hooks(p);
    p->names.since = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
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
        free(p->globals->history);
        pl_release_values(p->globals);
        p->globals = NULL;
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
    drop_loads(p, NULL);
    pl_recall(p);
    pl_free_execution(p);
    pl_host_free(p);
    for (Stream *s = p->streams; s; s = s->next)
        if (s->file) {
            pl_free_input(&s->input);
            if (!s->standard)
                fclose(s->file);
        }
    free(p->name_symbols);
    free(p->names.held);
    free(p->aliases);
    free(p->journal.items);
    if (p->random_state)
        cetta_petta_runtime_state_free(p->random_state);
    pl_free_flags(p);
    free(p->assigned.items);
    cetta_u64_index_free(&p->kinds);
    cetta_u64_index_free(&p->functions);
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
    drop_loads(p, NULL);
    pl_recall(p);
    pl_finish_query(p);
    pl_prune(p, 0);
    p->labels.count = 0;
    /* Accepting an answer keeps its bindings. A failed query has no root
     * alternative that would undo its last ones: only what it wrote for
     * good stays. */
    if (p->globals && p->run.finished && (p->run.failed || p->error)) {
        Mark released = mark(p);
        released.trail = 0;
        released.assignments = 0;
        released.wake = p->load_mark.wake;
        pl_reset(p, released);
        pl_rewind_scan(p);
    }
    pl_close_scan(p);
    pl_free_delays(p);
    p->run.trailed = p->run.vars.len = 0;
    p->context = NULL;
    p->context_arity = 0;
    p->run.todo = NULL;
    p->run.snapshot = NULL;
    p->active = false;
    p->error = NULL;
    if (p->globals)
        pl_finish_assignments(p->globals, 0, true);
    arena_reset(p->saved, (ArenaMark){0});
    arena_reset(p->heap, (ArenaMark){0});
    arena_reset(&p->scratch, pl_scratch_floor(p));
    p->borrowed_epoch = 0;
    pl_release_older(p, 0);
    if (pl_reclaim_due(p)) {
        PlGuard guard;
        pl_enter(p, &guard);
        if (!setjmp(guard.jump))
            pl_renew_clauses(p);
        else {
            pl_discard_build(p);
            arena_reset(p->heap, (ArenaMark){0});
            arena_reset(&p->scratch, pl_scratch_floor(p));
        }
        pl_leave(&guard);
    }
}
static void report_term(Pl *p, Term *t) {
    PlStyle style = {.quoted = true,
                     .ignore_ops = true,
                     .plain_braces = true,
                     .priority = 1200,
                     .names = &p->run.vars};
    PlText text = {0};
    pl_write(p, &text, NULL, t, &style);
    fwrite(text.bytes, 1, text.len, p->err);
    pl_drop(text.bytes);
}
void pl_diagnostic(Pl *p, Input *in) {
    if (in && in->origin)
        fprintf(p->err, "%s:%u:%u: ", in->origin, in->error_line ? in->error_line : in->line,
                in->error_line ? in->error_column : in->column);
    fputs("ERROR: ", p->err);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump))
        fputs("error(resource_error(memory),/('$query',0))", p->err);
    else if (p->error)
        report_term(p, p->error);
    else
        fputs("query failed", p->err);
    pl_leave(&guard);
    fputc('\n', p->err);
}
/* An error of a text that is being loaded. */
static void report(Pl *p, Input *at) {
    pl_diagnostic(p, at);
    p->error = NULL;
    p->load_status = 2;
    p->statistics.errors++;
}
static bool display_answer(Pl *p) {
    PlGuard guard;
    pl_enter(p, &guard);
    bool ok = !setjmp(guard.jump);
    if (ok)
        pl_bindings(p, stdout);
    else
        pl_memory_fault(p, &guard);
    pl_leave(&guard);
    return ok;
}
/* A caller asks for every answer, for one answer per request, or for
 * the first answer only. Whether answers are shown is a separate choice.
 * Neither decides which implementation executes the goal. */
typedef enum { ALL_ANSWERS, ON_REQUEST, FIRST_ANSWER } Request;

/* After 2 the error of the session is the caller's to report. */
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
        case PL_EXCEPTION: return 2;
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

typedef struct Init {
    Term *term;
    struct Init *next;
} Init;
/* The predicates that rewrite a text: term_expansion/2 and /4 and, from
 * GOALS on, goal_expansion/2 and /4. */
enum { GOALS = 2, HOOKS = 4 };
/* What a text says about a predicate. */
enum {
    DYNAMIC = 1,
    MULTIFILE = 2,
    DISCONTIGUOUS = 4,
    NONTERMINAL = 8,
    HAS_CLAUSES = 16,
    INTRODUCED = 32
};
/* An include splices into the same text. An ensure_loaded directive
 * starts a separate text, possibly defining the very same predicate. */
typedef struct {
    Init *first, *last;
    Pred *previous;
    Name module;
    Name test_unit, outer_module, origin;
    PlSyntax outer_syntax;
    CettaU64Index index;
    uint8_t *flags;
    size_t count, capacity;
    Term *exports;
    Pred *hooks[HOOKS]; /* of its module */
    /* The unit comes from CeTTa's library directory, or is one of those
     * that stand for built-ins, which no program can change. */
    bool library, builtin;
    bool is_module, must_be_module;
} Unit;

static uint8_t *local_flags(Unit *u, Pred *pred) {
    uint32_t i;
    if (cetta_u64_index_find(&u->index, (uintptr_t)pred, &i))
        return &u->flags[i];
    if (u->count >= UINT32_MAX || cetta_u64_index_insert(&u->index, (uintptr_t)pred, u->count) !=
                                      CETTA_GSLT_U32_INDEX_INSERTED_V1)
        pl_exhausted();
    PUSH(u->flags, u->count, u->capacity, 0);
    return &u->flags[u->count - 1];
}

static const struct Declaration {
    Name name;
    unsigned char kind, marks;
} declarations[] = {{"dynamic", DYNAMIC, 0},
                    {"multifile", MULTIFILE, 0},
                    {"discontiguous", DISCONTIGUOUS, 0},
                    {"non_terminal", NONTERMINAL, 0},
                    {"thread_local", DYNAMIC, PL_VOLATILE | PL_THREAD_LOCAL},
                    {"public", 0, PL_PUBLIC},
                    {"volatile", 0, PL_VOLATILE},
                    {"noprofile", 0, PL_NOPROFILE},
                    {"det", 0, PL_DET},
                    {"module_transparent", 0, PL_TRANSPARENT}};
typedef struct Declaration Declaration;
/* The first three are those of the standard. */
static const Declaration *declares_predicates(const Pl *p, Term *d) {
    size_t n = pl_swi(p) ? sizeof(declarations) / sizeof(*declarations) : 3;
    for (size_t i = 0; i < n; i++)
        if (has(d, declarations[i].name, 1))
            return &declarations[i];
    return NULL;
}
static PlDeclared *declared(Pl *p, Term *part, Name module, bool listed, PlDeclared *next) {
    PlDeclared *d = pl_alloc(p->heap, sizeof(*d));
    *d = (PlDeclared){next, part, module, listed};
    return d;
}
PlDeclared *pl_declared(Pl *p, Term *x, Name module) {
    if (pl_acyclic(p, x))
        return declared(p, x, module, false, NULL);
    pl_type(p, "acyclic_term", x);
    return NULL;
}
/* Opens comma terms and lists until the first of OPEN is neither. False at
 * the end, and with an error. */
bool pl_next_declared(Pl *p, PlDeclared **open) {
    for (PlDeclared *d; (d = *open);) {
        if (d->listed && !pl_swi(p) && !has(d->part, "/", 2))
            return pl_type(p, "predicate_indicator", d->part);
        if (pl_swi(p) && !(d->part = pl_strip_module(p, d->part, &d->module)))
            return false;
        Term *x = d->part;
        if (has(x, ",", 2)) {
            d->part = arg(x, 0);
            d->next = declared(p, arg(x, 1), d->module, false, d->next);
        } else if (pl_is_cell(p, x) || pl_is_nil(p, x)) {
            Term **items;
            size_t n;
            if (!pl_items(p, x, false, &items, &n))
                return false;
            *open = d->next;
            while (n)
                *open = declared(p, items[--n], d->module, true, *open);
        } else
            return true;
    }
    return false;
}
/* U is NULL for a goal that runs while no text is loaded. */
static bool declare_predicate(Pl *p, Unit *u, Name module, Term *x, const Declaration *what) {
    unsigned kind = what->kind;
    if (pl_tag(x) == VARIABLE)
        return pl_instantiation(p);
    if (module)
        x = binary(p, ":", atom(p, module), x);
    Pred *pred = pl_by_indicator(p, x, true);
    if (!pred)
        return false;
    pred->marks |= what->marks;
    pl_enclose(pred);
    if (!kind)
        return true;
    if (kind == NONTERMINAL)
        return pred->nonterminal = true;
    if (p->strict) {
        uint8_t *flags = local_flags(u, pred);
        if ((*flags & HAS_CLAUSES) && !(*flags & kind))
            return pl_permission(p, "declare", "late_declaration", x);
        if (kind == DYNAMIC && pred->sourced && !pred->dynamic)
            return pl_permission(p, "modify", "static_procedure", x);
        *flags |= kind;
    } else if (pl_swi(p) && u)
        *local_flags(u, pred) |= pred->defined ? kind : kind | INTRODUCED;
    pred->defined = true;
    if (kind == DYNAMIC)
        pl_dynamic(p, pred);
    if (pl_swi(p) && kind == MULTIFILE)
        pred->multifile = true;
    if (kind == DISCONTIGUOUS)
        pred->discontiguous = true;
    return true;
}
static bool declaration(Pl *p, Unit *u, Name module, Term *x, const Declaration *what) {
    PlDeclared *open = pl_declared(p, x, module);
    while (pl_next_declared(p, &open)) {
        /* The options concern tables that follow their predicates. */
        if (pl_swi(p) && has(open->part, "as", 2)) {
            open->part = arg(open->part, 0);
            continue;
        }
        if (!declare_predicate(p, u, open->module, open->part, what))
            return false;
        open = open->next;
    }
    return !p->error;
}

/* In SWI-Prolog the first clause that a text has for a predicate replaces
 * the ones that others gave it, unless the predicate is multifile or this
 * text introduced it. Not even its declarations stay. */
static void replace_others(Pl *p, Unit *u, Pred *pred) {
    uint8_t *flags = local_flags(u, pred);
    bool ours = *flags & (HAS_CLAUSES | INTRODUCED) || pred->multifile || pred->imported;
    *flags |= HAS_CLAUSES;
    if (ours || !p->source_unit || *p->source_unit != '/')
        return;
    bool others = false;
    for (Link *i = pred->all.first; i; i = i->next) {
        const Clause *c = i->clause;
        if (c->died != UINT64_MAX)
            continue;
        if (c->source && c->source->unit == p->source_unit)
            return;
        others = true;
    }
    if (!others)
        return;
    pl_abolish(p, pred);
    fprintf(p->err, "%s:%u: warning: redefined static procedure ", p->source_origin,
            p->source_line);
    if (pred->module)
        fprintf(p->err, "%s:", pred->module);
    fprintf(p->err, "%s/%u\n", pred->name, pred->arity);
}
static bool source_clause(Pl *p, Unit *u, Term *term) {
    bool grammar = pl_swi(p) && has(term, "-->", 2);
    if (grammar && !(term = pl_expand_dcg(p, term)))
        return false;
    Term *head = has(term, ":-", 2) ? arg(term, 0) : term;
    if (u->test_unit && has(head, "test", 1)) {
        Term *test = binary(p, "test", arg(head, 0), nil(p));
        term = head == term ? test : binary(p, ":-", test, arg(term, 1));
        head = test;
    }
    if (pl_swi(p)) {
        Name module = u->module;
        if (has(head, ":", 2) && is_atom(arg(head, 0))) {
            module = has(arg(head, 0), "user", 0) ? NULL : pl_name(arg(head, 0));
            head = arg(head, 1);
            head = has(head, ":-", 2) ? arg(head, 0) : head;
        }
        const Pred *last = u->previous;
        if (pl_tag(head) == FUNCTOR && !(last && last->name == pl_name(head) &&
                                         last->arity == pl_arity(head) && last->module == module)) {
            Pred *pred = pl_pred_in(p, module, pl_name(head), pl_arity(head), true);
            if (!pred->protected) {
                u->previous = pred;
                replace_others(p, u, pred);
                pred->nonterminal |= grammar;
            }
        }
    }
    if (u->module)
        term = binary(p, ":", atom(p, u->module), term);
    if (!p->strict || pl_tag(head) != FUNCTOR)
        return pl_add(p, term, false, PL_SOURCE);
    Pred *pred = pl_pred(p, pl_name(head), pl_arity(head), true);
    if (pred == u->previous)
        return pl_add(p, term, false, PL_SOURCE);
    uint8_t *flags = local_flags(u, pred);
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

/* A text that was loaded. A file is the same one by whatever name it is
 * reached. What a program reads from a stream of its own is known by the
 * name that it gives. */
typedef struct PlSource {
    dev_t device;
    ino_t inode;
    struct timespec changed; /* when it was loaded */
    bool partial;            /* its load ended with an error */
    Name module, origin;
    Name into; /* the module that has the clauses, where the text names none */
    struct PlSource *next;
} Source;

static Source *new_source(Pl *p) {
    Source *f = pl_raw(&p->db, sizeof(*f));
    *f = (Source){.next = p->files};
    return p->files = f;
}
static Source *source_named(Pl *p, Name origin) {
    Source *f = p->files;
    while (f && f->origin != origin)
        f = f->next;
    return f;
}
/* Record a file before entering its text so a recursive ensure_loaded sees
 * the active load. */
static Source *find_source(Pl *p, FILE *file, bool record) {
    struct stat s;
    if (fstat(fileno(file), &s))
        return NULL;
    Source *f = p->files;
    while (f && (f->device != s.st_dev || f->inode != s.st_ino))
        f = f->next;
    if (record) {
        if (!f)
            f = new_source(p);
        f->device = s.st_dev;
        f->inode = s.st_ino;
        f->changed = s.st_mtim;
        f->partial = false;
    }
    return f;
}
static bool has_changed(const Source *source, FILE *file) {
    struct stat s;
    return fstat(fileno(file), &s) || s.st_mtim.tv_sec != source->changed.tv_sec ||
           s.st_mtim.tv_nsec != source->changed.tv_nsec;
}
/* Every parsed goal starts here. A query keeps the reader's names for
 * display. Any other goal has no names to show and never inherits those
 * of an earlier query. */
static void prepare_goal(Pl *p, Term *goal, bool first, bool named) {
    if (!named)
        p->run.vars.len = 0;
    pl_open_parsed(p, goal, NULL, first, !named);
}

/* A source goal can run arbitrarily long. A ?- query enumerates and shows
 * its answers. A directive or an initializer asks for its first answer and
 * shows nothing. */
static int source_goal(Pl *p, Term *goal, bool query) {
    ArenaMark saved = arena_mark(p->saved);
    prepare_goal(p, goal, !query, query);
    p->load_mark = mark(p);
    int rc = run(p, query ? ALL_ANSWERS : FIRST_ANSWER, query);
    if (rc != 3) {
        /* What a directive did with b_setval/2 ends with it. */
        if (p->globals)
            pl_finish_assignments(p->globals, p->load_mark.assignments, false);
        if (p->globals) {
            if (p->run.delays.service)
                pl_reset_delays(p, p->load_mark.wake);
            pl_rewind_scan(p);
        }
        pl_close_scan(p);
        /* What waits belongs to the store of the goal. */
        pl_free_delays(p);
        if (!p->error)
            arena_reset(p->saved, saved);
    }
    return rc;
}
/* meta_predicate/1. Of every argument one character is kept, a slash for
 * the body of a grammar. */
static bool declare_uses(Pl *p, Name module, Term *d) {
    if (pl_tag(d) != FUNCTOR)
        return pl_type(p, "callable", d);
    uint64_t mask = 0;
    unsigned arity = pl_arity(d);
    char *uses = pl_raw(p->heap, arity + 1);
    uses[arity] = 0;
    for (unsigned i = 0; i < arity; i++) {
        Term *a = arg(d, i);
        bool goal = pl_tag(a) == INTEGER && pl_i64(a) >= 0 && pl_i64(a) <= 9;
        Name use = is_atom(a) ? pl_name(a) : "";
        if (pl_tag(a) != INTEGER && !is_atom(a))
            return pl_type(p, "meta_argument_specifier", a);
        if (!goal && strcmp(use, "//") && (strlen(use) != 1 || !strchr("?+-@*:^", *use)))
            return pl_domain(p, "meta_argument_specifier", a);
        uses[i] = goal ? (char)('0' + pl_i64(a)) : *use;
        if (!goal && !strchr(":^/", *use))
            continue;
        if (i >= 64)
            return pl_error(p, "representation_error", "max_arity", NULL);
        mask |= UINT64_C(1) << i;
    }
    Pred *pred = pl_pred_in(p, module, pl_name(d), arity, true);
    pred->meta_arguments = mask;
    pred->uses = intern(p, uses);
    return true;
}
static bool meta_declaration(Pl *p, Name module, Term *x) {
    PlDeclared *open = pl_declared(p, x, module);
    for (; pl_next_declared(p, &open); open = open->next)
        if (!declare_uses(p, open->module, open->part))
            return false;
    return !p->error;
}
/* PRED of MODULE is called NAME in INTO, too. */
bool pl_import_predicate(Pl *p, Name into, Name module, Pred *pred, Name name, bool selected) {
    Pred *alias = pl_pred_in(p, into, name, pred->arity, true);
    Pred *definition = pred->imported ? pred->imported : pred;
    if (alias->defined && alias->imported != definition) {
        /* As in SWI-Prolog, use_module/1 imports weakly: an existing
         * local definition stays. A selected import is a name clash. */
        Name target = into ? into : "user";
        if (!selected && !alias->imported) {
            fprintf(p->err, "warning: local definition of %s:%s/%u overrides weak import from %s\n",
                    target, name, pred->arity, module);
            return true;
        }
        return pl_permission_term(p, unary(p, "import_into", atom(p, target)), "procedure",
                                  binary(p, ":", atom(p, module),
                                         pl_indicator(p, pred->name, pred->arity)));
    }
    if (alias->imported != definition)
        alias->weak = !selected;
    else if (selected)
        alias->weak = false;
    alias->imported = definition;
    alias->defined = true;
    return true;
}
static bool import_exported(Pl *p, Name into, Name module, Pred *pred, Name name, bool selected,
                            bool again) {
    if (!pl_import_predicate(p, into, module, pred, name, selected))
        return false;
    Pred *alias = pl_pred_in(p, into, name, pred->arity, true);
    if (again && alias->imported)
        alias->exported = true;
    return true;
}
/* SELECTION is NULL for everything MODULE exports, a list, or except(List).
 * P/N as Q renames a predicate. A term without an arity stands for the
 * predicate that it calls. What names none is reported and left out. If
 * AGAIN, INTO exports what it imports. */
static bool import_module(Pl *p, Name into, Name module, Term *selection, bool again) {
    if (module == into)
        return true;
    if (again)
        pl_share_operators(p, into, module, selection);
    bool except = selection && has(selection, "except", 1);
    Term **items;
    size_t count = 0;
    if (selection && !except && !pl_is_cell(p, selection) && !pl_is_nil(p, selection))
        return pl_type(p, "import_specifier", selection);
    if (selection && !pl_items(p, except ? arg(selection, 0) : selection, false, &items, &count))
        return false;
    typedef struct {
        Pred *pred;
        Name name;
    } Item;
    Item *selected = pl_raw(p->heap, (count + 1) * sizeof(*selected));
    size_t n = 0;
    for (size_t i = 0; i < count; ++i) {
        Term *item = items[i];
        if (has(item, "op", 3))
            continue;
        Name name = NULL;
        if (has(item, "as", 2)) {
            if (!is_atom(arg(item, 1)))
                return pl_type(p, "atom", arg(item, 1));
            name = pl_name(arg(item, 1));
            item = arg(item, 0);
        }
        if (pl_tag(item) == VARIABLE)
            return pl_instantiation(p);
        if (!has(item, "/", 2) && !has(item, "//", 2)) {
            if (except || !pl_callable(item)) {
                pl_type(p, except ? "import_specifier" : "predicate_indicator", item);
                if (except)
                    return false;
                report(p, NULL);
                continue;
            }
            item = pl_indicator(p, pl_name(item), pl_arity(item));
        }
        Term *key = binary(p, ":", atom(p, module), item);
        Pred *pred = pl_by_indicator(p, key, false);
        if (!pred && p->error) {
            if (except)
                return false;
            report(p, NULL);
            continue;
        }
        if (!pred || !pred->exported) {
            fprintf(p->err, "warning: %s does not export ", module);
            report_term(p, item);
            fputc('\n', p->err);
            if (except)
                continue;
            if (!pred && !(pred = pl_by_indicator(p, key, true)))
                return false;
        }
        selected[n++] = (Item){pred, name};
    }
    /* Resolve one predicate identity in both modules. In particular
     * importing a dynamic relation does not copy its occurrences. */
    if (selection && !except) {
        for (size_t i = 0; i < n; ++i) {
            Pred *pred = selected[i].pred;
            if (!import_exported(p, into, module, pred,
                                 selected[i].name ? selected[i].name : pred->name, true, again))
                return false;
        }
        return true;
    }
    for (size_t i = 0; i < PL_PRED_BUCKETS; ++i)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next) {
            if (pred->module != module || !pred->exported)
                continue;
            Name name = pred->name;
            for (size_t k = 0; name && k < n; ++k)
                if (selected[k].pred == pred)
                    name = selected[k].name;
            if (name && !import_exported(p, into, module, pred, name, except, again))
                return false;
        }
    return true;
}

/* A library lies in CeTTa's library directory. No part of its name leads
 * out of there. */
static bool stays_inside(Name path) {
    for (;;) {
        size_t n = strcspn(path, "/");
        if (!n || (n == 1 && *path == '.') || (n == 2 && !memcmp(path, "..", 2)))
            return false;
        if (!path[n])
            return true;
        path += n + 1;
    }
}
static Name library_name(Pl *p, Term *spec, unsigned depth) {
    if (depth > 64)
        return NULL;
    if (pl_tag(spec) == VARIABLE) {
        pl_instantiation(p);
        return NULL;
    }
    if (has(spec, "/", 2)) {
        Name left = library_name(p, arg(spec, 0), depth + 1);
        Name right = library_name(p, arg(spec, 1), depth + 1);
        if (!left || !right)
            return NULL;
        size_t n = strlen(left) + strlen(right) + 2;
        char *joined = pl_raw(p->heap, n);
        snprintf(joined, n, "%s/%s", left, right);
        return joined;
    }
    if (!file_name(spec) && pl_tag(spec) != PL_TEXT_STRING)
        return NULL;
    Name name = pl_as_text(p, spec);
    return name && stays_inside(name) ? name : NULL;
}
static FILE *open_text(Name path) {
    FILE *file = fopen(path, "r");
    /* A unit can have a subdirectory of the same name. */
    struct stat st;
    if (file && !fstat(fileno(file), &st) && S_ISDIR(st.st_mode)) {
        fclose(file);
        errno = EISDIR;
        return NULL;
    }
    return file;
}
/* Relative names resolve beside the file ORIGIN that asks. The last
 * extension stands for the name as it is written. */
static FILE *open_source(Pl *p, Name origin, Name name, bool lib, Name *found) {
    Name slash = strrchr(origin, '/');
    size_t length = lib                       ? strlen(p->library_root)
                    : slash && name[0] != '/' ? (size_t)(slash - origin + 1)
                                              : 0;
    size_t end = length + strlen(name);
    char *path = pl_raw(p->heap, end + sizeof(".prolog"));
    memcpy(path, lib ? p->library_root : origin, length);
    strcpy(path + length, name);
    *found = path;
    static const Name extensions[] = {".pl", ".prolog", ""};
    size_t dot = end > 3 && !strcmp(path + end - 3, ".pl") ? 2 : 0;
    FILE *file = NULL;
    if (pl_swi(p)) {
        for (size_t i = dot; !file && i < sizeof(extensions) / sizeof(*extensions); i++) {
            strcpy(path + end, extensions[i]);
            file = open_text(path);
        }
    } else if (!(file = open_text(path)) && (errno == ENOENT || errno == EISDIR)) {
        const char *separator = strrchr(path, '/');
        if (!strchr(separator ? separator + 1 : path, '.')) {
            strcpy(path + end, ".pl");
            file = open_text(path);
        }
    }
    p->opening = file;
    return file;
}

/* What a goal that loads files asks for. load_files/2 ignores the options
 * it does not know, and the first of a name counts. */
typedef struct {
    Term *imports;  /* for import_module */
    Stream *stream; /* where the text comes from, if not from its file */
    bool once;      /* a file that is loaded stays as it is, */
    bool changed;   /* unless it was written since */
    bool optional;  /* it need not exist */
    bool module;    /* it must be a module */
    bool again;     /* what is imported from it is exported */
    bool include;   /* it belongs to the text that asks */
} Loading;
static bool load_options(Pl *p, Term *list, Loading *asked) {
    Term **items;
    size_t n;
    if (!pl_items(p, list, false, &items, &n))
        return false;
    for (size_t i = n; i--;) {
        Term *o = items[i], *name = o, *value = NULL;
        if (pl_tag(o) == VARIABLE)
            return pl_instantiation(p);
        if (has(o, "=", 2))
            name = arg(o, 0), value = arg(o, 1);
        else if (pl_arity(o) == 1)
            value = arg(o, 0);
        if (!value || (name != o && !is_atom(name)))
            continue;
        Name key = pl_name(name);
        if (!strcmp(key, "if")) {
            asked->changed = has(value, "changed", 0);
            asked->once = asked->changed || has(value, "not_loaded", 0);
            asked->optional = has(value, "exists", 0);
        } else if (!strcmp(key, "imports"))
            asked->imports = has(value, "all", 0) ? NULL : value;
        else if (!strcmp(key, "stream")) {
            if (!(asked->stream = pl_select_stream(p, value, true, 0)))
                return false;
        } else if (!strcmp(key, "must_be_module"))
            asked->module = has(value, "true", 0);
        else if (!strcmp(key, "reexport"))
            asked->again = has(value, "true", 0);
    }
    return true;
}

/* Which goal a load waits for. */
typedef enum {
    NOTHING,
    A_DIRECTIVE,
    A_QUERY,       /* ?- Goal in the program's own text, with the names of its variables */
    A_CONDITION,   /* of if/1 or elif/1 */
    AN_EXPANSION,  /* '$expand_sentence'/5, which gives the load the sentences */
    AN_INITIALIZER
} Awaited;
/* What is read of a conditional part of a text: it, one of the parts after
 * it, or none of these. */
typedef enum { READ, NOT_YET, NOT_ANY } Part;

/* A load is a stack of these. One stands for files that are asked for, and
 * one for each text that is being read. A load never runs a goal. It tells
 * which goal comes next and goes on when it knows the outcome, so that a
 * goal can load a text whose directives run in the same search. */
typedef struct PlLoad {
    struct PlLoad *outer;
    uint64_t request; /* the goal that asked for this, or 0 for the program's text */
    unsigned depth;
    Arena kept;    /* lives as long as this */
    Arena passing; /* the awaited goal and the sentences that wait */
    Awaited awaited;
    Term *goal;

    /* The files, each to be loaded into a module, or beside the text ORIGIN. */
    Term *files;
    bool several;
    Name into, target, origin;
    Loading asked;

    /* The text. */
    bool reads;
    Input *in, text;
    FILE *file;
    Stream *stream;
    unsigned stream_id;
    bool owns_stream;
    Name stream_origin;
    Unit *unit, own;
    Source *source;
    Term *queue;        /* sentences that an expansion gave */
    uint64_t sentences; /* that were read */
    uint64_t at[4];     /* where the last one starts */
    struct {
        Part *items;
        size_t count, capacity;
    } parts;
    bool last;   /* the end was reached */
    bool ended;  /* and handled as a sentence */
    bool closing; /* only the initializers remain */
    /* The context of whoever asked for the text. */
    bool inside;
    struct {
        Name directory, origin, unit;
        unsigned line;
        PlSyntax syntax;
        bool optimise;
        struct PlReload *reload;
    } before;
} Load;

/* How far an error reaches. */
typedef enum {
    GOES_ON,
    IN_SENTENCE, /* SWI-Prolog reports it and reads on */
    IN_TEXT,     /* whoever asked for the text gets it */
    IN_LOAD      /* the goal that asked for the whole load gets it */
} Step;

static Load *push_load(Pl *p, uint64_t request) {
    unsigned depth = p->loading ? p->loading->depth + 1 : 0;
    if (depth > 256) {
        pl_error(p, "resource_error", "include_depth", NULL);
        return NULL;
    }
    Load *l = calloc(1, sizeof(*l));
    if (!l)
        pl_exhausted();
    if (!arena_try_init_detached(&l->kept)) {
        free(l);
        pl_exhausted();
    }
    if (!arena_try_init_detached(&l->passing)) {
        arena_free(&l->kept);
        free(l);
        pl_exhausted();
    }
    l->outer = p->loading;
    l->request = request;
    l->depth = depth;
    return p->loading = l;
}
/* The initializers of a text, and what follows it, see the context of who
 * asked for it. */
static void leave_text(Pl *p, Load *l) {
    if (!l->inside)
        return;
    l->inside = false;
    pl_release_reload(p->reload);
    p->reload = l->before.reload;
    p->source_directory = l->before.directory;
    p->source_origin = l->before.origin;
    p->source_unit = l->before.unit;
    p->source_line = l->before.line;
    if (l->unit != &l->own)
        return;
    if (l->own.library || l->own.is_module)
        p->syntax = l->before.syntax;
    p->optimise = l->before.optimise;
}
static bool stream_open(const Load *l) {
    return l->stream && l->stream->file && l->stream->id == l->stream_id;
}
static void pop_load(Pl *p) {
    Load *l = p->loading;
    leave_text(p, l);
    if (stream_open(l)) {
        l->stream->input.origin = l->stream_origin;
        if (l->owns_stream)
            pl_close_stream(p, l->stream);
    }
    if (l->file)
        fclose(l->file);
    p->loading = l->outer;
    cetta_u64_index_free(&l->own.index);
    free(l->own.flags);
    free(l->parts.items);
    arena_free(&l->kept);
    arena_free(&l->passing);
    free(l);
}
/* Give up the loads above BASE. A text that was not read to its end is not
 * loaded. */
static void give_up_text(const Load *l) {
    if (l->reads && l->source && !l->closing)
        l->source->partial = true;
}
static void drop_loads(Pl *p, const Load *base) {
    while (p->loading != base) {
        give_up_text(p->loading);
        pop_load(p);
    }
}

static Input *asking_text(const Load *l) {
    return l && l->reads && l->unit ? l->in : NULL;
}
/* An error reaches as far as STEP says. SWI-Prolog reports an error/2 term
 * in the text where it stops, which can be the one that asked for the file,
 * and goes on there. Other balls pass through. What passes all of the load
 * above BASE is left for the goal that began it. */
static void fail_load(Pl *p, const Load *base, Step step, Input *at) {
    /* The records that go can own a part of the term. */
    if (p->error != p->memory_error)
        p->error = pl_copy(p, p->heap, p->error, false);
    /* A ball that nothing caught comes wrapped. One that is no error/2 term
     * is not about the text and ends the load. */
    Term *ball = p->error;
    if (has(ball, "error", 2) && has(arg(ball, 1), "uncaught", 1))
        ball = arg(arg(ball, 1), 0);
    bool known = has(ball, "error", 2);
    while (p->loading != base) {
        Load *l = p->loading;
        bool here = pl_swi(p) && known && step == IN_SENTENCE &&
                    (l->reads || (l->several && !l->asked.include));
        if (here || !pl_swi(p) || (!l->request && !l->outer)) {
            report(p, at);
            if (!here) {
                drop_loads(p, base);
                p->load_ended = !known;
            }
            return;
        }
        give_up_text(l);
        if (step != IN_LOAD)
            step = !l->reads && l->asked.include ? IN_TEXT : IN_SENTENCE;
        const Load *asks = l->reads ? l->outer ? l->outer->outer : NULL : l->outer;
        at = asks && asks->request == l->request ? asking_text(asks) : NULL;
        pop_load(p);
    }
}

/* Whether one of the predicates from FROM to TO has clauses. */
static bool any_hook(Pred *const *hooks, unsigned from, unsigned to) {
    for (; from < to; from++)
        if (hooks[from] && pl_effective_pred(hooks[from])->all.count)
            return true;
    return false;
}
static void find_hooks(Pl *p, Name module, Pred **hooks, bool create) {
    static const Name names[HOOKS] = {"term_expansion", "term_expansion", "goal_expansion",
                                      "goal_expansion"};
    for (unsigned i = HOOKS; i--;)
        hooks[i] = pl_pred_in(p, module, intern(p, names[i]), i % 2 ? 4 : 2, create);
}
/* Those of user and of system are always there, and every file can add its
 * clauses to them. */
static void declare_hooks(Pl *p) {
    find_hooks(p, NULL, p->hooks, true);
    find_hooks(p, intern(p, "system"), p->hooks + HOOKS, true);
    Pred *others[] = {pl_pred(p, intern(p, "portray"), 1, true),
                      pl_pred(p, intern(p, "message_hook"), 3, true),
                      pl_pred(p, intern(p, "thread_message_hook"), 3, true),
                      pl_pred(p, intern(p, "message_property"), 2, true)};
    for (size_t i = 0; i < 2 * HOOKS + sizeof(others) / sizeof(*others); i++) {
        Pred *hook = i < 2 * HOOKS ? p->hooks[i] : others[i - 2 * HOOKS];
        hook->defined = hook->multifile = true;
        pl_dynamic(p, hook);
    }
}
/* A unit is rewritten by the hooks of its module, of user and of system. A
 * library does not see what the program defines for user. */
static void unit_hooks(Pl *p, Unit *u) {
    if (u->module && (!u->hooks[0] || u->hooks[0]->module != u->module))
        find_hooks(p, u->module, u->hooks, true);
}
static bool rewrites(Pl *p, Unit *u, unsigned from, unsigned to) {
    /* A library does it. */
    if (!p->library_root || u->builtin)
        return false;
    unit_hooks(p, u);
    return (u->module && any_hook(u->hooks, from, to)) || any_hook(p->hooks + HOOKS, from, to) ||
           (!u->library && any_hook(p->hooks, from, to));
}
/* h(Module, Arity) for those of MODULE that have clauses, before REST. The
 * one that is told the places of the text comes first. */
static Term *hook_list(Pl *p, Name module, Pred *const *hooks, unsigned from, Term *rest) {
    for (unsigned i = from; i < from + GOALS; i++)
        if (any_hook(hooks, i, i + 1))
            rest = cons(p, binary(p, "h", atom(p, module), integer(p, i % 2 ? 4 : 2)), rest);
    return rest;
}
/* All that rewrite the goals of MODULE (FROM GOALS), or its sentences (FROM
 * 0), these in a list for each module that has some. */
static Term *hook_lists(Pl *p, Name module, bool library, Pred *const *own, unsigned from) {
    Term *list = nil(p);
    const struct {
        Name module;
        Pred *const *hooks;
    } order[] = {{"system", p->hooks + HOOKS}, {"user", p->hooks}, {module, own}};
    for (unsigned i = 0; i < 3; i++) {
        if ((i == 1 && library) || (i == 2 && (!module || !strcmp(module, "system"))))
            continue;
        if (from) {
            list = hook_list(p, order[i].module, order[i].hooks, from, list);
            continue;
        }
        Term *some = hook_list(p, order[i].module, order[i].hooks, from, nil(p));
        if (!pl_is_nil(p, some))
            list = cons(p, some, list);
    }
    return list;
}
/* Name = Variable for all, or for those that have a name of their own. */
static Term *variable_names(Pl *p, const Vars *vars, bool all) {
    Term *list = nil(p);
    for (size_t i = vars ? vars->len : 0; i--;)
        if (all || strcmp(vars->items[i].name, "_"))
            list = cons(p, binary(p, "=", atom(p, vars->items[i].name), vars->items[i].var), list);
    return list;
}
static Name module_name(Name module) {
    return module ? module : "user";
}

/* A goal of the program's own text runs at once. Any other goal is fetched
 * when the heap of this step is gone. */
static void await(Pl *p, Load *l, Awaited what, Term *goal) {
    l->goal = l->request ? pl_copy(p, &l->passing, goal, false) : goal;
    l->awaited = what;
}
/* Leave SENTENCE, whose parts stand at PLACE, to the library that rewrites. */
static Step expand(Pl *p, Load *l, Term *sentence, const Vars *vars, Term *place) {
    Unit *u = l->unit;
    unit_hooks(p, u);
    Term *hooks[] = {nil(p), nil(p)};
    for (unsigned i = 0; !u->builtin && i < 2; i++)
        hooks[i] = hook_lists(p, u->module, u->library, u->hooks, i * GOALS);
    Term *goal = functor(p, "$expand_sentence", 8);
    *pl_arg_slot(goal, 0) = integer(p, (int64_t)l->request);
    *pl_arg_slot(goal, 1) = atom(p, module_name(u->module));
    *pl_arg_slot(goal, 2) = hooks[0];
    *pl_arg_slot(goal, 3) = hooks[1];
    *pl_arg_slot(goal, 4) = atom(p, l->in->functional ? "true" : "false");
    *pl_arg_slot(goal, 5) = sentence;
    *pl_arg_slot(goal, 6) = place ? place : variable(p);
    *pl_arg_slot(goal, 7) = variable_names(p, vars, false);
    await(p, l, AN_EXPANSION, goal);
    return GOES_ON;
}
/* The condition of a part, which the hooks for goals rewrite, too. */
static Step await_condition(Pl *p, Load *l, Term *condition) {
    Unit *u = l->unit;
    Term *goal;
    if (rewrites(p, u, GOALS, HOOKS) || l->in->functional) {
        unit_hooks(p, u);
        goal = functor(p, "$condition", 3);
        *pl_arg_slot(goal, 0) = atom(p, module_name(u->module));
        *pl_arg_slot(goal, 1) = u->builtin ? nil(p)
                                           : hook_lists(p, u->module, u->library, u->hooks, GOALS);
        *pl_arg_slot(goal, 2) = condition;
    } else if (!(goal = pl_module_body(p, u->module, condition)))
        return IN_SENTENCE;
    await(p, l, A_CONDITION, goal);
    return GOES_ON;
}
static bool skipping(const Load *l) {
    return l->parts.count && l->parts.items[l->parts.count - 1] != READ;
}
/* :- if(Goal), elif(Goal), else and endif select what is read. */
static bool conditional(Pl *p, Load *l, Term *t, Step *step) {
    Term *d = has(t, ":-", 1) ? arg(t, 0) : NULL;
    bool opens = d && has(d, "if", 1), tries = d && has(d, "elif", 1);
    bool turns = d && has(d, "else", 0), closes = d && has(d, "endif", 0);
    if (!opens && !tries && !turns && !closes)
        return false;
    *step = GOES_ON;
    if (opens) {
        bool reads = !skipping(l);
        PUSH(l->parts.items, l->parts.count, l->parts.capacity, reads ? NOT_YET : NOT_ANY);
        if (reads)
            *step = await_condition(p, l, arg(d, 0));
        return true;
    }
    if (!l->parts.count) {
        pl_error(p, "conditional_compilation_error", "no_if", atom(p, pl_name(d)));
        *step = IN_SENTENCE;
        return true;
    }
    Part *part = &l->parts.items[l->parts.count - 1];
    if (closes)
        --l->parts.count;
    else if (turns)
        *part = *part == READ ? NOT_YET : *part == NOT_YET ? READ : NOT_ANY;
    else if (*part == READ)
        *part = NOT_ANY;
    else if (*part == NOT_YET)
        *step = await_condition(p, l, arg(d, 0));
    return true;
}

/* D asks for files, which are loaded into the module INTO. */
static Step request_files(Pl *p, uint64_t request, Name into, Name origin, Term *d) {
    Load *l = push_load(p, request);
    if (!l)
        return IN_LOAD;
    l->origin = intern(p, origin);
    l->into = into;
    Loading *asked = &l->asked;
    Term *files = pl_is_cell(p, d) ? d : arg(d, 0);
    asked->again = has(d, "reexport", 1) || has(d, "reexport", 2);
    bool use = asked->again || has(d, "use_module", 1) || has(d, "use_module", 2);
    asked->include = has(d, "include", 1);
    asked->once = use || has(d, "ensure_loaded", 1);
    asked->module = use;
    if (pl_is_cell(p, d)) {
        /* [F|Fs] as a goal of a module carries it in both arguments. */
        Term *rest = pl_strip_module(p, arg(d, 1), &l->into);
        files = rest ? cons(p, arg(d, 0), rest) : NULL;
    } else if (pl_swi(p))
        files = pl_strip_module(p, files, &l->into);
    bool ok = files != NULL;
    if (ok && has(d, "load_files", 2))
        ok = load_options(p, arg(d, 1), asked);
    if (ok && use && pl_arity(d) == 2 && !has(arg(d, 1), "all", 0))
        asked->imports = arg(d, 1);
    if (ok && pl_swi(p) && (pl_is_cell(p, files) || pl_is_nil(p, files))) {
        l->several = true;
        size_t n;
        Term *end = pl_list_tail(files, &n, true);
        if (!end)
            ok = pl_type(p, "list", files);
        else if (!pl_is_nil(p, end))
            ok = pl_tag(end) == VARIABLE ? pl_instantiation(p) : pl_type(p, "list", end);
    } else if (ok && pl_swi(p) && pl_tag(files) == VARIABLE)
        ok = pl_instantiation(p);
    if (!ok) {
        pop_load(p);
        return IN_SENTENCE;
    }
    l->files = pl_copy(p, &l->kept, files, false);
    if (asked->imports)
        asked->imports = pl_copy(p, &l->kept, asked->imports, false);
    return GOES_ON;
}

/* The first line of a script can be for the shell. */
static void skip_script_line(Input *in) {
    if (pl_peek(in, 0) == '#' && pl_peek(in, 1) == '!')
        for (int c = 0; c != EOF && c != '\n'; c = pl_peek(in, 0))
            pl_get(in);
}
/* Read the text of L. An included text belongs to the unit that asks. */
static void begin_text(Pl *p, Load *l, Name name, Unit *unit, Name module) {
    l->reads = true;
    l->inside = true;
    l->before.directory = p->source_directory;
    l->before.origin = p->source_origin;
    l->before.unit = p->source_unit;
    l->before.line = p->source_line;
    l->before.syntax = p->syntax;
    l->before.optimise = p->optimise;
    l->before.reload = p->reload;
    p->reload = NULL;
    l->unit = unit ? unit : &l->own;
    if (!unit) {
        l->own.module = module;
        l->own.first = p->waiting;
        l->own.last = p->last_waiting;
        p->waiting = p->last_waiting = NULL;
    }
    if (l->own.library)
        p->syntax = pl_plain_syntax(p);
    FILE *file = l->file ? l->file : l->owns_stream ? l->stream->file : NULL;
    if (!pl_swi(p)) {
        if (file)
            l->source = find_source(p, file, true);
        return;
    }
    l->at[1] = 1;
    if (!unit && l->stream != p->user_in)
        skip_script_line(l->in);
    if (l->stream == p->user_in)
        l->in->origin = name;
    else if (file || l->stream) {
        Name path = pl_absolute_path(p, NULL, name);
        if (!path)
            return;
        l->in->origin = intern(p, path);
    }
    Name origin = p->source_origin = intern(p, l->in->origin);
    if (!l->unit->origin)
        l->unit->origin = origin;
    p->source_unit = l->unit->origin;
    Name sep = strrchr(origin, '/');
    if (!sep)
        p->source_directory = intern(p, ".");
    else {
        size_t length = sep == origin ? 1 : (size_t)(sep - origin);
        char *dir = pl_raw(p->heap, length + 1);
        memcpy(dir, origin, length);
        dir[length] = 0;
        p->source_directory = intern(p, dir);
    }
    if (file)
        l->source = find_source(p, file, true);
    else if (l->stream && !(l->source = source_named(p, origin)))
        l->source = new_source(p);
    if (!l->source)
        return;
    /* The name can also survive replacement of the file itself. */
    const Source *former = l->source->origin ? l->source : source_named(p, origin);
    if (former)
        pl_begin_reload(p, former->origin);
    l->source->origin = origin;
    l->source->partial = false;
    if (!unit) {
        l->source->module = NULL;
        l->source->into = module;
        if (rewrites(p, l->unit, 0, GOALS))
            expand(p, l, atom(p, "begin_of_file"), NULL, NULL);
    }
}
/* The next of the files. */
static Step next_file(Pl *p, Load *l) {
    Term *spec = l->files;
    if (!spec || pl_is_nil(p, spec)) {
        pop_load(p);
        return GOES_ON;
    }
    l->files = l->several ? arg(spec, 1) : NULL;
    l->target = l->into;
    const Loading *asked = &l->asked;
    if (l->several)
        spec = arg(spec, 0);
    if (pl_swi(p) && !(spec = pl_strip_module(p, spec, &l->target)))
        return IN_SENTENCE;
    if (pl_swi(p) && pl_tag(spec) == VARIABLE)
        return pl_instantiation(p) ? GOES_ON : IN_SENTENCE;
    bool lib = pl_swi(p) && has(spec, "library", 1);
    if (pl_swi(p) && !lib && !pl_arity(spec) && !is_atom(spec)) {
        Name spelling = pl_atomic_text(p, spec);
        if (!spelling)
            return IN_SENTENCE;
        spec = atom(p, spelling);
    }
    Name name = lib            ? p->library_root ? library_name(p, arg(spec, 0), 0) : NULL
                : file_name(spec) ? pl_name(spec)
                                  : NULL;
    if (name && strstr(name, "\xc0\x80"))
        name = NULL;
    if (!name) {
        if (p->error)
            ;
        else if (pl_swi(p))
            pl_error(p, "existence_error", "source_sink", spec);
        else if (!is_atom(spec))
            pl_type(p, "atom", spec);
        else
            pl_domain(p, "source_sink", spec);
        return IN_SENTENCE;
    }
    if (asked->module && asked->once && lib && !asked->imports && !l->target &&
        !strcmp(name, "pcre") && pl_host_arity("re_replace", 0) == 4) {
        p->libraries |= PL_PCRE;
        return GOES_ON;
    }
    Name path = name;
    FILE *file = NULL;
    Stream *stream = asked->stream;
    if (!stream && pl_swi(p) && !lib && !strcmp(name, "user"))
        stream = p->user_in;
    if (!stream && !(file = open_source(p, l->origin, name, lib, &path))) {
        if (asked->optional)
            return GOES_ON;
        if (!pl_swi(p)) {
            fprintf(p->err, "cannot open %s: %s\n", path, strerror(errno));
            p->load_status = 2;
            drop_loads(p, NULL);
            return GOES_ON;
        }
        pl_error(p, "existence_error", "source_sink", spec);
        return IN_SENTENCE;
    }
    const Source *source = file ? find_source(p, file, false) : NULL;
    if (source && !source->partial && !asked->include) {
        bool elsewhere = pl_swi(p) && !source->module && source->into != l->target;
        if (elsewhere || (asked->once && !(asked->changed && has_changed(source, file)))) {
            fclose(file);
            p->opening = NULL;
            bool ok = elsewhere ? pl_permission(p, "load", "source", atom(p, source->origin))
                                : !source->module || import_module(p, l->target, source->module,
                                                                   asked->imports, asked->again);
            return ok ? GOES_ON : IN_SENTENCE;
        }
    }
    Unit *unit = asked->include ? l->outer->unit : NULL;
    Load *text = push_load(p, l->request);
    if (!text) {
        if (file)
            fclose(file);
        p->opening = NULL;
        return IN_LOAD;
    }
    if (!unit) {
        text->own.library = lib;
        text->own.builtin = lib && !strncmp(name, "system/", 7);
        text->own.must_be_module = asked->module;
    }
    path = intern(p, path);
    if (file && pl_swi(p)) {
        stream = pl_source_stream(p, file, path);
        text->owns_stream = true;
    } else if (file) {
        text->file = file;
        p->opening = NULL;
        text->text = (Input){.file = file, .origin = path, .line = 1};
        text->in = &text->text;
    }
    if (stream) {
        text->stream = stream;
        text->stream_id = stream->id;
        text->stream_origin = stream->input.origin;
        text->in = &stream->input;
    }
    begin_text(p, text, path, unit, l->target);
    return p->error ? IN_LOAD : GOES_ON;
}

/* :- module(Name, Exports) as the first term of a text. */
static Step module_header(Pl *p, Load *l, Term *d) {
    Unit *u = l->unit;
    Term *name = arg(d, 0), *exports = arg(d, 1), **items;
    size_t n;
    if (pl_tag(name) == VARIABLE) {
        /* The file gives its name to the module. */
        Name file = strrchr(l->in->origin, '/');
        file = file ? file + 1 : l->in->origin;
        const char *dot = strrchr(file, '.');
        size_t length = dot && dot != file ? (size_t)(dot - file) : strlen(file);
        char *base = pl_raw(p->heap, length + 1);
        memcpy(base, file, length);
        base[length] = 0;
        name = atom(p, base);
    }
    if (!is_atom(name)) {
        pl_type(p, "atom", name);
        return IN_TEXT;
    }
    for (const Source *s = p->files; s; s = s->next)
        if (s != l->source && s->module == pl_name(name) && !s->partial) {
            pl_permission(p, "redefine", "module", name);
            return IN_TEXT;
        }
    if (has(name, "user", 0)) {
        pl_permission(p, "redefine", "module", name);
        return IN_TEXT;
    }
    if (!pl_items(p, exports, false, &items, &n))
        return IN_TEXT;
    u->module = pl_name(name);
    u->is_module = true;
    u->exports = pl_copy(p, &l->kept, exports, false);
    p->syntax = pl_plain_syntax(p);
    if (l->source)
        l->source->module = u->module;
    pl_module_text(p, u->module, l->in->origin, l->in->term_line, u->library, exports);
    for (size_t i = 0; i < n; ++i) {
        if (has(items[i], "op", 3)) {
            if (!pl_define_operator(p, items[i]))
                report(p, l->in);
            continue;
        }
        Pred *pred = pl_by_indicator(p, binary(p, ":", name, items[i]), true);
        if (pred)
            pred->exported = true;
        else
            report(p, l->in);
    }
    return GOES_ON;
}
/* What a module exports has to be there at its end. */
static void check_exports(Pl *p, const Unit *u) {
    for (Term *l = u->exports; l && pl_is_cell(p, l); l = arg(l, 1)) {
        Term *pi = arg(l, 0);
        if ((!has(pi, "/", 2) && !has(pi, "//", 2)) || !is_atom(arg(pi, 0)) ||
            pl_tag(arg(pi, 1)) != INTEGER)
            continue;
        Name name = pl_name(arg(pi, 0));
        int64_t arity = pl_i64(arg(pi, 1)) + (has(pi, "//", 2) ? 2 : 0);
        if (arity < 0 || arity > PL_MAX_ARITY)
            continue;
        Pred *pred = pl_pred_in(p, u->module, name, (unsigned)arity, false);
        if ((pred && pred->defined) || pl_auto_declared(p, u->module, name, (unsigned)arity) ||
            pl_reserved(p, name, (unsigned)arity))
            continue;
        fprintf(p->err, "%s: ERROR: exported procedure %s:%s/%d is not defined\n", u->origin,
                u->module, name, (int)arity);
        p->load_status = 2;
    }
}

/* Autoload declarations remember their lexical origin. A declaration
 * without a selection consults the module header only when a missing
 * predicate actually needs resolution. */
typedef struct PlAutoload {
    struct PlAutoload *next;
    Name module, origin;
    Name defines; /* the module of the file, once its header was read */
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

static void declare(Pl *p, Autoload **list, Name module, Name origin, Term *spec,
                    Term *selection) {
    Autoload *a = pl_alloc(&p->db, sizeof(*a));
    a->origin = intern(p, origin);
    a->module = module;
    a->spec = pl_copy(p, &p->db, spec, false);
    a->explicit = selection != NULL;
    if (selection)
        a->exports = pl_copy(p, &p->db, selection, false);
    while (*list)
        list = &(*list)->next;
    *list = a;
}
static Step autoload_declaration(Pl *p, Load *l, Name module, Term *d) {
    Term *spec = arg(d, 0), *selection = pl_arity(d) == 2 ? arg(d, 1) : NULL;
    if (!p->autoload_enabled && !l->unit->library) {
        Term *use =
            selection ? binary(p, "use_module", spec, selection) : unary(p, "use_module", spec);
        return request_files(p, l->request, module, l->in->origin, use);
    }
    if (selection) {
        Term **items;
        size_t n;
        if (!pl_items(p, selection, false, &items, &n))
            return IN_SENTENCE;
        for (size_t i = 0; i < n; ++i) {
            Term *pi = items[i];
            if (!(has(pi, "/", 2) || has(pi, "//", 2)) || !is_atom(arg(pi, 0)) ||
                pl_tag(arg(pi, 1)) != INTEGER || pl_i64(arg(pi, 1)) < 0 ||
                pl_i64(arg(pi, 1)) > PL_MAX_ARITY) {
                pl_type(p, "predicate_indicator", pi);
                return IN_SENTENCE;
            }
            unsigned k = (unsigned)pl_i64(arg(pi, 1)) + (has(pi, "//", 2) ? 2 : 0);
            if (pl_auto_declared(p, module, pl_name(arg(pi, 0)), k)) {
                pl_permission(p, "redefine", "autoload", pi);
                return IN_SENTENCE;
            }
        }
    }
    declare(p, &p->autoload, module, l->in->origin, spec, selection);
    return GOES_ON;
}

/* Program hooks survive the load arena. The CLI runs them after
 * command-line goals, then invokes only the last main declaration. */
static Step schedule_init(Pl *p, Load *l, Name module, Term *d) {
    Unit *u = l ? l->unit : NULL;
    Term *when = pl_arity(d) == 2 ? arg(d, 1) : NULL;
    bool now = when && has(when, "now", 0), main = when && has(when, "main", 0);
    bool program = when && has(when, "program", 0);
    if (when && !is_atom(when)) {
        pl_type(p, "atom", when);
        return IN_SENTENCE;
    }
    if (when && !now && !main && !program && !has(when, "after_load", 0)) {
        /* Without saved states there is nothing to prepare or to restore. */
        if (has(when, "restore", 0) || has(when, "restore_state", 0) ||
            has(when, "prepare_state", 0))
            return GOES_ON;
        pl_domain(p, "initialization_type", when);
        return IN_SENTENCE;
    }
    Term *goal = pl_module_body(p, module, arg(d, 0));
    if (!goal)
        return IN_SENTENCE;
    if (now) {
        await(p, l, AN_INITIALIZER, goal);
        return GOES_ON;
    }
    if (main) {
        p->main_goal = pl_copy(p, &p->db, goal, false);
        return GOES_ON;
    }
    /* An included text gives its initializers to the text around it. Without
     * a text they wait for the next one. */
    Load *owner = l;
    while (!program && owner && owner->unit != &owner->own)
        owner = owner->outer;
    Arena *pool = program || !l ? &p->db : &owner->kept;
    Init *item = pl_alloc(pool, sizeof(*item));
    item->term = pl_copy(p, pool, goal, false);
    Init **first = program ? &p->startup : u ? &u->first : &p->waiting;
    Init **last = program ? &p->last_startup : u ? &u->last : &p->last_waiting;
    if (*last)
        (*last)->next = item;
    else
        *first = item;
    *last = item;
    return GOES_ON;
}

/* A test unit is a lexical module. Ordinary clause reflection can then
 * enumerate the tests in source order without a second execution protocol. */
static Step test_boundary(Pl *p, Load *l, Term *d) {
    Unit *u = l->unit;
    Term *name = arg(d, 0);
    if (!is_atom(name)) {
        pl_type(p, "atom", name);
        return IN_SENTENCE;
    }
    if (has(d, "end_tests", 1)) {
        if (u->test_unit != pl_name(name)) {
            pl_error(p, "existence_error", "test_unit", name);
            return IN_SENTENCE;
        }
        u->module = u->outer_module;
        p->syntax = u->outer_syntax;
        u->test_unit = u->outer_module = NULL;
        return GOES_ON;
    }
    if (u->test_unit || (pl_arity(d) == 2 && !pl_is_nil(p, arg(d, 1)))) {
        if (u->test_unit)
            pl_permission(p, "open", "test_unit", name);
        else
            pl_domain(p, "test_unit_options", arg(d, 1));
        return IN_SENTENCE;
    }
    size_t size = sizeof("plunit_") + strlen(pl_name(name));
    char *module = pl_raw(p->heap, size);
    snprintf(module, size, "plunit_%s", pl_name(name));
    Term *registration = binary(p, "unit_module", name, atom(p, module));
    if (!pl_add(p, binary(p, ":", atom(p, "plunit"), registration), false, PL_SOURCE))
        return IN_SENTENCE;
    u->test_unit = pl_name(name);
    u->outer_module = u->module;
    u->outer_syntax = p->syntax;
    p->syntax = pl_plain_syntax(p);
    u->module = intern(p, module);
    pl_module_class(p, u->module, "test");
    return request_files(p, l->request, u->outer_module, l->in->origin,
                         unary(p, "use_module", unary(p, "library", atom(p, "plunit"))));
}

static Step directive(Pl *p, Load *l, Term *d, bool query, const Vars *vars) {
    Unit *u = l->unit;
    bool swi = pl_swi(p), ok = true;
    if (!has(d, "include", 1))
        u->previous = NULL;
    /* M:Directive declares for M, or loads into it. */
    Name module = u->module;
    Term *goal = d;
    if (swi && has(d, ":", 2)) {
        Term *inner = pl_strip_module(p, d, &module);
        p->error = NULL;
        if (inner && pl_tag(inner) == FUNCTOR &&
            (declares_predicates(p, inner) || has(inner, "meta_predicate", 1) ||
             has(inner, "table", 1) || has(inner, "autoload", 1) || has(inner, "autoload", 2) ||
             has(inner, "initialization", 1) || has(inner, "initialization", 2) ||
             pl_load_operation(pl_name(inner), pl_arity(inner))))
            d = inner;
        else
            module = u->module;
    }
    const Declaration *what = declares_predicates(p, d);
    if (swi && has(d, "module", 2) && l->sentences == 1 && u == &l->own)
        return module_header(p, l, d);
    if (swi && has(d, "encoding", 1)) {
        l->sentences = 0;
        if (l->stream && !pl_stream_encoding(p, l->stream, arg(d, 0)))
            return IN_TEXT;
        return GOES_ON;
    }
    if (swi && (has(d, "begin_tests", 1) || has(d, "begin_tests", 2) || has(d, "end_tests", 1)))
        return test_boundary(p, l, d);
    if (swi && has(d, "table", 1)) {
        Term *indicator = arg(d, 0);
        if (module)
            indicator = binary(p, ":", atom(p, module), indicator);
        ok = pl_table_declare(p, indicator, true);
    } else if (swi && has(d, "meta_predicate", 1))
        ok = meta_declaration(p, module, arg(d, 0));
    else if (what) {
        if (swi && pl_tag(arg(d, 0)) == VARIABLE) {
            pl_instantiation(p);
            return IN_TEXT;
        }
        ok = declaration(p, u, module, arg(d, 0), what);
    } else if (has(d, "initialization", 1) || (swi && has(d, "initialization", 2)))
        return schedule_init(p, l, module, d);
    else if (swi && (has(d, "autoload", 1) || has(d, "autoload", 2)))
        return autoload_declaration(p, l, module, d);
    else if (has(d, "include", 1) || has(d, "ensure_loaded", 1) ||
             (swi && pl_tag(d) == FUNCTOR && pl_load_operation(pl_name(d), pl_arity(d))))
        return request_files(p, l->request, module, l->in->origin, d);
    else {
        if (p->strict && !has(d, "op", 3) && !has(d, "char_conversion", 2) &&
            !has(d, "set_prolog_flag", 2)) {
            pl_error(p, "syntax_error", "directive", NULL);
            return IN_SENTENCE;
        }
        if (u->module && !(goal = pl_module_body(p, u->module, goal)))
            return IN_SENTENCE;
        /* Only the program's own queries have someone who reads the answers.
         * A directive can ask how its variables are called. */
        bool shown = query && !l->request;
        Term *names = shown || swi ? variable_names(p, vars, shown) : nil(p);
        if (shown)
            goal = binary(p, "?-", names, goal);
        else if (!pl_is_nil(p, names)) {
            Term *known = binary(p, "b_setval", atom(p, "$variable_names"), names);
            goal = binary(p, ",", binary(p, ":", atom(p, "system"), known), goal);
        }
        await(p, l, shown ? A_QUERY : A_DIRECTIVE, goal);
        return GOES_ON;
    }
    return ok ? GOES_ON : IN_SENTENCE;
}

/* A sentence as it was read, or as an expansion gave it. */
static Step statement(Pl *p, Load *l, Term *t, const Vars *vars) {
    Unit *u = l->unit;
    if (!p->strict && has(t, "end_of_file", 0)) {
        l->ended = true;
        l->queue = NULL;
        return GOES_ON;
    }
    if (!l->sentences && has(t, "begin_of_file", 0))
        return GOES_ON;
    /* A list stands for its elements. */
    if (pl_swi(p) && (pl_is_cell(p, t) || pl_is_nil(p, t))) {
        Term **items;
        size_t n;
        if (!pl_items(p, t, false, &items, &n))
            return IN_SENTENCE;
        Term *queue = l->queue ? l->queue : nil(p);
        while (n--)
            queue = cons(p, items[n], queue);
        l->queue = pl_copy(p, &l->passing, queue, false);
        return GOES_ON;
    }
    bool query = !p->strict && has(t, "?-", 1), directs = has(t, ":-", 1);
    if (u->must_be_module && !u->is_module &&
        !(directs && (has(arg(t, 0), "module", 2) || has(arg(t, 0), "encoding", 1)))) {
        pl_domain(p, "module_header", t);
        return IN_TEXT;
    }
    if (directs || query)
        return directive(p, l, arg(t, 0), query, vars);
    return source_clause(p, u, t) ? GOES_ON : pl_tag(t) == VARIABLE ? IN_TEXT : IN_SENTENCE;
}
/* The end of a text. What is wrong there can take several rounds. */
static Step finish_text(Pl *p, Load *l) {
    Unit *u = l->unit;
    if (u != &l->own) {
        pl_finish_reload(p);
        pop_load(p);
        return GOES_ON;
    }
    if (u->must_be_module && !u->is_module) {
        pl_domain(p, "module_header", atom(p, "end_of_file"));
        return IN_TEXT;
    }
    if (l->parts.count) {
        l->parts.count = 0;
        pl_error(p, "conditional_compilation_error", "unterminated", atom(p, l->in->origin));
        return IN_SENTENCE;
    }
    /* The end of a text ends its test unit, too. */
    if (u->test_unit) {
        u->module = u->outer_module;
        u->test_unit = NULL;
    }
    pl_finish_reload(p);
    check_exports(p, u);
    leave_text(p, l);
    l->closing = true;
    /* Every way to load a module file imports what it exports. */
    const Load *files = l->outer && l->outer->request == l->request ? l->outer : NULL;
    if (!u->is_module)
        return GOES_ON;
    return import_module(p, files ? files->target : NULL, u->module,
                         files ? files->asked.imports : NULL, files && files->asked.again)
               ? GOES_ON
               : IN_TEXT;
}
/* Go on with a text until a goal is needed, or by one sentence. */
static Step read_text(Pl *p, Load *l) {
    Unit *u = l->unit;
    if (l->queue && pl_is_cell(p, l->queue)) {
        Term *cell = l->queue;
        l->queue = arg(cell, 1);
        return statement(p, l, arg(cell, 0), NULL);
    }
    l->queue = NULL;
    if (l->closing) {
        Init *next = u->first;
        if (next) {
            u->first = next->next;
            l->goal = next->term;
            l->awaited = AN_INITIALIZER;
        } else
            pop_load(p);
        return GOES_ON;
    }
    if (l->ended || l->last || (l->stream && !stream_open(l)))
        return finish_text(p, l);
    if (l->passing.head)
        arena_reset(&l->passing, (ArenaMark){0});
    Vars vars = {0};
    bool swi = pl_swi(p);
    PlReading reading = {
        .syntax = p->syntax,
        .places = rewrites(p, u, 1, GOALS) || rewrites(p, u, GOALS + 1, HOOKS),
    };
    Input *in = l->in;
    in->functional = false;
    Term *t = pl_read_with(p, in, &vars, &reading);
    memcpy(l->at, reading.at, sizeof(l->at));
    p->source_line = in->term_line;
    Step step = GOES_ON;
    if (!t && p->error) {
        if (in->file && ferror(in->file))
            step = IN_TEXT;
        else if (skipping(l))
            p->error = NULL;
        else
            step = IN_SENTENCE;
    } else if (!t) {
        l->last = true;
        if (swi && u == &l->own && rewrites(p, u, 0, GOALS))
            step = expand(p, l, atom(p, "end_of_file"), NULL, NULL);
    } else {
        ++l->sentences;
        bool body = has(t, ":-", 2) || has(t, ":-", 1) || has(t, "-->", 2);
        bool ends = has(t, "end_of_file", 0) && u != &l->own;
        if (swi && conditional(p, l, t, &step))
            ;
        else if (skipping(l))
            ;
        else if (p->library_root && !ends &&
                 (in->functional || rewrites(p, u, 0, body ? HOOKS : GOALS)))
            step = expand(p, l, t, &vars, reading.place);
        else
            step = statement(p, l, t, &vars);
    }
    pl_drop(vars.items);
    return step;
}

/* Go on with the loads above BASE until one waits for a goal. NULL when
 * they are complete, or when their error has come down to BASE. */
static Load *go_on(Pl *p, const Load *base) {
    p->context = NULL;
    p->context_arity = 0;
    while (!p->error && p->loading != base) {
        Load *l = p->loading;
        if (l->awaited)
            return l;
        Mark before = mark(p);
        Input *at = l->reads ? l->in : asking_text(l->outer);
        Step step = l->reads ? read_text(p, l) : next_file(p, l);
        if (step != GOES_ON)
            fail_load(p, base, step, at);
        if (p->loading != base && p->loading->awaited)
            return p->loading;
        if (!p->error)
            pl_reset(p, before);
    }
    return NULL;
}
/* The awaited goal succeeded (0), failed (1) or raised the error of the
 * session (2). */
static void settle(Pl *p, const Load *base, int outcome) {
    Load *l = p->loading;
    Awaited what = l->awaited;
    l->awaited = NOTHING;
    if (what == A_CONDITION) {
        if (outcome == 0)
            l->parts.items[l->parts.count - 1] = READ;
        else if (outcome == 2)
            report(p, NULL);
    } else if (outcome == 2) {
        if (what == AN_INITIALIZER && pl_swi(p))
            report(p, NULL);
        else
            fail_load(p, base, IN_SENTENCE, NULL);
    } else if (outcome == 1 && what != AN_INITIALIZER)
        fprintf(p->err, "%s:%u: warning: directive failed\n", l->in->origin, l->in->line);
    else if (outcome == 1) {
        if (!p->load_status)
            p->load_status = 1;
        if (pl_swi(p))
            fprintf(p->err, "%s: warning: initialization goal failed\n", l->in->origin);
        else
            drop_loads(p, base);
    }
}

/* The goals of a load that a running goal began run in its own search.
 * '$load'(Load) asks which goal is next and tells the outcome. What an
 * expansion knows of its sentence does not concern the files. */
static const char driving[] =
    "'$load'(L) :- nb_current('$term', T), nb_current('$variable_names', N), !,"
    " b_setval('$term', []), b_setval('$variable_names', []), run(L),"
    " b_setval('$term', T), b_setval('$variable_names', N).\n"
    "'$load'(L) :- run(L).\n"
    "run(L) :- catch(goals(L), E, ( '$load_end'(L), throw(E) )).\n"
    "goals(L) :- '$load_goal'(L, G), !,"
    " ( catch(G, E, true) -> ( var(E) -> O = true ; O = raised(E) ) ; O = false ),"
    " '$load_outcome'(L, O), goals(L).\n"
    "goals(_).\n";
static bool define_driver(Pl *p, Name module) {
    static const Name names[] = {"$load", "run", "goals"};
    for (size_t i = 0; i < sizeof(names) / sizeof(*names); i++) {
        /* An earlier attempt can have ended for want of memory. */
        Pred *pred = pl_pred_in(p, module, intern(p, names[i]), 1, true);
        if (pred->all.count)
            pl_abolish(p, pred);
    }
    pl_module_text(p, module, NULL, 0, true, NULL);
    Input in = {.text = driving, .line = 1, .origin = module};
    for (;;) {
        Vars vars = {0};
        Term *clause = pl_read_with(p, &in, &vars, &(PlReading){.syntax = pl_plain_syntax(p)});
        pl_drop(vars.items);
        if (!clause)
            return !p->error;
        if (!pl_add(p, binary(p, ":", atom(p, module), clause), false, PL_SOURCE))
            return false;
    }
}
/* The load is known by its request, since an exception can have left other
 * loads above it. */
static bool resume_load(Pl *p, Term *id, const Load **base) {
    *base = NULL;
    if (pl_tag(id) != INTEGER)
        return pl_type(p, "integer", id);
    uint64_t request = (uint64_t)pl_i64(id);
    const Load *l = p->loading;
    while (l && l->request != request)
        l = l->outer;
    if (!l)
        return false;
    drop_loads(p, l);
    while (l && l->request == request)
        l = l->outer;
    *base = l;
    return true;
}
/* '$load_goal'(+Load, -Goal): the next goal. Fails when none remains. */
bool pl_load_next(Pl *p, Term *id, Term *goal) {
    const Load *base;
    if (!resume_load(p, id, &base))
        return false;
    const Load *l = go_on(p, base);
    if (!l)
        return false;
    Term *next = pl_copy(p, p->heap, l->goal, false);
    if (!has(next, ":", 2))
        next = binary(p, ":", atom(p, "user"), next);
    return unify(p, goal, next);
}
/* '$load_outcome'(+Load, +Outcome): true, false or raised(Ball). */
bool pl_load_outcome(Pl *p, Term *id, Term *outcome) {
    const Load *base;
    if (!resume_load(p, id, &base) || !p->loading->awaited)
        return false;
    bool raised = has(outcome, "raised", 1);
    if (raised)
        p->error = arg(outcome, 0);
    settle(p, base, raised ? 2 : !has(outcome, "true", 0));
    return !p->error;
}
/* '$load_terms'(+Load, +Sentences): what an expansion gives. */
bool pl_load_terms(Pl *p, Term *id, Term *terms) {
    const Load *base;
    if (!resume_load(p, id, &base))
        return false;
    Load *l = p->loading;
    l->queue = pl_copy(p, &l->passing, terms, false);
    return true;
}
/* '$load_end'(+Load): forget it. */
bool pl_load_end(Pl *p, Term *id) {
    const Load *base;
    if (resume_load(p, id, &base))
        drop_loads(p, base);
    return !p->error;
}
/* The text that is being read. */
static Load *current_text(Pl *p) {
    Load *l = p->loading;
    while (l && !(l->reads && l->inside))
        l = l->outer;
    return l;
}
/* A declaration as a goal speaks for the text that is loaded. */
bool pl_declare(Pl *p, Goal *g, Term *t) {
    (void)g;
    const Load *l = current_text(p);
    return declaration(p, l ? l->unit : NULL, NULL, arg(t, 0), declares_predicates(p, t));
}
bool pl_declare_meta(Pl *p, Goal *g, Term *t) {
    (void)g;
    return meta_declaration(p, NULL, arg(t, 0));
}
/* initialization/1, and '$initialization'/2 for any time but now. */
bool pl_initialization(Pl *p, Goal *g, Term *t) {
    (void)g;
    Name module = NULL;
    Term *goal = pl_strip_module(p, arg(t, 0), &module);
    Term *when = pl_arity(t) == 2 ? arg(t, 1) : atom(p, "after_load");
    Term *d = goal ? binary(p, "initialization", goal, when) : NULL;
    return d && schedule_init(p, current_text(p), module, d) == GOES_ON;
}
/* The module that gets the clauses which do not name one. */
Name pl_source_module(Pl *p) {
    const Load *l = current_text(p);
    return l ? l->unit->module : p->source_module;
}
void pl_set_source_module(Pl *p, Name module) {
    Load *l = current_text(p);
    if (l) {
        l->unit->module = module;
        l->unit->previous = NULL;
        memset(l->unit->hooks, 0, sizeof(l->unit->hooks));
    } else
        p->source_module = module;
}
/* '$load_clauses'(+Clauses): more clauses for the text. */
bool pl_load_clauses(Pl *p, Term *clauses) {
    Load *l = current_text(p);
    Term **items;
    size_t n;
    if (!l || !pl_items(p, clauses, false, &items, &n))
        return false;
    bool ok = true;
    for (size_t i = 0; ok && i < n; i++)
        ok = source_clause(p, l->unit, items[i]);
    return ok;
}
/* '$load_defines'(+Module, +Name, +Arity): the text has clauses for it. */
bool pl_load_defines(Pl *p, Term *module, Term *name, Term *arity) {
    Load *l = current_text(p);
    Pred *pred = l ? pl_pred_in(p, has(module, "user", 0) ? NULL : pl_name(module), pl_name(name),
                                (unsigned)pl_i64(arity), false)
                   : NULL;
    return pred && *local_flags(l->unit, pred) & HAS_CLAUSES;
}
/* '$expansion_hooks'(-Module, -Sentences, -Goals): what rewrites the text,
 * or the program's own module, and '$goal_hooks'(+Module, -Goals). */
bool pl_load_hooks(Pl *p, Term *module, Term *sentences, Term *goals) {
    Unit none = {0}, *u = &none;
    const Load *l = current_text(p);
    if (!sentences) {
        none.module = has(module, "user", 0) ? NULL : pl_name(module);
        none.library = none.module && pl_library_module(p, none.module);
        find_hooks(p, none.module, none.hooks, false);
    } else if (l)
        u = l->unit;
    if (sentences)
        unit_hooks(p, u);
    return (!sentences ||
            (unify(p, module, atom(p, module_name(u->module))) &&
             unify(p, sentences, hook_lists(p, u->module, u->library, u->hooks, 0)))) &&
           unify(p, goals, hook_lists(p, u->module, u->library, u->hooks, GOALS));
}
/* '$load_context'(+Key, -Value): where the text is, and what it is. */
bool pl_load_context(Pl *p, Term *key, Term *value) {
    const Load *l = current_text(p);
    if (has(key, "module", 0))
        return unify(p, value, atom(p, module_name(l ? l->unit->module : NULL)));
    if (!l)
        return false;
    if (has(key, "reload", 0))
        return p->reload && unify(p, value, atom(p, "true"));
    if (has(key, "source", 0))
        return unify(p, value, atom(p, l->unit->origin));
    if (has(key, "file", 0))
        return unify(p, value, atom(p, p->source_origin));
    if (has(key, "directory", 0))
        return unify(p, value, atom(p, p->source_directory));
    if (has(key, "stream", 0))
        return stream_open(l) && unify(p, value, pl_stream_term(p, l->stream));
    return has(key, "term_position", 0) && unify(p, value, pl_position(p, l->at));
}

/* Run the goals of the program's own text, one after the other. */
static int drive(Pl *p) {
    PlGuard guard;
    Mark before = mark(p);
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        fail_load(p, NULL, IN_LOAD, NULL);
    }
    if (p->error)
        fail_load(p, NULL, IN_LOAD, NULL);
    int pending = 0;
    const Load *l;
    while (!p->halt && (l = go_on(p, NULL))) {
        Term *goal = l->goal;
        bool query = l->awaited == A_QUERY;
        if (query) {
            Vars vars = {0};
            for (Term *n = arg(goal, 0); pl_is_cell(p, n); n = arg(n, 1)) {
                Variable x = {pl_name(arg(arg(n, 0), 0)), arg(arg(n, 0), 1), 1};
                PUSH_TEMP(vars.items, vars.len, vars.cap, x);
            }
            pl_drop(p->run.vars.items);
            pl_keep(vars.items);
            p->run.vars = vars;
            goal = arg(goal, 1);
        }
        int rc = source_goal(p, goal, query);
        if (p->halt)
            break;
        if (rc == 3) {
            pending = rc;
            break;
        }
        settle(p, NULL, rc);
        pl_prune(p, 0);
        p->active = false;
        p->run.vars.len = 0;
        pl_reset(p, before);
    }
    drop_loads(p, NULL);
    pl_leave(&guard);
    return p->halt ? p->exit_code : pending ? pending : p->load_status;
}
/* Start with the text of a program. */
static void open_program(Pl *p, FILE *file, Name path, Name text) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        report(p, NULL);
        drop_loads(p, NULL);
    } else {
        p->opening = file;
        Load *l = push_load(p, 0);
        path = intern(p, path);
        if (file && pl_swi(p)) {
            l->stream = pl_source_stream(p, file, path);
            l->stream_id = l->stream->id;
            l->stream_origin = path;
            l->owns_stream = true;
            l->in = &l->stream->input;
        } else {
            l->file = file;
            p->opening = NULL;
            l->text = (Input){.file = file, .text = text, .origin = path, .line = 1};
            l->in = &l->text;
        }
        begin_text(p, l, path, NULL, NULL);
    }
    pl_leave(&guard);
}
int cetta_prolog_load(Pl *p, const char *path, const char *text) {
    if (p->active)
        return 2;
    cetta_prolog_close(p);
    FILE *file = !text && path ? fopen(path, "r") : NULL;
    if (!text && !file) {
        fprintf(p->err, "cannot read Prolog file: %s\n", strerror(errno));
        return 2;
    }
    p->load_status = 0;
    p->load_ended = false;
    /* The directives of a file run while it is read. */
    CettaTermDomainScope scope = {0};
    int result = 2;
    if (p->symbols == g_symbols || cetta_term_domain_enter(p->domain, &scope)) {
        open_program(p, file, path ? path : "<source>", text);
        result = drive(p);
    } else if (file)
        fclose(file);
    cetta_term_domain_leave(&scope);
    if (result != 3)
        cetta_prolog_close(p);
    return result;
}

/* A goal that is running asks for files. Ordinary sentences are handled at
 * once. If a goal is needed, a goal that drives the rest comes back in the
 * saved arena. */
static bool begin_load(Pl *p, Name module, Name origin, Term *d, Term **rest) {
    const Load *base = p->loading;
    uint64_t request = ++p->load_requests;
    Name text = p->source_origin;
    struct PlReload *reload = p->reload;
    PlGuard guard;
    *rest = NULL;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        drop_loads(p, base);
        p->source_origin = text;
        p->reload = reload;
    } else {
        p->context = NULL;
        p->context_arity = 0;
        if (request_files(p, request, module, origin, d) == GOES_ON && go_on(p, base)) {
            Name own = intern(p, "system_loading");
            /* The driver's clauses belong to no text. The one that was begun
             * remains the current text. */
            Name begun = p->source_origin;
            struct PlReload *former = p->reload;
            p->source_origin = NULL;
            p->reload = NULL;
            p->drives_loads = p->drives_loads || define_driver(p, own);
            p->source_origin = begun;
            p->reload = former;
            Term *goal = unary(p, "$load", integer(p, (int64_t)request));
            if (p->drives_loads)
                *rest = pl_copy(p, p->saved, binary(p, ":", atom(p, own), goal), false);
        }
    }
    pl_leave(&guard);
    return !p->error;
}

static Name load_origin(Pl *p) {
    return p->source_origin ? p->source_origin : "<query>";
}
/* A goal that is running loads a unit. What remains to be done stays valid
 * until pl_end_load releases it. */
bool pl_begin_load(Pl *p, Term *d, Term ***goals, size_t *n, ArenaMark *mark) {
    *mark = arena_mark(p->saved);
    *goals = pl_raw(p->saved, sizeof(**goals));
    bool ok = begin_load(p, NULL, load_origin(p), d, *goals);
    *n = ok && **goals;
    return ok;
}
void pl_end_load(Pl *p, ArenaMark mark) {
    arena_reset(p->saved, mark);
}

static bool discover(Pl *p, Autoload *a) {
    bool lib = has(a->spec, "library", 1);
    Name name = lib                  ? library_name(p, arg(a->spec, 0), 0)
                : file_name(a->spec) ? pl_name(a->spec)
                                     : NULL;
    Name path;
    FILE *file =
        name && (!lib || p->library_root) ? open_source(p, a->origin, name, lib, &path) : NULL;
    if (!file)
        return false;
    Input in = {.file = file, .origin = path, .line = 1};
    Vars vars = {0};
    Term *header = pl_read_with(p, &in, &vars, &(PlReading){.syntax = pl_plain_syntax(p)});
    pl_drop(vars.items);
    fclose(file);
    p->opening = NULL;
    if (!header || !has(header, ":-", 1) || !has(arg(header, 0), "module", 2))
        return false;
    Term *module = arg(arg(header, 0), 0), *exports = arg(arg(header, 0), 1);
    if (!pl_items(p, exports, false, NULL, NULL))
        return false;
    a->defines = is_atom(module) ? intern(p, pl_name(module)) : NULL;
    a->exports = pl_copy(p, &p->db, exports, false);
    return true;
}
/* The flag autoload concerns the program. The built-ins that a library
 * defines, and what the libraries need themselves, load without it. */
static bool always_loads(Pl *p, const Autoload *a) {
    if (a->module)
        return pl_library_module(p, a->module);
    Term *name = has(a->spec, "library", 1) ? arg(a->spec, 0) : NULL;
    return name && has(name, "/", 2) && has(arg(name, 0), "system", 0);
}
/* The declaration LIST has for MODULE that provides NAME/ARITY, if any. */
static Autoload *providing(Pl *p, Autoload *list, Name module, Name name, unsigned arity) {
    for (int pass = 1; pass >= 0; --pass) {
        for (Autoload *a = list; a; a = a->next) {
            if (a->module != module || a->explicit != pass)
                continue;
            if (!p->autoload_enabled && !always_loads(p, a))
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
/* The libraries that load without a declaration, as the library's own list
 * names them. It is read when a predicate is first missing. */
static Autoload *catalog(Pl *p) {
    if (p->catalog_read || !p->library_root)
        return p->catalog;
    Name path;
    FILE *file = open_source(p, "", "autoload", true, &path);
    Input in = {.file = file, .origin = path, .line = 1};
    /* An earlier reading can have ended for want of memory. */
    p->catalog = NULL;
    while (file) {
        Vars vars = {0};
        Term *spec = pl_read_with(p, &in, &vars, &(PlReading){.syntax = pl_plain_syntax(p)});
        pl_drop(vars.items);
        if (!spec) {
            fclose(file);
            p->opening = file = NULL;
        } else
            declare(p, &p->catalog, NULL, in.origin, spec, NULL);
    }
    p->catalog_read = true;
    return p->catalog;
}
/* A module's own declarations come first, then those of user, which load into
 * every module, and the library's list last. A call can also name the module
 * of a library that is not loaded yet. */
static Autoload *provider(Pl *p, Name module, Name name, unsigned arity) {
    Autoload *a = providing(p, p->autoload, module, name, arity);
    if (!a && module && !p->error)
        a = providing(p, p->autoload, NULL, name, arity);
    if (!a && !p->error)
        a = providing(p, catalog(p), NULL, name, arity);
    if (!a && !p->error && module && !pl_library_module(p, module) &&
        (p->autoload_enabled || *module == '$'))
        for (a = p->catalog; a && a->defines != module;)
            a = a->next;
    return a;
}
/* clause/2,3 load a predicate only where a declaration names it. A library
 * that would provide it to a call does not make its clauses visible. */
bool pl_auto_clauses(Pl *p, Name module, Name name, unsigned arity) {
    return !pl_reserved(p, name, arity) &&
           (pl_auto_declared(p, module, name, arity) ||
            (module && pl_auto_declared(p, NULL, name, arity)));
}
/* Is it a built-in that a library defines, loaded or not? */
bool pl_library_builtin(Pl *p, Name name, unsigned arity) {
    const Autoload *a = providing(p, catalog(p), NULL, name, arity);
    return a && always_loads(p, a);
}
/* All of them that the pattern Name/Arity, or a variable, stands for. */
void pl_library_builtin_rows(Pl *p, Rows *rows, Term *pattern) {
    Term *name = pl_tag(pattern) == VARIABLE ? NULL : arg(pattern, 0);
    Term *arity = name ? arg(pattern, 1) : NULL;
    for (Autoload *a = catalog(p); a; a = a->next) {
        if (!always_loads(p, a) || (!a->exports && !discover(p, a)))
            continue;
        for (Term *list = a->exports; pl_is_cell(p, list); list = arg(list, 1)) {
            Term *x = arg(list, 0);
            if (has(x, "/", 2) &&
                (!name || ((pl_tag(name) == VARIABLE || pl_name(name) == pl_name(arg(x, 0))) &&
                           (pl_tag(arity) == VARIABLE || pl_i64(arity) == pl_i64(arg(x, 1))))))
                pl_add_row(p, rows, pl_indicator(p, pl_name(arg(x, 0)), pl_i64(arg(x, 1))), NULL,
                           NULL);
        }
    }
}
/* The file, without its extension, that a call of the predicate loads. */
Name pl_autoload_file(Pl *p, Name module, Name name, unsigned arity) {
    const Autoload *a = provider(p, module, name, arity);
    if (!a)
        return NULL;
    bool lib = has(a->spec, "library", 1);
    Name file = lib ? library_name(p, arg(a->spec, 0), 0) : file_name(a->spec) ? pl_name(a->spec)
                                                                               : NULL;
    Name path;
    FILE *text = file ? open_source(p, a->origin, file, lib, &path) : NULL;
    if (!text)
        return NULL;
    fclose(text);
    p->opening = NULL;
    size_t n = strlen(path);
    char *stem = pl_raw(p->heap, n + 1);
    memcpy(stem, path, n + 1);
    if (n > 3 && !strcmp(path + n - 3, ".pl"))
        stem[n - 3] = 0;
    return stem;
}
static Term *autoload_request(Pl *p, Autoload *a, Name name, unsigned arity) {
    Term *list = nil(p);
    if (declares(p, a->exports, name, arity))
        list = cons(p, pl_indicator(p, name, arity), list);
    return binary(p, "use_module", a->spec, list);
}
static bool provided(Pl *p, Name module, Name name, unsigned arity) {
    Pred *pred = pl_pred_in(p, module, name, arity, false);
    return (pred && pred->defined) ||
           pl_error(p, "existence_error", "procedure", pl_indicator(p, name, arity));
}
/* The same for a predicate that is missing: 0 when no declaration provides
 * it, 1 after loading it, with what remains to be done as for pl_begin_load,
 * and -1 when the load fails. The call is to be retried after that. */
int pl_begin_autoload(Pl *p, Name module, Name name, unsigned arity, Term ***goals,
                      size_t *n, ArenaMark *mark) {
    *mark = arena_mark(p->saved);
    *goals = NULL;
    *n = 0;
    Autoload *a = provider(p, module, name, arity);
    if (!a)
        return p->error ? -1 : 0;
    *goals = pl_raw(p->saved, sizeof(**goals));
    if (!begin_load(p, module, a->origin, autoload_request(p, a, name, arity), *goals))
        return -1;
    *n = **goals != NULL;
    return *n || provided(p, module, name, arity) ? 1 : -1;
}
Term *pl_unloaded_subject(Pl *p, Term *t, Name *module) {
    /* A reference already determines the occurrence. Its head and
     * module are output patterns, which can both be free. */
    if (has(t, "clause", 3) && pl_tag(arg(t, 2)) != VARIABLE)
        return NULL;
    *module = NULL;
    Term *head = arg(t, 0);
    for (; has(head, ":", 2); head = arg(head, 1)) {
        if (!is_atom(arg(head, 0)))
            return NULL;
        *module = has(arg(head, 0), "user", 0) ? NULL : pl_name(arg(head, 0));
    }
    if (pl_tag(head) != FUNCTOR)
        return NULL;
    if (pl_reserved(p, pl_name(head), pl_arity(head)))
        return NULL;
    Pred *pred = pl_pred_in(p, *module, pl_name(head), pl_arity(head), false);
    return (!pred || !pred->defined) &&
                   (has(t, "predicate_property", 2) ||
                    pl_auto_clauses(p, *module, pl_name(head), pl_arity(head)))
               ? head : NULL;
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
            if (p->typein)
                query = binary(p, ":", atom(p, p->typein), query);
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
            if (p->typein)
                fprintf(stdout, "%s:  ", p->typein);
            fputs("?- ", stdout);
            fflush(stdout);
        }
        if (read_query(p, in, false)) {
            pl_diagnostic(p, in);
            cetta_prolog_close(p);
            continue;
        }
        if (!p->active)
            break;
        int rc = run(p, interactive ? ON_REQUEST : ALL_ANSWERS, true);
        if (rc == 3)
            return rc;
        if (p->error)
            pl_diagnostic(p, NULL);
        cetta_prolog_close(p);
    }
    return p->exit_code;
}
static int startup_goal(Pl *p, Term *goal) {
    cetta_prolog_close(p);
    PlGuard guard;
    pl_enter(p, &guard);
    int rc;
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        rc = 2;
    } else
        rc = source_goal(p, pl_copy(p, p->heap, goal, false), false);
    pl_leave(&guard);
    if (p->error)
        pl_diagnostic(p, NULL);
    return rc;
}

/* Both source entry points use the same library catalog. The list
 * module is available by qualification before any unqualified import. */
int pl_swi_libraries(Pl *p, const char *root) {
    char path[PATH_MAX + sizeof("/lib/prolog/")];
    if (!root || !*root)
        return 0;
    int n = snprintf(path, sizeof(path), "%s/lib/prolog/", root);
    if (n < 0 || (size_t)n >= sizeof(path))
        return 2;
    SymbolId id = symbol_try_intern_cstr(p->symbols, path);
    if (!id)
        return 2;
    p->library_root = symbol_bytes(p->symbols, id);
    return 0;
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
    /* In SWI-Prolog a program whose errors were passed over runs. The status
     * tells of them, unless the program or its user decides it. */
    int loaded = pl_swi(p) && (rc == 1 || rc == 2) && !p->load_ended ? rc : 0;
    if (loaded && !p->halt)
        rc = 0;
    if (!rc && !p->halt && query) {
        Input in = {.text = query, .line = 1, .origin = "<query>"};
        rc = read_query(p, &in, true);
        if (rc)
            pl_diagnostic(p, &in);
        else {
            rc = run(p, ALL_ANSWERS, true);
            if (p->error)
                pl_diagnostic(p, NULL);
        }
    }
    for (Init *i = p->startup; !rc && !p->halt && i; i = i->next)
        rc = startup_goal(p, i->term);
    if (!rc && !p->halt && p->main_goal) {
        rc = startup_goal(p, p->main_goal);
        loaded = 0;
    }
    if (!rc && !p->halt && interactive)
        rc = repl(p);
    else if (!rc && !p->halt)
        rc = loaded;
    cetta_term_domain_leave(&scope);
    cetta_prolog_free(p);
    return rc;
}
