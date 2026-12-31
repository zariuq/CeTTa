#define _POSIX_C_SOURCE 200809L
#include "sources.h"
#include "petta_runtime.h"
#include "foreign.h"
#include "binding/frame_schema.h"
#include "src/library.h"
#include "u64_index.h"
#include "parallel_executor.h"
#include <unistd.h>
#include <sys/stat.h>
#include <errno.h>

static void drop_loads(Pl *, const struct PlLoad *);
static void declare_hooks(Pl *);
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
    p->last_task = 1; /* the main thread */
    /* call, exit, fail, redo, cut_call and exception */
    p->trace.visible = p->trace.leash = 1 | 2 | 4 | 8 | 64 | 256;
    p->clauses = malloc(sizeof(*p->clauses));
    if (!p->clauses) {
        cetta_term_domain_release(p->domain);
        free(p);
        return NULL;
    }
    p->clauses->epoch = 1;
    p->clauses->paths = NULL;
    p->clauses->older = NULL;
    p->clauses->read = false;
    p->heap = &p->spaces[0];
    p->saved = &p->spaces[1];
    Arena *arenas[] = {&p->clauses->arena, &p->db, &p->index, p->heap, p->saved, &p->scratch};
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
    pl_enter_builtins(p);
    p->lists.nil_is_term = pl_swi(p);
    p->lists.cell = symbol_try_intern_cstr(p->symbols, pl_swi(p) ? "[|]" : ".");
    p->lists.nil = symbol_try_intern_cstr(p->symbols, "[]");
    if (!p->lists.cell || !p->lists.nil)
        pl_exhausted();
    p->system = intern(p, "system");
    if (pl_swi(p) && !(p->dict = symbol_try_intern_cstr(p->symbols, PL_DICT)))
        pl_exhausted();
    p->list_cons = symbol_bytes(p->symbols, p->lists.cell);
    p->list_nil = symbol_bytes(p->symbols, p->lists.nil);
    p->fact = (Code){.op = SUCCEED, .term = pl_constant(p, "true")};
    p->conversion = !pl_swi(p); /* SWI-Prolog keeps the table, but does not use it */
    p->user_syntax = pl_plain_syntax(p);
    p->unicode_atoms = p->user_syntax.unicode_atoms;
    /* Construct this once, before a query can exhaust its workspace. */
    pl_error(p, "resource_error", "memory", NULL);
    p->memory_error = pl_copy(p, &p->db, p->error, false);
    p->error = NULL;
    arena_reset(p->heap, (ArenaMark){0});
    p->type_check = intern(p, "loose");
    p->unknown_option = intern(p, "ignore");
    p->cycles = CETTA_CYCLE_CLOSE;
    p->budget = -1;
    p->requested_stack = p->stack_limit = pl_swi(p) ? PL_STACK_LIMIT : SIZE_MAX;
    cetta_wall_time(&p->statistics.started);
    p->autoloads = PL_DECLARED_FILES | PL_USER_LIBRARIES | PL_LIBRARIES;
    p->style = 22;
    p->agc_margin = pl_swi(p) ? 10000 : 0;
    p->prompt = profile == CETTA_PROFILE_PROLOG_SWI ? intern(p, "|: ") : NULL;
    pl_operators(p);
    if (!pl_space_new(p))
        pl_exhausted();
    p->in = pl_standard_stream(p, in, "user_input", "read");
    p->out = pl_standard_stream(p, out, "user_output", "append");
    pl_standard_stream(p, err, "user_error", "append");
    if (pl_swi(p))
        declare_hooks(p);
    p->names.first = p->names.since = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
    pl_leave(&guard);
    return p;
}
void pl_free_execution(Pl *p) {
    pl_finish_query(p);
    /* Cancellation can cross a suspended directive in this query. */
    drop_loads(p, NULL);
    pl_drop_undos(p);
    pl_drop_conditions(p, 0);
    pl_prune(p, 0);
    while (p->journal.depth)
        pl_end_transaction(p, 0, false);
    free(p->journal.items);
    p->journal = (PlJournal){0};
    pl_unlock_all(p);
    pl_leave_tables(p);
    pl_finish_views(p, 0, false);
    pl_release_local_rows(p);
    pl_drop_flags(&p->local_flags);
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
    free(p->run.conditions);
    pl_free_collections(p);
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
    if (p->tasks) {
        pl_finish_query(p);
        pl_free_tasks(p);
    }
    pl_drop_spies(p, NULL, 0);
    pl_free_execution(p);
    pl_sweep_views(p, true);
    pl_workers_free(p);
    pl_free_mailboxes(p);
    pl_free_mutexes(p);
    pl_free_handles(p);
    pl_free_profile(p);
    cetta_answer_storage_account_release(p->records);
    pl_host_free(p);
    pl_free_streams(p);
    pl_free_reactions(p);
    free(p->name_symbols);
    free(p->names.held);
    free(p->names.functors);
    cetta_u64_index_free(&p->names.functors_seen);
    if (p->random_state)
        cetta_petta_runtime_state_free(p->random_state);
    pl_free_flags(p);
    pl_free_functions(p);
    pl_free_sources(p);
    free(p->assigned.items);
    free(p->directives);
    pl_free_counters(p);
    cetta_u64_index_free(&p->kinds);
    cetta_u64_index_free(&p->functions);
    pl_space_free(p);
    pl_release_older(p, 0);
    arena_free(&p->clauses->arena);
    free(p->clauses);
    for (Pred *pred = p->predicates.first; pred; pred = pred->later)
        pl_unwrap(pred);
    free(p->predicates.table);
    arena_free(&p->index);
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
    pl_drop_undos(p);
    pl_drop_conditions(p, 0);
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
    if (p->caller && !p->run.self)
        pl_unlock_all(p);
    if (p->active && !p->caller && (p->tasks || p->mailboxes || p->mutexes || p->handles))
        pl_collect_resources(p, true);
    p->run.trailed = p->run.vars.len = 0;
    p->run.vars.attributes = NULL;
    p->run.vars.quotations = NULL;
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
    if (p->views)
        pl_sweep_views(p, false);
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
        fprintf(p->err, "%s:%u:%u: ", in->origin,
                in->error_line ? in->error_line : (unsigned)in->at.line,
                in->error_line ? in->error_column : (unsigned)in->at.column);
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
static void report_diagnostic(Pl *p, Input *at) {
    pl_diagnostic(p, at);
    p->error = NULL;
    p->statistics.errors++;
}
static void report(Pl *p, Input *at) {
    report_diagnostic(p, at);
    p->load_status = 2;
}
static Name module_name(Name module) {
    return module ? module : "user";
}
/* What was thrown. The end of a search puts a ball that nothing caught into an error. */
static Term *thrown(Term *error) {
    bool wraps = has(error, "error", 2) && has(arg(error, 1), "uncaught", 1);
    return wraps ? arg(arg(error, 1), 0) : error;
}
/* The error of the session is no more than a message. */
static void complain(Pl *p, Input *at) {
    if (p->error != p->memory_error && pl_tell(p, "error", thrown(p->error)))
        p->error = NULL;
    else
        report_diagnostic(p, at);
}
/* What the module INTO has itself takes the place of an import from FROM. */
void pl_weak_import(Pl *p, Name into, Name name, unsigned arity, Name from) {
    Term *is = binary(p, ":", atom(p, module_name(from)), pl_indicator(p, name, arity));
    if (!pl_tell(p, "warning", binary(p, "ignored_weak_import", atom(p, module_name(into)), is)))
        fprintf(p->err, "warning: local definition of %s:%s/%u overrides weak import from %s\n",
                module_name(into), name, arity, module_name(from));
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
                p->next_prompt = "";
                Input *in = &p->user[PL_USER_INPUT]->input;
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
    INTRODUCED = 32,
    CLAUSABLE = 64
};
/* An include splices into the same text. An ensure_loaded directive
 * starts a separate text, possibly defining the very same predicate. */
typedef struct {
    PlInit *first, *last;
    Pred *previous;
    Name module;
    Name origin;
    CettaU64Index index;
    uint8_t *flags;
    size_t count, capacity;
    Term *exports;
    Pred *hooks[HOOKS]; /* of its module */
    /* The unit comes from CeTTa's library directory, or is one of those
     * that stand for built-ins, which no program can change. */
    bool library, builtin;
    bool is_module, must_be_module;
    Term *named;   /* the module of the text gets this name instead of its own */
    bool replaces; /* and takes the place of one that another text has made */
    Name said;     /* the file of the last sentence that went to a quick load file */
    bool whole;    /* to which everything goes that is no library */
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
                    {"module_transparent", 0, PL_TRANSPARENT},
                    {"$hide", 0, PL_HIDDEN},
                    {"$clausable", CLAUSABLE, 0},
                    {"$notransact", 0, PL_NOT_UNDONE}};
typedef struct Declaration Declaration;
/* The first three are those of the standard. */
static const Declaration *declares_predicates(const Pl *p, Name name) {
    size_t n = pl_swi(p) ? sizeof(declarations) / sizeof(*declarations) : 3;
    for (size_t i = 0; i < n; i++)
        if (!strcmp(name, declarations[i].name))
            return &declarations[i];
    return NULL;
}
static const Declaration *declaring(const Pl *p, Term *d) {
    return pl_tag(d) == FUNCTOR && pl_arity(d) == 1 ? declares_predicates(p, pl_name(d)) : NULL;
}
/* AROUND is what PART stands in. */
static PlDeclared *declared(Pl *p, Atom *part, const PlDeclared *around, bool listed,
                            PlDeclared *next) {
    PlDeclared *d = pl_raw(&p->scratch, sizeof(*d));
    *d = *around;
    d->next = next;
    d->part = part;
    d->listed = listed;
    return d;
}
PlDeclared *pl_declared(Pl *p, Atom *x, Name module) {
    x = pl_ordered_image(p, x);
    if (!pl_is_cyclic(x))
        return declared(p, x, &(PlDeclared){.module = module}, false, NULL);
    pl_atom_type(p, "acyclic_term", x);
    return NULL;
}
/* Opens comma terms and lists until the first of OPEN is neither. In
 * SWI-Prolog a list is a comma term that can end in []. False at the end, and
 * with an error. */
static bool next_declaration(Pl *p, PlDeclared **open, bool modes) {
    for (PlDeclared *d; (d = *open);) {
        d->part = pl_value(p, d->part);
        if (d->listed && !pl_swi(p) && !pl_has(d->part, "/", 2) &&
            (p->strict || !pl_has(d->part, "//", 2)))
            return pl_atom_type(p, "predicate_indicator", d->part);
        if (pl_swi(p) && !(d->part = pl_unqualified(p, d->part, modes ? "mode" : "atom", &d->module)))
            return false;
        Atom *x = d->part, *item;
        if (pl_has(x, ",", 2) || (!modes && pl_swi(p) && pl_has(x, "[|]", 2))) {
            d->part = pl_part(p, x, 0);
            d->next = declared(p, pl_part(p, x, 1), d, false, d->next);
            continue;
        }
        if (pl_swi(p)) {
            if (modes || !cetta_term_is_nil(x, p->lists))
                return true;
            *open = d->next;
            continue;
        }
        PlListWalk walk = pl_walk_list(x);
        PlListPart part = pl_next_item(p, &walk, &item);
        if (part == PL_LIST_OPEN || part == PL_NO_LIST)
            return true;
        PlDeclared **end = open;
        for (; part == PL_ITEM; part = pl_next_item(p, &walk, &item)) {
            *end = declared(p, item, d, true, NULL);
            end = &(*end)->next;
        }
        if (part != PL_LIST_END)
            return part == PL_LIST_OPEN ? pl_instantiation(p) : pl_atom_type(p, "list", x);
        *end = d->next;
    }
    return false;
}
bool pl_next_declared(Pl *p, PlDeclared **open) {
    return next_declaration(p, open, false);
}
/* Of options that exclude each other the last one counts. */
static bool declared_option(Pl *p, PlDeclared *d, Atom *x, bool table) {
    enum { TABLES = 1, OTHERS = 2, BOTH_KINDS = 3 };
    static const struct {
        Name name;
        unsigned char sets, clears, use;
    } options[] = {{"incremental", PL_INCREMENTAL, PL_UNFOLLOWED, BOTH_KINDS},
                   {"monotonic", PL_MONOTONIC, PL_UNFOLLOWED, BOTH_KINDS},
                   {"opaque", PL_UNFOLLOWED, PL_CURRENT, BOTH_KINDS},
                   {"lazy", PL_LAZY, 0, BOTH_KINDS},
                   {"shared", PL_SHARED, 0, BOTH_KINDS},
                   {"private", 0, PL_SHARED, TABLES},
                   {"subsumptive", PL_SUBSUMPTIVE, 0, TABLES},
                   {"variant", 0, PL_SUBSUMPTIVE, TABLES}};
    static const struct {
        Name name, stands_for;
        unsigned char use;
    } others[] = {{"dynamic", "dynamic", TABLES},
                  {"local", "thread_local", OTHERS},
                  {"multifile", "multifile", OTHERS},
                  {"discontiguous", "discontiguous", OTHERS},
                  {"volatile", "volatile", OTHERS}};
    unsigned use = table ? TABLES : OTHERS;
    if (x->kind == ATOM_VAR)
        return pl_instantiation(p);
    for (size_t i = 0; i < sizeof(options) / sizeof(*options); ++i)
        if (options[i].use & use && pl_has(x, options[i].name, 0)) {
            d->kept = (d->kept & ~options[i].clears) | options[i].sets;
            return true;
        }
    for (size_t i = 0; i < sizeof(others) / sizeof(*others); ++i)
        if (others[i].use & use && pl_has(x, others[i].name, 0)) {
            d->also |= 1u << (declares_predicates(p, others[i].stands_for) - declarations);
            return true;
        }
    if (table && (pl_has(x, "subgoal_abstract", 1) || pl_has(x, "answer_abstract", 1) ||
                  pl_has(x, "max_answers", 1))) {
        Atom *n = pl_part(p, x, 0);
        bool disabled = pl_has(n, "false", 0);
        if (n->kind == ATOM_VAR)
            return pl_instantiation(p);
        if (!disabled && !(pl_is_int64(n) && n->ground.ival >= 0))
            return pl_atom_domain(p, "nonneg_or_false", n);
        uint64_t *field = pl_has(x, "subgoal_abstract", 1) ? &d->limits.subgoal
                          : pl_has(x, "answer_abstract", 1) ? &d->limits.answer : &d->limits.count;
        *field = disabled ? 0 : (uint64_t)n->ground.ival + 1;
        return true;
    }
    if (!table && pl_has(x, "abstract", 1)) {
        Atom *n = pl_part(p, x, 0);
        if (!(pl_is_int64(n) && n->ground.ival >= 0))
            return pl_atom_domain(p, "nonneg_or_false", n);
        d->kept |= PL_ABSTRACT;
        return true;
    }
    return pl_atom_domain(p, table ? "table_option" : "predicate_option", x);
}
bool pl_declared_options(Pl *p, PlDeclared *d, bool table) {
    PlDeclared *open = declared(p, pl_part(p, d->part, 1), d, false, NULL);
    d->part = pl_part(p, d->part, 0);
    while (open) {
        Atom *x = pl_value(p, open->part);
        open = open->next;
        if (pl_has(x, ",", 2)) {
            open = declared(p, pl_part(p, x, 1), d, false, open);
            open = declared(p, pl_part(p, x, 0), d, false, open);
        } else if (!declared_option(p, d, x, table))
            return false;
    }
    return true;
}
/* Keep the author of each declaration. A fresh reading can drop
 * one file's contributions even when the clause bodies are unchanged.
 * A declaration made by a query has no file. Dynamic storage and
 * thread ownership survive a reload until the predicate is abolished. */
typedef struct PlDefinitionNote {
    struct PlDefinitionNote *next;
    Name file, uses, modes;
    uint64_t use_order, mode_order;
    uint32_t outputs;
    unsigned char marks;
    bool discontiguous, clausable;
} DefinitionNote;

static DefinitionNote *note_for(Pl *p, Pred *pred) {
    for (DefinitionNote *d = pred->declarations; d; d = d->next)
        if (d->file == p->source_origin)
            return d;
    DefinitionNote *d = pl_alloc(&p->db, sizeof(*d));
    d->file = p->source_origin;
    d->next = pred->declarations;
    return pred->declarations = d;
}

/* U is NULL for a goal that runs while no text is loaded. */
static bool declare_predicate(Pl *p, Unit *u, const PlDeclared *open, const Declaration *what) {
    unsigned kind = what->kind;
    Atom *x = open->part;
    if (x->kind == ATOM_VAR)
        return pl_instantiation(p);
    Pred *pred = pl_indicated(p, open->module, x, true);
    if (!pred)
        return false;
    if (p->protect_static_code && (kind == CLAUSABLE || kind == DYNAMIC) &&
        pred->defined && !pred->dynamic && pred->all.first)
        return pl_atom_permission(p, "modify", "static_procedure", x);
    if (kind == CLAUSABLE) {
        note_for(p, pred)->clausable = true;
        return pred->clausable = true;
    }
    if ((what->marks & PL_THREAD_LOCAL) && !(pred->marks & PL_THREAD_LOCAL)) {
        /* An existing definition has a public storage class even
         * before the next edition has read its first clause. */
        for (const Link *l = p->reload ? pred->all.first : NULL; l; l = l->next)
            if (pl_committed(l->clause))
                return pl_permission(p, "modify", "static_procedure", pl_owner_indicator(p, pred));
        Cursor cur = pl_open_rows(p, pred);
        if (pl_take(p, &cur))
            return pl_permission(p, "modify", "static_procedure", pl_owner_indicator(p, pred));
    }
    if (what->marks && !(what->marks & PL_THREAD_LOCAL))
        note_for(p, pred)->marks |= what->marks;
    pred->marks |= what->marks;
    if (open->kept)
        pred->kept = (pred->kept & (open->kept & PL_UNFOLLOWED ? ~PL_CURRENT : ~PL_UNFOLLOWED)) | open->kept;
    pl_enclose(pred);
    if (!kind)
        return true;
    if (kind == NONTERMINAL)
        return pred->nonterminal = true;
    if (p->strict) {
        uint8_t *flags = local_flags(u, pred);
        if ((*flags & HAS_CLAUSES) && !(*flags & kind))
            return pl_atom_permission(p, "declare", "late_declaration", x);
        if (kind == DYNAMIC && pred->sourced && !pred->dynamic)
            return pl_atom_permission(p, "modify", "static_procedure", x);
        *flags |= kind;
    } else if (pl_swi(p) && u)
        *local_flags(u, pred) |= pred->defined ? kind : kind | INTRODUCED;
    pl_define(p, pred);
    if (kind == DYNAMIC) {
        if (open->kept & (PL_CURRENT | PL_UNFOLLOWED)) {
            p->table_declarations_changed |= pred->source_modes != (open->kept & PL_CURRENT);
            pred->source_modes = open->kept & PL_CURRENT;
        }
        pl_dynamic(p, pred);
    }
    pl_enclose(pred);
    /* An empty declaration is observable too. A later text cannot
     * supply a missing declaration for an earlier strict definition. */
    if (kind == MULTIFILE && (!p->strict || !pred->sourced))
        pred->multifile = true;
    if (kind == DISCONTIGUOUS) {
        if (pl_swi(p))
            note_for(p, pred)->discontiguous = true;
        pred->discontiguous = true;
    }
    return true;
}
static bool declaration(Pl *p, Unit *u, Name module, Atom *x, const Declaration *what) {
    PlDeclared *open = pl_declared(p, x, module);
    while (pl_next_declared(p, &open)) {
        if (pl_swi(p) && pl_has(open->part, "as", 2)) {
            if (!pl_declared_options(p, open, false))
                return false;
            continue;
        }
        if (!declare_predicate(p, u, open, what))
            return false;
        for (unsigned i = 0; open->also >> i; ++i)
            if (open->also >> i & 1 && !declare_predicate(p, u, open, &declarations[i]))
                return false;
        open = open->next;
    }
    return !p->error;
}

/* In SWI-Prolog the first clause that a text has for a predicate replaces
 * the ones that others gave it, unless the predicate is multifile or this
 * text introduced it. Not even its declarations stay. What a program has
 * asserted stays if the text declares the predicate first. */
static bool replaces_others(Pl *p, Unit *u, Pred *pred) {
    uint8_t flags = *local_flags(u, pred);
    bool declared = flags & (DYNAMIC | DISCONTIGUOUS);
    if (flags & (HAS_CLAUSES | INTRODUCED) || pred->multifile || pred->imported || !p->source_unit)
        return false;
    bool others = false;
    for (Link *i = pred->all.first; i; i = i->next) {
        const Clause *c = i->clause;
        if (!pl_present(p, c))
            continue;
        if (c->source && c->source->unit == p->source_unit)
            return false;
        others |= c->source || !declared;
    }
    return others;
}
/* Add the clause TERM. If it takes the place of what another text has defined, that is
 * SAID first, while the other is still there to be named, and nothing else is done. */
static bool source_clause(Pl *p, Unit *u, Term *term, Term **warning, bool *said) {
    bool grammar = (!p->strict && has(term, "-->", 2)) || (pl_swi(p) && has(term, "==>", 2));
    if (grammar && !(term = pl_expand_dcg(p, term)))
        return false;
    PlSplit given = pl_split(p, term);
    Term *head = given.head;
    if (pl_swi(p)) {
        Name module = u->module;
        if (has(head, ":", 2) && is_atom(arg(head, 0))) {
            module = has(arg(head, 0), "user", 0) ? NULL : pl_name(arg(head, 0));
            head = pl_split(p, arg(head, 1)).head;
        }
        const Pred *last = u->previous;
        if (pl_tag(head) == FUNCTOR && !(last && last->name == pl_name(head) &&
                                         last->arity == pl_arity(head) && last->module == module)) {
            Pred *pred = pl_pred_in(p, module, pl_name(head), pl_arity(head), true);
            if (!pred->protected) {
                if (warning && last && (p->style & 4) && !pred->discontiguous &&
                    (*local_flags(u, pred) & HAS_CLAUSES))
                    *warning = binary(p, "discontiguous", pl_owner_indicator(p, pred),
                                     pl_owner_indicator(p, last));
                if (replaces_others(p, u, pred)) {
                    Term *is = pl_owner_indicator(p, pred);
                    if (!*said && pl_tell(p, "warning", binary(p, "redefined_procedure", atom(p, "static"), is))) {
                        *said = true;
                        return true;
                    }
                    if (!*said)
                        fprintf(p->err, "%s:%u: warning: redefined static procedure %s%s%s/%u\n",
                                p->source_origin, p->source_line, pred->module ? pred->module : "",
                                pred->module ? ":" : "", pred->name, pred->arity);
                    pl_abolish(p, pred);
                    pl_unwrap(pred);
                }
                u->previous = pred;
                *local_flags(u, pred) |= HAS_CLAUSES;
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
/* Of every argument one character is kept, a slash for the body of a grammar. */
static void note_uses(Pred *pred, Name uses) {
    pred->uses = uses;
    pred->meta_arguments = 0;
    if (!uses)
        return;
    for (unsigned i = 0; i < pred->arity; ++i)
        if (strchr("0123456789:^/", uses[i]))
            pred->meta_arguments |= UINT64_C(1) << (i < 63 ? i : 63);
}
/* meta_predicate/1 */
static bool declare_uses(Pl *p, Name module, Atom *d) {
    unsigned arity;
    Name name = pl_called(p, d, &arity);
    if (!name)
        return pl_atom_type(p, "callable", d);
    char *uses = pl_raw(&p->scratch, arity + 1);
    uses[arity] = 0;
    for (unsigned i = 0; i < arity; i++) {
        Atom *a = pl_part(p, d, i);
        bool goal = pl_is_int64(a) && a->ground.ival >= 0 && a->ground.ival <= 9;
        Name use = a->kind == ATOM_SYMBOL ? pl_symbol_spelling(p, atom_symbol_current_id(a)) : "";
        if (!pl_is_int64(a) && a->kind != ATOM_SYMBOL)
            return pl_atom_type(p, "meta_argument_specifier", a);
        if (!goal && strcmp(use, "//") && (strlen(use) != 1 || !strchr("?+-@*:^", *use)))
            return pl_atom_domain(p, "meta_argument_specifier", a);
        uses[i] = goal ? (char)('0' + a->ground.ival) : *use;
    }
    Pred *pred = pl_pred_in(p, module, name, arity, true);
    if ((pred->imported || pred->promised) && !(pred = pl_definition(p, module, name, arity)))
        return false;
    DefinitionNote *note = note_for(p, pred);
    note->uses = intern(p, uses);
    note->use_order = ++p->serial;
    note_uses(pred, note->uses);
    return true;
}
static bool meta_declaration(Pl *p, Name module, Atom *x) {
    PlDeclared *open = pl_declared(p, x, module);
    for (; pl_next_declared(p, &open); open = open->next)
        if (!declare_uses(p, open->module, open->part))
            return false;
    return !p->error;
}
/* What the engine has itself gets another NAME by a rule. It passes the arguments
 * on, with the module of the call where that counts. */
static bool rename_builtin(Pl *p, Name into, Name module, const Pred *pred, Name name) {
    unsigned arity = pred->arity;
    Pred *alias = pl_definition(p, into, name, arity);
    if (!alias || alias->defined)
        return alias;
    Term *head = functor(p, name, arity), *goal = functor(p, pred->name, arity);
    for (unsigned i = 0; i < arity; ++i)
        *pl_arg_slot(head, i) = *pl_arg_slot(goal, i) = variable(p);
    Name uses = pl_argument_uses(p, NULL, pred->name, arity);
    if (uses)
        note_uses(alias, intern(p, uses));
    Term *rule = binary(p, ":-", head, binary(p, ":", atom(p, module ? module : "user"), goal));
    return pl_add(p, binary(p, ":", atom(p, into ? into : "user"), rule), false, PL_SOURCE);
}
/* PRED of MODULE is called NAME in INTO, too. */
bool pl_import_predicate(Pl *p, Name into, Name module, Pred *pred, Name name, bool selected) {
    Pred *definition = pl_effective_pred(pred);
    bool library = pl_library_builtin(p, definition->name, definition->arity);
    if (!definition->defined &&
        (library || pl_reserved(p, definition->name, definition->arity))) {
        if (name != definition->name)
            return rename_builtin(p, into, module, definition, name);
        /* What the system defines is seen everywhere. MODULE only names it. */
        if (library || definition->protected)
            return true;
    }
    Pred *alias = pl_pred_in(p, into, name, pred->arity, true), *present = pl_effective_pred(alias);
    if (alias == definition)
        return true;
    /* The import of a predicate that does not exist, or no longer, gives way. */
    if (present->defined && present != definition) {
        /* As in SWI-Prolog, use_module/1 imports weakly: an existing
         * local definition stays. A selected import is a name clash. */
        Name target = into ? into : "user";
        if (!selected && !alias->imported) {
            pl_weak_import(p, into, name, pred->arity, module);
            return true;
        }
        Term *is = pl_indicator(p, pred->name, pred->arity);
        pl_permission_term(p, unary(p, "import_into", atom(p, target)), "procedure",
                           module ? binary(p, ":", atom(p, module), is) : is);
        Term *why = alias->imported ? unary(p, "already_from", atom(p, module_name(present->module)))
                                    : atom(p, "name clash");
        if (pl_tag(arg(p->error, 1)) != VARIABLE)
            return pl_due_to(p, why);
        unify(p, arg(p->error, 1), binary(p, "context", pl_indicator(p, "import", 1), why));
        return false;
    }
    if (present != definition) {
        alias->weak = !selected;
        ++p->generation; /* goals mean something else now */
    } else if (selected)
        alias->weak = false;
    alias->imported = definition;
    pl_define(p, alias);
    return true;
}
static void import_exported(Pl *p, Name into, Name module, Pred *pred, Name name, bool selected,
                            bool again, Input *at) {
    if (!pl_import_predicate(p, into, module, pred, name, selected)) {
        /* A weak import collision leaves the earlier definition in
         * force. The standalone command reports the clash and runs
         * the program with the rest of the exports. Keep any earlier
         * load failure, and the embedding API's load status. */
        if (!selected && p->exclusive_writer && pl_swi(p) && p->error &&
            has(p->error, "error", 2) && has(arg(p->error, 0), "permission_error", 3) &&
            has(arg(arg(p->error, 0), 0), "import_into", 1))
            complain(p, at);
        else {
            complain(p, at);
            p->load_status = 2;
        }
        return;
    }
    Pred *alias = again ? pl_pred_in(p, into, name, pred->arity, true) : NULL;
    if (alias && (alias->imported || name != pred->name || pl_library_builtin(p, name, pred->arity)))
        alias->exported = true;
}
/* SELECTION is NULL for everything MODULE exports, a list, or except(List).
 * P/N as Q renames a predicate. A term without an arity stands for the
 * predicate that it calls. What names none, or clashes with a predicate that
 * INTO has, is reported AT the place that asks for it and left out. If AGAIN,
 * INTO exports what it imports. */
static bool import_module(Pl *p, Name into, Name module, Term *selection, bool again, Input *at) {
    if (module == into)
        return true;
    bool except = selection && has(selection, "except", 1);
    Term **items;
    size_t count = 0;
    if (selection && !except && !pl_is_cell(p, selection) && !pl_is_nil(p, selection))
        return pl_type(p, "import_specifier", selection);
    if (except)
        selection = arg(selection, 0);
    if (!pl_share_operators(p, into, module,
                            selection ? pl_capture_term(p, selection, p->heap) : NULL, except,
                            again) ||
        (selection && !pl_items(p, selection, false, &items, &count)))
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
                complain(p, at);
                p->load_status = 2;
                continue;
            }
            item = pl_indicator(p, pl_name(item), pl_arity(item));
        }
        Name from = module, base;
        unsigned arity;
        if (!pl_read_indicator(p, pl_capture_term(p, item, p->heap), &from, &base, &arity)) {
            if (except)
                return false;
            complain(p, at);
            p->load_status = 2;
            continue;
        }
        const Pred *known = pl_pred_in(p, from, base, arity, false);
        if (!pl_protected(p, base, arity) && !(known && known->exported) && (except || !name)) {
            Term *private = binary(p, "import_private", atom(p, module_name(into)),
                                   binary(p, ":", atom(p, module), item));
            Term *missing = functor(p, "existence_error", 3);
            *pl_arg_slot(missing, 0) = atom(p, "export");
            *pl_arg_slot(missing, 1) = item;
            *pl_arg_slot(missing, 2) = unary(p, "module", atom(p, module));
            if (!pl_tell(p, "warning", except ? binary(p, "error", missing, variable(p)) : private)) {
                fprintf(p->err, "warning: %s does not export ", module);
                report_term(p, item);
                fputc('\n', p->err);
            }
            if (except)
                continue;
        }
        selected[n++] = (Item){pl_effective_pred(pl_pred_in(p, from, base, arity, true)), name};
    }
    /* Resolve one predicate identity in both modules. In particular
     * importing a dynamic relation does not copy its occurrences. */
    if (selection && !except) {
        for (size_t i = 0; i < n; ++i) {
            Pred *pred = selected[i].pred;
            import_exported(p, into, module, pred,
                            selected[i].name ? selected[i].name : pred->name, true, again, at);
        }
        return true;
    }
    for (Pred *pred = p->predicates.first; pred; pred = pred->later) {
        if (pred->module != module || !pred->exported)
            continue;
        Name name = pred->name;
        for (size_t k = 0; name && k < n; ++k)
            if (selected[k].pred == pred)
                name = selected[k].name;
        if (name)
            import_exported(p, into, module, pred, name, except, again, at);
    }
    return true;
}

/* No part of the name of a library leads out of the directory it is in. */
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
/* A file name as a text or as a term such as directory/name. NULL if SPEC is
 * neither, or with an error. */
static Name written_part(Pl *p, Term *spec) {
    if (pl_tag(spec) == VARIABLE) {
        pl_instantiation(p);
        return NULL;
    }
    if (!is_atom(spec) && pl_tag(spec) != PL_TEXT_STRING)
        return NULL;
    Name name = pl_as_text(p, spec);
    if (name && strstr(name, "\xc0\x80")) {
        pl_fault(p, unary(p, "representation_error", unary(p, "nul_terminated_string", spec)));
        return NULL;
    }
    return name;
}
static Name written_name(Pl *p, Term *spec) {
    if (!has(spec, "/", 2))
        return written_part(p, spec);
    Term **todo = NULL;
    size_t n = 0, cap = 0;
    PlText path = {0};
    Name part = "";
    PUSH_TEMP(todo, n, cap, spec);
    while (n && part) {
        Term *t = deref(todo[--n]);
        if (has(t, "/", 2)) {
            PUSH_TEMP(todo, n, cap, arg(t, 1));
            PUSH_TEMP(todo, n, cap, arg(t, 0));
        } else if ((part = written_part(p, t))) {
            if (path.len)
                pl_put(&path, "/", 1);
            pl_put_text(&path, part, strlen(part));
        }
    }
    char *whole = part ? pl_raw(p->heap, path.len + 1) : NULL;
    if (whole)
        memcpy(whole, path.bytes, path.len), whole[path.len] = 0;
    pl_drop(todo);
    pl_drop(path.bytes);
    return whole;
}
static Name library_name(Pl *p, Term *spec) {
    Name name = written_name(p, spec);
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
    if (lib && ((!strcmp(name, "pcre") && !pl_has_regex()) ||
                (!strcmp(name, "unicode") && !pl_has_unicode()))) {
        errno = ENOENT;
        return NULL;
    }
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
    bool consults;  /* its name can be any constant */
    bool module;    /* it must be a module */
    bool again;     /* what is imported from it is exported */
    bool include;   /* it belongs to the text that asks */
    Name text;      /* that asks, */
    unsigned line;  /* on this line, */
    Term *options;  /* as load_files/2 would */
    bool declares;  /* it is loaded when one of its predicates is needed */
    Term *named;    /* the name for its module, */
    bool replaces;  /* also if another text has a module of this name */
    Name quick;     /* what qcompile/1 says about a quick load file, if anything */
    Term *into;     /* the name that it is to have */
    bool binary;    /* the stream has such a file */
    bool sandboxed; /* library(sandbox) is asked about each sentence */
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
            if (!(asked->stream = pl_select_stream(p, pl_capture_term(p, value, &p->scratch), true, -1)))
                return false;
        } else if (!strcmp(key, "qcompile") && is_atom(value))
            asked->quick = has(value, "never", 0) || has(value, "false", 0) ? NULL : pl_name(value);
        else if (!strcmp(key, "$qlf"))
            asked->into = value;
        else if (!strcmp(key, "format"))
            asked->binary = has(value, "qlf", 0);
        else if (!strcmp(key, "must_be_module"))
            asked->module = has(value, "true", 0);
        else if (!strcmp(key, "module"))
            asked->named = value;
        else if (!strcmp(key, "redefine_module"))
            asked->replaces = has(value, "true", 0);
        else if (!strcmp(key, "reexport"))
            asked->again = has(value, "true", 0);
        else if (!strcmp(key, "sandboxed")) {
            asked->sandboxed = has(value, "true", 0);
            if (!asked->sandboxed && p->text_flags.sandboxed)
                return pl_permission(p, "leave", "sandbox", atom(p, "-"));
        }
    }
    return true;
}

/* Which goal a load waits for. */
typedef enum {
    NOTHING,
    A_DIRECTIVE,
    A_QUERY,       /* ?- Goal in the program's own text, with the names of its variables */
    A_CONDITION,   /* of if/1 or elif/1 */
    AN_EXPANSION,  /* '$expand_sentence'/8, which gives the load the sentences */
    A_PLACE,       /* '$find_source'/2, which tells where a file is */
    A_NOTICE,      /* '$added'/3, for those who watch a predicate */
    A_PERMISSION,  /* '$permitted'/2, for a sentence of a sandboxed text */
    AN_INDEX,      /* reload_library_index/0, for the libraries of other directories */
    AN_INITIALIZER
} Awaited;
/* What is read of a conditional part of a text: it, one of the parts after
 * it, or none of these. */
typedef struct {
    enum { READ, NOT_YET, NOT_ANY } state;
    unsigned line; /* of the condition */
} Part;

/* A load is a stack of these. One stands for files that are asked for, and
 * one for each text that is being read. A load never runs a goal. It tells
 * which goal comes next and goes on when it knows the outcome, so that a
 * goal can load a text whose directives run in the same search. */
typedef struct PlLoad {
    struct PlLoad *outer;
    uint64_t request; /* the goal that asked for this, or 0 for the program's text */
    Arena kept;    /* lives as long as this */
    Arena passing; /* the awaited goal and the sentences that wait */
    Awaited awaited;
    Term *goal, *directive;
    const PlInit *starts; /* whose goal is awaited */
    Term *notices; /* what is to be told before anything else is done */

    /* The files, each to be loaded into a module, or beside the text ORIGIN. */
    Term *files;
    bool several;
    Name into, target, origin;
    Loading asked;
    Term *sought; /* the file whose place is asked for, and the answer */
    Name place;

    /* The text. */
    bool reads;
    Input *in, text;
    FILE *file;
    Stream *stream;
    uint64_t stream_id;
    bool owns_stream;
    Name stream_origin;
    Unit *unit, own;
    PlSource *source;
    Term *sentence;     /* as it was read */
    Term *queue;        /* what an expansion made of it, */
    Term *names;        /* and the names of its variables */
    Term *postponed;    /* it, its names and places, while a library for it loads */
    unsigned provided;  /* so many of its goals have theirs */
    uint64_t sentences; /* that were read */
    uint64_t at[4];     /* where the last one starts */
    struct {
        Part *items;
        size_t count, capacity;
    } parts;
    /* A quick load file has the sentences of a text as the expansions left them. */
    Stream *image;  /* that this text is read from, */
    Stream *record; /* or that is made of it on the way */
    Term *from;     /* the files that it comes from */
    Name base;      /* the directory of the file's own text, with its slash */
    bool roots;     /* this is that text, and not a part of the file */
    bool told;      /* '$quick_done'/1 has been asked for */
    bool recorded;  /* these files were asked for by a sentence of it */
    bool decided;   /* '$quick_file'/4 has been asked about the file */
    struct timespec written; /* when the text was */
    bool fresh;  /* the sentence lies on the heap, and goes with it */
    bool last;   /* the end was reached */
    bool ended;  /* and handled as a sentence */
    bool given_up; /* only its messages remain */
    bool closing; /* only the initializers remain, */
    bool guarded; /* and are checked before they run */
    bool stated, permitted, said; /* how far the postponed sentence has come */
    /* The context of whoever asked for the text. */
    bool inside;
    struct {
        Name directory, origin, unit;
        unsigned line;
        Name unicode_atoms;
        PlTextFlags flags;
        int style;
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

/* print_message(Kind, Message) of the system, whatever the program has of that name. */
static Term *saying(Pl *p, Name kind, Term *message) {
    return binary(p, ":", atom(p, "system"), binary(p, "print_message", atom(p, kind), message));
}
/* A message about a text goes to print_message/2 before the next sentence, where a program
 * can take it. Without the libraries there is nobody to give it to. */
bool pl_tell(Pl *p, Name kind, Term *message) {
    Load *l = p->loading;
    if (!l || !pl_swi(p) || !p->library_root)
        return false;
    Term *say = saying(p, kind, message);
    l->notices = pl_copy(p, &l->passing, l->notices ? binary(p, ",", l->notices, say) : say, false);
    return true;
}
static Load *push_load(Pl *p, uint64_t request) {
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
    return p->loading = l;
}
/* The initializers of a text, and what follows it, see the context of who
 * asked for it. */
static void leave_text(Pl *p, Load *l) {
    if (!l->inside)
        return;
    l->inside = false;
    pl_release_reload(p);
    p->reload = l->before.reload;
    p->source_directory = l->before.directory;
    p->source_origin = l->before.origin;
    p->source_unit = l->before.unit;
    p->source_line = l->before.line;
    if (l->unit != &l->own)
        return;
    if (l->own.library || l->own.is_module)
        p->unicode_atoms = l->before.unicode_atoms;
    l->guarded = p->text_flags.sandboxed;
    p->text_flags = l->before.flags;
    p->style = l->before.style;
    if (l->source)
        l->source->loading = false;
}
static bool stream_open(const Load *l) {
    return l->stream && l->stream->handle && l->stream->id == l->stream_id;
}
static void pop_load(Pl *p) {
    Load *l = p->loading;
    leave_text(p, l);
    if (l->roots && !l->told) {
        /* It has not come to its end, and neither has the file. */
        Name path = l->record->path;
        pl_close_stream(p, l->record);
        if (path)
            (void)remove(path);
    }
    if (stream_open(l)) {
        l->stream->input.origin = l->stream_origin;
        if (l->owns_stream)
            pl_close_stream(p, l->stream);
        else
            pl_end_text(l->stream);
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
/* The text that is being read. */
static Load *current_text(Pl *p) {
    Load *l = p->loading;
    while (l && !(l->reads && l->inside))
        l = l->outer;
    return l;
}
static void directive_failed(Pl *p, Load *l) {
    Term *goal = binary(p, ":", atom(p, module_name(l->unit->module)), l->directive);
    if (!pl_tell(p, "warning", binary(p, "goal_failed", atom(p, "directive"), goal)))
        fprintf(p->err, "%s:%u: warning: directive failed\n", l->in->origin, (unsigned)l->in->at.line);
    l->directive = NULL;
}
/* An error reaches as far as STEP says. SWI-Prolog reports an error/2 term
 * in the text where it stops, which can be the one that asked for the file,
 * and goes on there. Other balls pass through. What passes all of the load
 * above BASE is left for the goal that began it. */
static void fail_load(Pl *p, const Load *base, Step step, Input *at) {
    /* The records that go can own a part of the term. */
    if (p->error != p->memory_error)
        p->error = pl_copy(p, p->heap, p->error, false);
    /* A ball that is no error/2 term is not about the text and ends the load. */
    Term *ball = thrown(p->error);
    bool known = has(ball, "error", 2);
    while (p->loading != base) {
        Load *l = p->loading;
        bool here = pl_swi(p) && known && step == IN_SENTENCE &&
                    (l->reads || (l->several && !l->asked.include));
        if (here || !pl_swi(p) || (!l->request && !l->outer)) {
            if (pl_swi(p) && has(ball, "unwind", 1) && has(arg(ball, 0), "abort", 0)) {
                p->error = NULL;
                p->load_status = 1;
            } else if (here) {
                complain(p, at);
                p->load_status = 2;
                if (l->directive)
                    directive_failed(p, l);
            } else if (l->reads && !l->request && !l->outer && p->error != p->memory_error &&
                       pl_tell(p, "error", known ? ball : unary(p, "initialization_exception", ball))) {
                p->error = NULL;
                p->load_status = 2;
                p->load_ended = !known;
                l->given_up = true;
                return;
            } else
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

static bool in_library(const Pl *p, Name path) {
    return p->library_root && !strncmp(path, p->library_root, strlen(p->library_root));
}
/* Whether one of the predicates from FROM to TO has clauses. With OURS, only one
 * counts that has all its clauses from the system's libraries. */
static bool any_hook(const Pl *p, Pred *const *hooks, unsigned from, unsigned to, bool ours) {
    for (; from < to; from++) {
        const Pred *hook = hooks[from] ? pl_effective_pred(hooks[from]) : NULL;
        bool some = hook && hook->all.count;
        for (const Link *l = some && ours ? hook->all.first : NULL; some && l; l = l->next)
            some = l->clause->died != UINT64_MAX ||
                   (l->clause->source && in_library(p, l->clause->source->file));
        if (some)
            return true;
    }
    return false;
}
static void find_hooks(Pl *p, Name module, Pred **hooks, bool create) {
    static const Name names[HOOKS] = {"term_expansion", "term_expansion", "goal_expansion",
                                      "goal_expansion"};
    for (unsigned i = HOOKS; i--;)
        hooks[i] = pl_pred_in(p, module, intern(p, names[i]), i % 2 ? 4 : 2, create);
}
/* The clauses of TEXT belong to MODULE and to no file. The program did not write
 * them. */
static bool own_clauses(Pl *p, Name module, const char *text) {
    Input in = {.text = text, .at.line = 1, .origin = module ? module : "user"};
    for (;;) {
        Vars vars = {0};
        PlReading reading = {.syntax = pl_plain_syntax(p), .module = p->system};
        Term *clause = pl_read_with(p, &in, &vars, &reading);
        pl_drop(vars.items);
        if (!clause)
            return !p->error;
        if (!pl_add(p, module ? binary(p, ":", atom(p, module), clause) : clause, false,
                    PL_SOURCE))
            return false;
        p->added->initial = true;
    }
}
/* Where files are, until the program says more. What the environment decides is
 * found when it is asked for. */
static const char places[] =
    "file_search_path(library, D) :- library_directory(D).\n"
    "file_search_path(library, app_config(lib)).\n"
    "file_search_path(library, D) :- '$library_directory'(D).\n"
    "file_search_path(library, D) :- '$library_directory'(L), atom_concat(L, '/clp', D).\n"
    "file_search_path(library, D) :- '$pack_library'(D).\n"
    "file_search_path(swi, D) :- current_prolog_flag(home, D).\n"
    "file_search_path(path, D) :- '$search_path'(path, D).\n"
    "file_search_path(user_app_data, D) :- '$search_path'(user_app_data, D).\n"
    "file_search_path(common_app_data, D) :- '$search_path'(common_app_data, D).\n"
    "file_search_path(user_app_config, D) :- '$search_path'(user_app_config, D).\n"
    "file_search_path(common_app_config, D) :- '$search_path'(common_app_config, D).\n"
    "file_search_path(app_data, user_app_data('.')).\n"
    "file_search_path(app_data, common_app_data('.')).\n"
    "file_search_path(app_config, user_app_config('.')).\n"
    "file_search_path(app_config, common_app_config('.')).\n"
    "file_search_path(app_preferences, user_app_config('.')).\n"
    "file_search_path(user_profile, app_preferences('.')).\n"
    "file_search_path(app, app_data(app)).\n"
    "file_search_path(working_directory, D) :- working_directory(D, D).\n"
    "file_search_path(autoload, D) :- '$library_directory'(D).\n"
    "file_search_path(autoload, app_config(lib)).\n"
    "file_search_path(pack, D) :- '$search_path'(pack, D).\n"
    "prolog_file_type(pl, prolog).\n"
    "prolog_file_type(prolog, prolog).\n"
    "prolog_file_type(qlf, prolog).\n"
    "prolog_file_type(pl, source).\n"
    "prolog_file_type(prolog, source).\n"
    "prolog_file_type(qlf, qlf).\n"
    "prolog_file_type(so, executable).\n";
/* The first clause that is there now. */
static const Clause *first_clause(const Pred *pred) {
    const Link *i = pred->all.first;
    while (i && i->clause->died != UINT64_MAX)
        i = i->next;
    return i ? i->clause : NULL;
}
/* What the system asks a program is defined from the start, and every file can
 * add its clauses. */
static void declare_hooks(Pl *p) {
    pl_pred_in(p, p->system, intern(p, "$db_snapshot_goal"), 2, true)->marks |= PL_HIDDEN;
    /* The debugger's virtual predicate is an initially empty dynamic
     * procedure. An explicit call must not execute its argument. */
    Pred *meta = pl_pred_in(p, p->system, intern(p, "<meta-call>"), 1, true);
    pl_define(p, meta);
    pl_dynamic(p, meta);
    meta->system_definition = true;
    meta->marks |= PL_HIDDEN;
    static const struct {
        Name name;
        unsigned arity;
        bool dynamic, multifile;
    } others[] = {{"portray", 1, true, true},
                  {"message_hook", 3, true, true},
                  {"thread_message_hook", 3, true, false},
                  {"message_property", 2, false, true},
                  {"prolog_list_goal", 1, false, true},
                  {"prolog_load_file", 2, true, true},
                  {"exception", 3, true, true},
                  {"expand_query", 4, true, true},
                  {"expand_answer", 2, true, true},
                  {"resource", 2, true, true},
                  {"resource", 3, true, true},
                  {"prolog_file_type", 2, true, true},
                  {"library_directory", 1, true, true},
                  {"file_search_path", 2, true, true}};
    find_hooks(p, NULL, p->hooks, true);
    find_hooks(p, intern(p, "system"), p->hooks + HOOKS, true);
    for (unsigned i = 0; i < 2 * HOOKS; i++) {
        pl_define(p, p->hooks[i]);
        p->hooks[i]->multifile = true;
        pl_dynamic(p, p->hooks[i]);
    }
    for (size_t i = 0; i < sizeof(others) / sizeof(*others); i++) {
        Pred *known = pl_pred(p, intern(p, others[i].name), others[i].arity, true);
        pl_define(p, known);
        known->multifile = others[i].multifile;
        if (others[i].dynamic)
            pl_dynamic(p, known);
        p->library_places = p->search_path;
        p->search_path = known;
    }
    if (!own_clauses(p, NULL, places))
        pl_exhausted();
    p->first_place = first_clause(p->search_path)->born;
}
/* The system's own directory comes first among the places of libraries, unless
 * the program has put another one before it. */
static bool libraries_first(const Pl *p) {
    const Clause *first = first_clause(p->search_path);
    return first && first->born == p->first_place && !first_clause(p->library_places);
}
/* A unit is rewritten by the hooks of its module and the modules
 * inherited from it. A library does not see a program's own hooks. */
static void unit_hooks(Pl *p, Unit *u) {
    if (u->module && (!u->hooks[0] || u->hooks[0]->module != u->module))
        find_hooks(p, u->module, u->hooks, true);
}
/* h(Module, Arity) for those of MODULE that have clauses, before REST. The
 * one that is told the places of the text comes first. */
static Term *hook_list(Pl *p, Name module, Pred *const *hooks, unsigned from, bool ours,
                       Term *rest) {
    for (unsigned i = from; i < from + GOALS; i++)
        if (any_hook(p, hooks, i, i + 1, ours))
            rest = cons(p, binary(p, "h", atom(p, module), integer(p, i % 2 ? 4 : 2)), rest);
    return rest;
}
/* The module graph is acyclic. Every import path is significant, even
 * when two parents eventually use the same expansion. Prepend the
 * bases in reverse order so a local rewrite reaches the first base
 * first. A NULL result pointer only asks if expansion is needed. */
static bool walk_hooks(Pl *p, Name module, bool library, Pred *const *own, unsigned from,
                       unsigned to, Term **list) {
    bool system = module == p->system;
    Pred *looked_up[HOOKS];
    if (system || !module)
        own = p->hooks + (system ? HOOKS : 0);
    else if (!own) {
        find_hooks(p, module, looked_up, false);
        own = looked_up;
    }
    bool here = (!library || module) && any_hook(p, own, from, to, library && system);
    if (!list && here)
        return true;
    bool inherited = false;
    if (!system) {
        const Name *bases = &p->system;
        size_t count = library ? 1 : pl_bases(p, module, &bases);
        while (count--)
            if (walk_hooks(p, bases[count], library, NULL, from, to, list)) {
                if (!list)
                    return true;
                inherited = true;
            }
    }
    if (here) {
        Name name = module ? module : "user";
        if (from)
            *list = hook_list(p, name, own, from, library && system, *list);
        else
            *list = cons(p, hook_list(p, name, own, from, library && system, nil(p)), *list);
    }
    return here || inherited;
}
static bool rewrites(Pl *p, Unit *u, unsigned from, unsigned to) {
    if (!p->library_root || u->builtin)
        return false;
    unit_hooks(p, u);
    return walk_hooks(p, u->module, u->library, u->hooks, from, to, NULL);
}
static Term *hook_lists(Pl *p, Name module, bool library, Pred *const *own, unsigned from) {
    Term *list = nil(p);
    walk_hooks(p, module, library, own, from, from + GOALS, &list);
    return list;
}
static Term *expand_quotations(Pl *p, Name module, const Vars *vars, Term *then) {
    if (!vars || !vars->quotations)
        return then;
    Term *quotes = binary(p, "$expand_quotations", atom(p, module_name(module)), vars->quotations);
    return binary(p, ",", binary(p, ":", atom(p, "quasi_quotations"), quotes), then);
}

/* A goal of the program's own text runs at once. Any other goal is fetched
 * when the heap of this step is gone, and what an expansion makes of a
 * sentence is handled in later steps. */
static void keep_sentence(Pl *p, Load *l) {
    if (l->fresh)
        l->sentence = pl_copy(p, &l->passing, l->sentence, false);
    l->fresh = false;
}
static void await(Pl *p, Load *l, Awaited what, Term *goal) {
    l->goal = l->request ? pl_copy(p, &l->passing, goal, false) : goal;
    keep_sentence(p, l);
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
    /* A quotation may introduce a dict function that was absent from
     * the lexical input. Inspect its expansion with the other goals. */
    bool functions = l->in->functional || (vars && vars->quotations);
    *pl_arg_slot(goal, 4) = atom(p, functions ? "true" : "false");
    *pl_arg_slot(goal, 5) = sentence;
    *pl_arg_slot(goal, 6) = place ? place : variable(p);
    *pl_arg_slot(goal, 7) = pl_variable_names(p, vars, false);
    await(p, l, AN_EXPANSION, expand_quotations(p, u->module, vars, goal));
    return GOES_ON;
}
/* The condition of a part, which the hooks for goals rewrite, too. */
static Step await_condition(Pl *p, Load *l, Term *condition) {
    Unit *u = l->unit;
    Term *goal;
    if (rewrites(p, u, GOALS, HOOKS) || l->in->functional || p->text_flags.sandboxed) {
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
    return l->parts.count && l->parts.items[l->parts.count - 1].state != READ;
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
        PUSH(l->parts.items, l->parts.count, l->parts.capacity,
             ((Part){reads ? NOT_YET : NOT_ANY, p->source_line}));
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
        part->state = part->state == READ ? NOT_YET : part->state == NOT_YET ? READ : NOT_ANY;
    else if (part->state == READ)
        part->state = NOT_ANY;
    else if (part->state == NOT_YET)
        *step = await_condition(p, l, arg(d, 0));
    return true;
}

/* A sentence that has to wait, with the names of its variables, its places and its
 * quotations. */
static void postpone(Pl *p, Load *l, Term *t, const Vars *vars, Term *place) {
    Term *kept = functor(p, "$sentence", 4), *quotations = vars ? vars->quotations : NULL;
    *pl_arg_slot(kept, 0) = t;
    *pl_arg_slot(kept, 1) = pl_variable_names(p, vars, true);
    *pl_arg_slot(kept, 2) = place ? place : nil(p);
    *pl_arg_slot(kept, 3) = quotations ? quotations : nil(p);
    l->postponed = pl_copy(p, &l->passing, kept, false);
    l->sentence = arg(l->postponed, 0);
    l->fresh = false;
}
static void wait_in_line(Pl *p, Load *l, Term *sentences, Term *names) {
    Term *both = pl_copy(p, &l->passing, binary(p, "-", sentences, names), false);
    l->queue = arg(both, 0);
    l->names = arg(both, 1);
}
static void named(Pl *p, Term *names, Vars *vars) {
    for (; names && pl_is_cell(p, names); names = arg(names, 1)) {
        Term *pair = arg(names, 0);
        PUSH_TEMP(vars->items, vars->len, vars->cap,
                  ((Variable){.name = pl_name(arg(pair, 0)), .var = arg(pair, 1), .uses = 2}));
    }
}

/* D asks for files, which are loaded into the module INTO. */
static Step request_files(Pl *p, uint64_t request, Name into, Name origin, Term *d) {
    if (p->loading)
        keep_sentence(p, p->loading);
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
    asked->declares = has(d, "autoload", 1);
    asked->once = use || has(d, "ensure_loaded", 1);
    asked->module = use;
    asked->consults = pl_is_cell(p, d) || has(d, "consult", 1);
    if (pl_is_cell(p, d)) {
        /* [F|Fs] as a goal of a module carries it in both arguments. [F] is
         * consult(F). */
        Term *rest = pl_strip_module(p, arg(d, 1), &l->into);
        bool one = rest && (pl_is_nil(p, rest) || (pl_swi(p) && pl_tag(rest) == VARIABLE));
        files = !rest ? NULL
                : one ? pl_strip_module(p, arg(d, 0), &l->into) : cons(p, arg(d, 0), rest);
    } else if (pl_swi(p))
        files = pl_strip_module(p, files, &l->into);
    bool ok = files != NULL;
    if (ok && has(d, "load_files", 2))
        ok = load_options(p, arg(d, 1), asked);
    if (ok && use && pl_arity(d) == 2 && !has(arg(d, 1), "all", 0))
        asked->imports = arg(d, 1);
    if (ok && asked->stream && pl_tag(files) != VARIABLE)
        ok = is_atom(files) || pl_type(p, "atom", files);
    else if (ok && pl_swi(p) && (pl_is_cell(p, files) || pl_is_nil(p, files))) {
        l->several = true;
        Term *end = files;
        ok = pl_acyclic(p, files) || pl_type(p, "list", files);
        while (ok && pl_is_cell(p, end))
            end = arg(end, 1);
        ok = ok && (pl_is_nil(p, end) || (pl_tag(end) == VARIABLE ? pl_instantiation(p)
                                                                  : pl_type(p, "list", end)));
    } else if (ok && pl_swi(p) && pl_tag(files) == VARIABLE)
        ok = pl_instantiation(p);
    if (!ok) {
        pop_load(p);
        return IN_SENTENCE;
    }
    l->files = pl_copy(p, &l->kept, files, false);
    if (asked->imports)
        asked->imports = pl_copy(p, &l->kept, asked->imports, false);
    if (asked->named)
        asked->named = pl_copy(p, &l->kept, asked->named, false);
    if (asked->into)
        asked->into = pl_copy(p, &l->kept, asked->into, false);
    asked->text = p->source_origin;
    asked->line = p->source_line;
    asked->options = nil(p);
    if (has(d, "load_files", 2))
        asked->options = arg(d, 1);
    else {
        if (asked->again)
            asked->options = cons(p, unary(p, "reexport", atom(p, "true")), asked->options);
        if (asked->imports)
            asked->options = cons(p, unary(p, "imports", asked->imports), asked->options);
    }
    asked->options = pl_copy(p, &l->kept, asked->options, false);
    return GOES_ON;
}

/* The first line of a script can be for the shell, or for another program. */
static void skip_script_line(Input *in) {
    if (pl_peek(in, 0) == '#')
        for (int c = 0; c != EOF && c != '\n'; c = pl_peek(in, 0))
            pl_get(in);
}
/* The request that has the file L, or NULL for the program's own text */
static const Load *that_asks(const Load *l) {
    return l->outer && l->outer->request == l->request ? l->outer : NULL;
}
static void loaded_into(Pl *p, const Load *files, PlSource *s) {
    if (!pl_swi(p))
        return;
    pl_idle_scan(p);
    if (files)
        pl_loaded_into(p, s, files->target, files->asked.text, files->asked.line,
                       files->asked.options);
    else
        pl_loaded_into(p, s, NULL, NULL, 0, nil(p));
}
/* Read the text of L. An included text belongs to the unit that asks. */
static void begin_text(Pl *p, Load *l, Name name, Unit *unit, Name module) {
    l->reads = true;
    l->inside = true;
    l->before.directory = p->source_directory;
    l->before.origin = p->source_origin;
    l->before.unit = p->source_unit;
    l->before.line = p->source_line;
    l->before.unicode_atoms = p->unicode_atoms;
    l->before.flags = p->text_flags;
    l->before.style = p->style;
    l->before.reload = p->reload;
    p->reload = NULL;
    l->unit = unit ? unit : &l->own;
    if (!unit) {
        l->own.module = module;
        l->own.first = p->waiting;
        l->own.last = p->last_waiting;
        p->waiting = p->last_waiting = NULL;
        p->text_flags.xref = false;
    }
    if (l->own.library) {
        p->unicode_atoms = "accept";
        p->text_flags.sandboxed = false;
    } else if (!unit && that_asks(l) && that_asks(l)->asked.sandboxed)
        p->text_flags.sandboxed = true;
    FILE *file = l->file ? l->file : l->owns_stream ? l->stream->file : NULL;
    if (!pl_swi(p)) {
        if (file && !(l->source = pl_source_of(p, file)))
            l->source = pl_new_source(p);
        if (file)
            pl_source_begins(p, l->source, file, NULL, unit != NULL);
        return;
    }
    l->at[1] = 1;
    if (l->stream != p->user[PL_USER_INPUT])
        skip_script_line(l->in);
    if (!file)
        l->in->origin = name;
    else {
        ArenaMark mark = arena_mark(&p->scratch);
        Name path = pl_absolute_path(p, NULL, name);
        if (path)
            l->in->origin = intern(p, path);
        arena_reset(&p->scratch, mark);
        if (!path)
            return;
    }
    Name origin = p->source_origin = intern(p, l->in->origin);
    if (!l->unit->origin)
        l->unit->origin = origin;
    p->source_unit = l->unit->origin;
    Name sep = strrchr(origin, '/');
    if (!sep)
        p->source_directory = intern(p, ".");
    else {
        size_t length = (size_t)(sep - origin);
        while (length > 1 && origin[length - 1] == '/')
            --length;
        length += !length;
        char *dir = pl_raw(p->heap, length + 1);
        memcpy(dir, origin, length);
        dir[length] = 0;
        p->source_directory = intern(p, dir);
    }
    /* The name can also survive replacement of the file itself. The program that the
     * host has handed over as a text has a name for messages only. */
    l->source = file ? pl_source_of(p, file) : NULL;
    if (!l->source && (file || l->image || !l->owns_stream))
        l->source = pl_source_named(p, origin);
    if (l->source) {
        pl_begin_reload(p, l->source->origin);
        pl_forget_declared(p, l->source->origin);
    } else
        l->source = pl_new_source(p);
    pl_source_begins(p, l->source, file, origin, unit != NULL);
    if (l->image && !file)
        l->source->changed = l->written;
    /* The files that are asked for stand between a text and what it includes. */
    Load *around = unit && l->outer ? l->outer->outer : NULL;
    if (around && around->source)
        pl_source_includes(p, around->source, l->source, l->before.line);
    if (!unit) {
        l->source->module = NULL;
        l->source->into = module;
        loaded_into(p, that_asks(l), l->source);
        if (rewrites(p, l->unit, 0, GOALS))
            expand(p, l, atom(p, "begin_of_file"), NULL, NULL);
    }
}
/* Autoload declarations remember their lexical origin. A declaration
 * without a selection consults the module header only when a missing
 * predicate actually needs resolution. */
typedef struct PlAutoload {
    struct PlAutoload *next;
    Name module, origin;
    unsigned line;
    Name defines; /* the module of the file, once its header was read */
    Term *spec, *exports;
    bool explicit, listed;
} Autoload;
static FILE *open_provider(Pl *, const Autoload *, Name *path);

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

static bool builtin(Pl *p, Name name, unsigned arity) {
    return pl_reserved(p, name, arity) || pl_library_builtin(p, name, arity);
}
static const Autoload *explicit_declaration(Pl *p, Name module, Name name, unsigned arity) {
    const Autoload *a = p->autoload;
    while (a && !(a->module == module && a->explicit && declares(p, a->exports, name, arity)))
        a = a->next;
    return a;
}
static void forget_notes(Pl *p, Pred *pred, Name file) {
    DefinitionNote *old = NULL, *meta = NULL, *mode = NULL;
    unsigned marks = 0;
    bool discontiguous = false, clausable = false;
    for (DefinitionNote *d = pred->declarations; d; d = d->next) {
        if (d->file == file) {
            old = d;
            continue;
        }
        marks |= d->marks;
        discontiguous |= d->discontiguous;
        clausable |= d->clausable;
        if (d->uses && (!meta || d->use_order > meta->use_order))
            meta = d;
        if (d->modes && (!mode || d->mode_order > mode->mode_order))
            mode = d;
    }
    if (!old)
        return;
    if (pred->marks & PL_THREAD_LOCAL)
        marks |= PL_VOLATILE;
    pred->marks &= ~(old->marks & ~marks);
    if (old->discontiguous)
        pred->discontiguous = discontiguous;
    if (old->clausable)
        pred->clausable = clausable;
    if (old->uses)
        note_uses(pred, meta ? meta->uses : NULL);
    if (old->modes) {
        pred->modes = mode ? mode->modes : NULL;
        pred->outputs = mode ? mode->outputs : 0;
        pred->columns_classified = false;
    }
    pl_enclose(pred);
    pred->revision = ++p->generation;
    *old = (DefinitionNote){.next = old->next, .file = file};
}

/* The text FILE is read again, or it is gone, and so is what it has declared. */
void pl_forget_declared(Pl *p, Name file) {
    for (Pred *pred = p->predicates.first; pred; pred = pred->later)
        if (pred->declarations)
            forget_notes(p, pred, file);
    for (Autoload **at = &p->autoload, *a; (a = *at);) {
        if (a->origin != file) {
            at = &a->next;
            continue;
        }
        for (Term *list = a->explicit ? a->exports : nil(p); pl_is_cell(p, list); list = arg(list, 1)) {
            Name module = a->module, name;
            unsigned arity;
            Atom *item = pl_capture_term(p, arg(list, 0), p->heap);
            Pred *pred = pl_read_indicator(p, item, &module, &name, &arity)
                             ? pl_own_pred(p, a->module, name, arity) : NULL;
            if (pred)
                pred->promised = false;
        }
        *at = a->next;
    }
}

static Autoload *declare(Pl *p, Autoload **list, Name module, Name origin, Term *spec,
                         Term *selection) {
    Autoload *a = pl_alloc(&p->db, sizeof(*a));
    a->origin = intern(p, origin);
    a->line = p->source_line;
    a->module = module;
    a->spec = pl_copy(p, &p->db, spec, false);
    a->explicit = selection != NULL;
    if (selection)
        a->exports = pl_copy(p, &p->db, selection, false);
    while (*list)
        list = &(*list)->next;
    return *list = a;
}
/* What SPEC names, or NULL. *LIB tells that it is one of the libraries. */
static Name file_named(Pl *p, const Loading *asked, Term **spec, bool *lib) {
    if (!pl_swi(p)) {
        if (file_name(*spec))
            return pl_name(*spec);
        if (is_atom(*spec))
            pl_domain(p, "source_sink", *spec);
        else
            pl_type(p, "atom", *spec);
        return NULL;
    }
    *lib = has(*spec, "library", 1);
    if (*lib)
        return p->library_root ? library_name(p, arg(*spec, 0)) : NULL;
    if (asked->consults && !pl_arity(*spec) && !is_atom(*spec)) {
        Name spelling = pl_atomic_text(p, *spec);
        if (!spelling)
            return NULL;
        *spec = atom(p, spelling);
    } else if (pl_number(pl_tag(*spec))) {
        pl_type(p, "string", *spec);
        return NULL;
    }
    return written_name(p, *spec);
}
/* Alias(Path) stands for a file in one of the places of the alias. */
static bool has_alias(Pl *p, Term *spec) {
    return pl_swi(p) && p->library_root && pl_tag(spec) == FUNCTOR && pl_arity(spec) == 1;
}
static Term *functor3(Pl *p, Name name, Term *a, Term *b, Term *c) {
    Term *t = functor(p, name, 3);
    *pl_arg_slot(t, 0) = a;
    *pl_arg_slot(t, 1) = b;
    *pl_arg_slot(t, 2) = c;
    return t;
}
/* The quick load file. Its items are, for each text in it,
 *     at(File)           the sentences from here on are of this file
 *     s(Line,Term,Names) one of them
 *     part(File)         a file that the last sentence asked for. Its text follows
 *     elsewhere          another one, which is loaded as from any text
 *     end
 * A file below the directory of the first text has a relative name. */
static bool put_item(Pl *p, const Load *l, Term *item) {
    return pl_record(p, item, NULL, l->record, false);
}
static Name below(const Load *l, Name path) {
    size_t n = strlen(l->base);
    return strncmp(path, l->base, n) ? path : path + n;
}
static Name above(Pl *p, const Load *l, Name path) {
    if (*path == '/')
        return path;
    size_t n = strlen(l->base);
    char *whole = pl_raw(&p->scratch, n + strlen(path) + 1);
    strcpy(strcpy(whole, l->base) + n, path);
    return intern(p, whole);
}
static Term *next_item(Pl *p, const Load *l) {
    Term *item = variable(p);
    return pl_record(p, item, NULL, l->image, true) ? deref(item) : NULL;
}
static bool skip_part(Pl *p, const Load *l) {
    for (unsigned open = 1; open;) {
        Term *item = next_item(p, l);
        if (!item)
            return false;
        open = open + has(item, "part", 1) - has(item, "end", 0);
    }
    return true;
}
static bool record_sentence(Pl *p, Load *l, Term *t, const Vars *vars) {
    Term *d = has(t, ":-", 1) || has(t, "?-", 1) ? arg(t, 0) : NULL;
    /* What an included text says stands there for the directive. */
    if (d && (has(d, "include", 1) || has(d, "encoding", 1)))
        return true;
    Load *root = l;
    while (!root->roots)
        root = root->outer;
    if (root->own.said != l->in->origin) {
        root->own.said = l->in->origin;
        Term *file = atom(p, below(l, l->in->origin)), *known = root->from;
        while (known && pl_is_cell(p, known) && pl_compare(p, arg(known, 0), file))
            known = arg(known, 1);
        if (!known || !pl_is_cell(p, known))
            root->from = pl_copy(p, &root->kept, cons(p, file, root->from ? root->from : nil(p)), false);
        if (!put_item(p, l, unary(p, "at", file)))
            return false;
    }
    return put_item(p, l, functor3(p, "s", integer(p, (int64_t)l->in->term_line), t,
                                   d && vars ? pl_variable_names(p, vars, true) : nil(p)));
}
static bool ends_with(Name path, Name end) {
    size_t n = strlen(path), m = strlen(end);
    return n > m && !strcmp(path + n - m, end);
}
/* The quick load file that belongs to PATH, if there is one. */
static Name quick_file(Pl *p, Name path) {
    Name slash = strrchr(path, '/'), dot = strrchr(slash ? slash : path, '.');
    size_t n = dot && (!strcmp(dot, ".pl") || !strcmp(dot, ".prolog")) ? (size_t)(dot - path) : strlen(path);
    char *quick = pl_raw(p->heap, n + sizeof(".qlf"));
    memcpy(quick, path, n);
    strcpy(quick + n, ".qlf");
    return access(quick, R_OK) ? NULL : quick;
}

/* The next of the files, or the one that was sought. */
static Step next_file(Pl *p, Load *l) {
    const Loading *asked = &l->asked;
    Term *spec = l->sought;
    Name path = l->place;
    FILE *file = NULL;
    Stream *stream = NULL;
    bool lib = false, within = false;
    const Load *asks = l->recorded ? l->outer : NULL;
    if (pl_swi(p) && !asked->quick && !asked->include && !asked->declares) {
        Name usual = pl_flag_atom(p, "qcompile");
        if (usual && strcmp(usual, "false") && strcmp(usual, "never"))
            l->asked.quick = usual;
    }
    if (spec) {
        l->sought = NULL;
        l->place = NULL;
        if (path) {
            p->opening = file = open_text(path);
            lib = in_library(p, path);
        }
    } else {
        spec = l->files;
        if (!spec || (l->several ? !pl_is_cell(p, spec) : pl_is_nil(p, spec))) {
            pop_load(p);
            return GOES_ON;
        }
        l->files = l->several ? arg(spec, 1) : NULL;
        l->target = l->into;
        if (l->several)
            spec = arg(spec, 0);
        if (pl_swi(p) && !(spec = pl_strip_module(p, spec, &l->target)))
            return IN_SENTENCE;
        l->decided = false;
        Name name = NULL;
        if (asks && asks->image) {
            Term *part = next_item(p, asks);
            if (!part)
                return IN_TEXT;
            within = has(part, "part", 1);
            if (within) {
                path = above(p, asks, pl_name(arg(part, 0)));
                p->opening = file = open_text(path);
            }
        }
        if (!within)
            name = path = asked->stream ? pl_name(spec) : file_named(p, asked, &spec, &lib);
        if (p->error) {
            Term *error = p->error;
            if (asks && asks->record && !put_item(p, asks, atom(p, "elsewhere")))
                return IN_LOAD;
            p->error = error;
            return IN_SENTENCE;
        }
        if (name)
            stream = asked->stream       ? asked->stream
                     : !pl_swi(p) || lib ? NULL
                     : !strcmp(name, "user") ? p->user[PL_USER_INPUT]
                                             : NULL;
        /* The libraries find each other wherever a program has its own. */
        bool own = !lib || libraries_first(p) || in_library(p, l->origin);
        if (!stream && name && own)
            file = open_source(p, l->origin, name, lib, &path);
        bool text = name && (ends_with(name, ".pl") || ends_with(name, ".prolog"));
        if (!stream && !file && name && !text && !lib && pl_swi(p) && p->library_root &&
            quick_file(p, path)) {
            path = quick_file(p, path);
            p->opening = file = open_text(path);
        }
        /* A file that is not beside the text can be in the working directory, or have
         * another extension that the program gives to texts. */
        bool elsewhere = name && (*l->origin || *name == '/') && pl_swi(p) && p->library_root;
        if (!stream && !file && !asked->stream && (elsewhere || has_alias(p, spec))) {
            l->sought = pl_copy(p, &l->passing, spec, false);
            await(p, l, A_PLACE,
                  binary(p, "$find_source", integer(p, (int64_t)l->request), spec));
            return GOES_ON;
        }
    }
    /* A quick load file can take the place of the text, or is to be made of it. What
     * a recorded directive asks for becomes a part of the same file, if it is to. */
    bool part = asks && asks->record && file && !lib && !stream &&
                (asked->consults || (asked->quick && !strcmp(asked->quick, "part")) || asks->own.whole);
    if (pl_swi(p) && p->library_root && !l->decided && !within && !part && !asked->include &&
        !asked->declares && !lib && (file ? !stream : asked->binary && asked->stream) &&
        (asked->quick || asked->into || asked->binary || ends_with(path, ".qlf") || quick_file(p, path))) {
        l->decided = true;
        l->sought = pl_copy(p, &l->passing, spec, false);
        l->place = intern(p, path);
        if (file)
            fclose(file);
        p->opening = NULL;
        Term *ask = functor(p, "$quick_file", 4);
        *pl_arg_slot(ask, 0) = integer(p, (int64_t)l->request);
        *pl_arg_slot(ask, 1) = spec;
        *pl_arg_slot(ask, 2) = asked->stream ? pl_stream_label(p, asked->stream) : atom(p, path);
        *pl_arg_slot(ask, 3) = asked->into ? unary(p, "to", asked->into)
                                           : atom(p, asked->quick ? asked->quick : "never");
        await(p, l, A_PLACE, ask);
        return GOES_ON;
    }
    Stream *image = within ? asks->image : l->image, *record = part ? asks->record : l->record;
    l->image = l->record = NULL;
    PlSource *source = file ? pl_source_of(p, file) : image ? pl_source_named(p, path) : NULL;
    bool elsewhere = source && pl_swi(p) && !source->module && source->into != l->target;
    bool there = source && !source->partial && !asked->include && !asked->declares &&
                 (elsewhere || (asked->once && !(asked->changed && (!file || pl_source_changed(source, file)))));
    if (asks && asks->record &&
        !put_item(p, asks, part && !there ? unary(p, "part", atom(p, below(asks, pl_absolute_path(p, NULL, path))))
                                          : atom(p, "elsewhere")))
        return IN_LOAD;
    if (asked->declares) {
        if (file) {
            fclose(file);
            p->opening = NULL;
        }
        declare(p, &p->autoload, l->target, l->origin, file && !lib ? atom(p, path) : spec, NULL);
        return GOES_ON;
    }
    if (!stream && !file && !image) {
        if (asked->optional)
            return GOES_ON;
        if (!pl_swi(p)) {
            fprintf(p->err, "cannot open %s: %s\n", path, strerror(errno));
            p->load_status = 2;
            drop_loads(p, NULL);
            return GOES_ON;
        }
        size_t unbound;
        pl_drop(pl_vars(p, spec, &unbound));
        if (unbound)
            pl_instantiation(p);
        else
            pl_error(p, "existence_error", "source_sink", spec);
        return IN_SENTENCE;
    }
    if (there) {
        if (file)
            fclose(file);
        p->opening = NULL;
        if (within && !skip_part(p, asks))
            return IN_TEXT;
        if (image && !within)
            pl_close_stream(p, image);
        if (!elsewhere)
            loaded_into(p, l, source);
        bool ok = elsewhere ? pl_permission(p, "load", "source", atom(p, source->origin))
                            : !source->module || import_module(p, l->target, source->module,
                                                               asked->imports, asked->again,
                                                               asking_text(current_text(p)));
        return ok ? GOES_ON : IN_SENTENCE;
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
        text->own.builtin = lib && !strncmp(path + strlen(p->library_root), "system/", 7);
        text->own.must_be_module = asked->module;
        text->own.named = asked->named ? pl_copy(p, &text->kept, asked->named, false) : NULL;
        text->own.replaces = asked->replaces;
    }
    if (stream && !asked->stream) {
        /* What is typed has another name each time. */
        char name[32];
        snprintf(name, sizeof(name), "user://%" PRIu64, ++p->typed_texts);
        path = intern(p, name);
    } else
        path = intern(p, path);
    if (image) {
        text->image = image;
        text->written = l->written;
        text->file = file;
        p->opening = NULL;
        text->text = (Input){.text = "", .origin = path, .at.line = 1};
        text->in = &text->text;
        if (!within) {
            text->stream = image;
            text->stream_id = image->id;
            text->stream_origin = image->input.origin;
            text->owns_stream = image != asked->stream;
        }
    } else if (file && pl_swi(p)) {
        stream = pl_source_stream(p, file, NULL, path);
        text->owns_stream = true;
    } else if (file) {
        text->file = file;
        p->opening = NULL;
        text->text = (Input){.file = file, .origin = path, .at.line = 1};
        text->in = &text->text;
    }
    if (stream && !image) {
        text->stream = stream;
        text->stream_id = stream->id;
        text->stream_origin = stream->input.origin;
        text->in = &stream->input;
        pl_note_start(NULL, text->in);
    }
    if (record || unit)
        text->record = unit ? l->outer->record : record;
    text->roots = record && !part;
    begin_text(p, text, path, unit, l->target);
    if (within || part || unit) {
        text->base = l->outer->base;
        text->own.whole = l->outer->own.whole;
    } else if (image || record) {
        Name slash = strrchr(text->in->origin, '/');
        char *base = pl_raw(p->heap, strlen(text->in->origin) + 1);
        strcpy(base, text->in->origin)[slash ? slash - text->in->origin + 1 : 0] = '\0';
        text->base = intern(p, base);
        text->own.whole = asked->quick && !strcmp(asked->quick, "whole");
    }
    return p->error ? IN_LOAD : GOES_ON;
}

/* A module is declared by the first sentence of a text, or by what the program makes of the
 * beginning of the file. */
static bool may_be_header(const Load *l) {
    return l->sentences <= 1 && l->unit == &l->own && !l->own.is_module;
}
/* :- module(Name, Exports) */
static Step module_header(Pl *p, Load *l, Term *d) {
    Unit *u = l->unit;
    Term *name = arg(d, 0), *exports = arg(d, 1), **items;
    size_t n;
    if (u->named) {
        name = u->named;
        if (pl_tag(name) == VARIABLE) {
            pl_instantiation(p);
            return IN_TEXT;
        }
        if (has(name, "user", 0))
            return GOES_ON;
    } else if (pl_tag(name) == VARIABLE) {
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
    for (PlSource *s = p->files; s; s = s->next)
        if (s != l->source && s->module == pl_name(name) && !s->partial) {
            if (!u->replaces) {
                char *why = pl_raw(p->heap, strlen(s->origin) + sizeof("Already loaded from "));
                strcat(strcpy(why, "Already loaded from "), s->origin);
                pl_permission(p, "redefine", "module", name);
                unify(p, arg(p->error, 1),
                      binary(p, "context", pl_indicator(p, "module", 2), atom(p, why)));
                return IN_TEXT;
            }
            pl_unload_source(p, s);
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
    p->unicode_atoms = "accept";
    if (l->source)
        l->source->module = u->module;
    pl_module_text(p, u->module, l->in->origin, l->in->term_line, u->library);
    for (size_t i = 0; i < n; ++i) {
        Atom *item = pl_capture_term(p, items[i], p->heap);
        bool operator = has(items[i], "op", 3);
        if (operator ? !pl_define_operators(p, u->module, item->expr.elems + 1)
                     : !pl_export_predicate(p, u->module, item)) {
            complain(p, l->in);
            p->load_status = 2;
        } else if (operator)
            pl_export_operator(p, u->module, item);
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
        if (pl_settles(pred) ||
            pl_reserved(p, name, (unsigned)arity) ||
            pl_library_builtin(p, name, (unsigned)arity))
            continue;
        if (!pl_tell(p, "error", binary(p, "undefined_export", atom(p, u->module), pi)))
            fprintf(p->err, "%s: ERROR: exported procedure %s:%s/%d is not defined\n", u->origin,
                    u->module, name, (int)arity);
        p->load_status = 2;
    }
}

/* autoload/1,2 for MODULE. A library knows where the others are. Without a
 * selection only the file tells what it provides. */
static Step autoload_declaration(Pl *p, uint64_t request, Name module, Name origin, Term *d) {
    Term *spec = pl_strip_module(p, arg(d, 0), &module);
    Term *selection = pl_arity(d) == 2 ? arg(d, 1) : NULL;
    bool library = in_library(p, origin);
    if (!spec)
        return IN_SENTENCE;
    if (pl_tag(spec) == VARIABLE)
        return pl_instantiation(p) ? GOES_ON : IN_SENTENCE;
    if (!has_alias(p, spec) && !has(spec, "/", 2) && !file_name(spec) &&
        pl_tag(spec) != PL_TEXT_STRING)
        return pl_type(p, "filespec", spec) ? GOES_ON : IN_SENTENCE;
    Term **items;
    size_t n = 0, promises = 0;
    if (selection && !pl_items(p, selection, false, &items, &n))
        return IN_SENTENCE;
    Pred **promised = pl_raw(p->heap, n * sizeof(*promised));
    for (size_t i = 0; i < n; ++i) {
        Name name, owner = module;
        unsigned arity;
        Atom *item = pl_capture_term(p, items[i], p->heap);
        if (!pl_read_indicator(p, item, &owner, &name, &arity))
            return IN_SENTENCE;
        const Autoload *known = explicit_declaration(p, module, name, arity);
        if (known && pl_compare(p, known->spec, spec))
            return pl_permission(p, "redefine", "imported_procedure", items[i]) ? GOES_ON
                                                                                : IN_SENTENCE;
        Pred *pred = pl_pred_in(p, module, name, arity, true);
        if (pred->defined)
            continue;
        if (!builtin(p, name, arity))
            pred->promised = true;
        else if (!library && !pl_protected(p, name, arity))
            promised[promises++] = pred;
        if (p->error)
            return IN_SENTENCE;
    }
    if (!(p->autoloads & PL_DECLARED_FILES) && !library)
        return request_files(p, request, module, origin,
                             selection ? binary(p, "use_module", spec, selection)
                                       : unary(p, "use_module", spec));
    if (!selection && !library)
        return request_files(p, request, module, origin, unary(p, "autoload", spec));
    const Autoload *a = declare(p, &p->autoload, module, origin, spec, selection);
    if (promises) {
        /* A library of ours that exports a built-in has no other one. */
        Name path;
        FILE *file = open_provider(p, a, &path);
        bool lent = file && in_library(p, path);
        if (file)
            fclose(file);
        p->opening = NULL;
        while (promises)
            promised[--promises]->promised = !lent;
    }
    ++p->definitions;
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
    /* Without saved states there is nothing to prepare or to restore. */
    bool later = when && (has(when, "restore", 0) || has(when, "restore_state", 0) ||
                          has(when, "prepare_state", 0));
    if (when && !now && !main && !program && !later && !has(when, "after_load", 0)) {
        pl_domain(p, "initialization_type", when);
        return IN_SENTENCE;
    }
    Term *goal = pl_module_body(p, module, arg(d, 0));
    if (!goal)
        return IN_SENTENCE;
    PlInit *item = pl_new_init(p, module, goal, when ? pl_name(when) : "after_load");
    if (now) {
        l->starts = item;
        await(p, l, AN_INITIALIZER, p->text_flags.sandboxed ? unary(p, "$safely", goal) : goal);
    }
    if (main)
        p->main_goal = item->goal;
    if (now || main || program || later)
        return GOES_ON;
    /* An included text gives its initializers to the text around it. Without
     * a text they wait for the next one. */
    PlInit **first = u ? &u->first : &p->waiting, **last = u ? &u->last : &p->last_waiting;
    if (*last)
        (*last)->next = item;
    else
        *first = item;
    *last = item;
    return GOES_ON;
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
            (declaring(p, inner) || has(inner, "meta_predicate", 1) ||
             has(inner, "table", 1) || has(inner, "autoload", 1) || has(inner, "autoload", 2) ||
             has(inner, "initialization", 1) || has(inner, "initialization", 2) ||
             pl_load_operation(pl_name(inner), pl_arity(inner))))
            d = inner;
        else
            module = u->module;
    }
    const Declaration *what = declaring(p, d);
    if (swi && has(d, "module", 2) && may_be_header(l))
        return module_header(p, l, d);
    if (swi && has(d, "encoding", 1)) {
        l->sentences = 0;
        if (l->stream &&
            !pl_stream_encoding(p, l->stream, pl_capture_term(p, arg(d, 0), &p->scratch)))
            return IN_TEXT;
        return GOES_ON;
    }
    if (what || (swi && (has(d, "table", 1) || has(d, "meta_predicate", 1)))) {
        Atom *x = pl_capture_term(p, arg(d, 0), p->heap);
        if (swi && what && x->kind == ATOM_VAR) {
            pl_instantiation(p);
            return IN_TEXT;
        }
        if (has(d, "meta_predicate", 1))
            l->directive = pl_copy(p, &l->passing, d, false);
        ok = what                  ? declaration(p, u, module, x, what)
             : has(d, "table", 1) ? pl_table_declare(p, x, module, true)
                                   : meta_declaration(p, module, x);
    } else if (has(d, "initialization", 1) || (swi && has(d, "initialization", 2))) {
        l->directive = pl_copy(p, &l->passing, d, false);
        return schedule_init(p, l, module, d);
    }
    else if (swi && (has(d, "autoload", 1) || has(d, "autoload", 2)))
        return autoload_declaration(p, l->request, module, l->in->origin, d);
    else if (has(d, "include", 1) || has(d, "ensure_loaded", 1) ||
             (swi && pl_tag(d) == FUNCTOR && pl_load_operation(pl_name(d), pl_arity(d)))) {
        l->directive = pl_copy(p, &l->passing, d, false);
        Step step = request_files(p, l->request, module, l->in->origin, d);
        if (step == GOES_ON)
            p->loading->recorded = (l->image || l->record) && !p->loading->asked.include;
        return step;
    }
    else {
        if (p->strict && !has(d, "op", 3) && !has(d, "char_conversion", 2) &&
            !has(d, "set_prolog_flag", 2)) {
            pl_error(p, "syntax_error", "directive", NULL);
            return IN_SENTENCE;
        }
        if (u->module && !(goal = pl_module_body(p, u->module, goal)))
            return IN_SENTENCE;
        /* Only the program's own queries have someone who reads the answers,
         * and in SWI-Prolog a query in a text is a directive. A directive can
         * ask how its variables are called. */
        bool shown = query && !l->request && !swi;
        Term *names = shown || swi ? pl_variable_names(p, vars, shown) : nil(p);
        if (shown)
            goal = binary(p, "?-", names, goal);
        else if (!pl_is_nil(p, names)) {
            Term *known = binary(p, "b_setval", atom(p, "$variable_names"), names);
            goal = binary(p, ",", binary(p, ":", atom(p, "system"), known), goal);
        }
        l->directive = pl_copy(p, &l->passing, d, false);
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
        wait_in_line(p, l, queue, pl_variable_names(p, vars, false));
        return GOES_ON;
    }
    /* A library is asked first, except about the header. */
    bool header = has(t, ":-", 1) && has(arg(t, 0), "module", 2) && may_be_header(l);
    if (p->text_flags.sandboxed && !l->permitted && !header) {
        postpone(p, l, t, vars, NULL);
        l->stated = l->permitted = true;
        await(p, l, A_PERMISSION, binary(p, "$permitted", atom(p, module_name(u->module)), t));
        return GOES_ON;
    }
    l->directive = NULL;
    if (l->record && !l->said && !record_sentence(p, l, t, vars))
        return IN_LOAD;
    bool query = !p->strict && has(t, "?-", 1), directs = has(t, ":-", 1);
    if (u->must_be_module && !u->is_module &&
        !(directs && (has(arg(t, 0), "module", 2) || has(arg(t, 0), "encoding", 1)))) {
        pl_domain(p, "module_header", t);
        return IN_TEXT;
    }
    if (directs || query) {
        l->permitted = false;
        return directive(p, l, arg(t, 0), query, vars);
    }
    if (pl_swi(p) && has(t, ",", 2) && pl_tell(p, "error", atom(p, "cannot_redefine_comma"))) {
        l->permitted = false;
        p->load_status = 2;
        return GOES_ON;
    }
    Term *warning = NULL;
    bool said = l->said;
    bool ok = source_clause(p, u, t, p->library_root ? &warning : NULL, &said);
    if (said && !l->said) {
        postpone(p, l, t, vars, NULL);
        l->stated = l->said = true;
        return GOES_ON;
    }
    l->said = l->permitted = false;
    if (!ok)
        return pl_tag(t) == VARIABLE ? IN_TEXT : IN_SENTENCE;
    Term *notice = p->added && p->added->owner->watched ? pl_notice_of_addition(p) : NULL;
    Term *odd = u->library || !p->library_root ? NULL : pl_clause_warnings(p, t, vars, p->style);
    if (odd) {
        Term *names = pl_variable_names(p, vars, false), *system = atom(p, "system");
        Term *known = binary(p, "b_setval", atom(p, "$variable_names"), names);
        Term *forget = binary(p, "b_setval", atom(p, "$variable_names"), nil(p));
        Term *say = saying(p, "warning", binary(p, "compiler_warnings", pl_reference(p, p->added), odd));
        Term *after = binary(p, ":", system, forget);
        after = notice ? binary(p, ",", after, notice) : after;
        notice = binary(p, ",", binary(p, ":", system, known), binary(p, ",", say, after));
    }
    if (warning) {
        Term *say = saying(p, "warning", warning);
        notice = notice ? binary(p, ",", say, notice) : say;
    }
    if (notice)
        await(p, l, A_NOTICE, notice);
    return GOES_ON;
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
        Term *line = integer(p, l->parts.items[l->parts.count - 1].line);
        l->parts.count = 0;
        pl_error(p, "conditional_compilation_error", "unterminated",
                 binary(p, ":", atom(p, l->in->origin), line));
        return IN_SENTENCE;
    }
    if (l->record && !put_item(p, l, atom(p, "end")))
        return IN_LOAD;
    pl_finish_reload(p);
    check_exports(p, u);
    leave_text(p, l);
    l->closing = true;
    /* Every way to load a module file imports what it exports. */
    const Load *files = that_asks(l);
    return !u->is_module || import_module(p, files ? files->target : NULL, u->module,
                                          files ? files->asked.imports : NULL,
                                          files && files->asked.again,
                                          asking_text(current_text(p)))
               ? GOES_ON
               : IN_TEXT;
}
static Autoload *provider(Pl *, Name *module, Name *name, unsigned arity);
static Term *autoload_request(Pl *, Autoload *, Name name, unsigned arity);
static Name importer(Pl *, const Autoload *, Name module);
/* A directive can need a library that is not loaded yet. This loads before the hooks
 * see the directive, as it can bring some for it. The goals that GOAL joins are
 * looked at from left to right, those behind the first *DONE. The library is for
 * *MODULE in the end. */
static Autoload *missing_library(Pl *p, Name *module, Term *goal, unsigned *done, Name *name,
                                 unsigned *arity, bool *unknown) {
    Term **todo = NULL;
    size_t n = 0, cap = 0;
    unsigned seen = 0;
    Autoload *a = NULL;
    PUSH_TEMP(todo, n, cap, goal);
    while (n && !a && !p->error) {
        Term *t = deref(todo[--n]);
        if (has(t, ",", 2)) {
            PUSH_TEMP(todo, n, cap, arg(t, 1));
            PUSH_TEMP(todo, n, cap, arg(t, 0));
        } else if (seen++ >= *done && pl_tag(t) == FUNCTOR && !has(t, ":", 2) &&
                   !has(t, "module", 2) && !has(t, "encoding", 1) && !has(t, "include", 1) &&
                   !has(t, "initialization", 2)) {
            const Pred *pred = pl_lookup_procedure(p, *module, pl_name(t), pl_arity(t));
            Name home = *module;
            *name = pl_name(t);
            *arity = pl_arity(t);
            if (!(pred && pred->defined) && !pl_reserved(p, *name, *arity)) {
                a = provider(p, &home, name, *arity);
                *unknown |= !a;
                if (a)
                    *module = home;
            }
        }
    }
    *done = seen;
    pl_drop(todo);
    return a;
}
/* The sentence T of the text, whose parts stand at PLACE. */
static Step sentence(Pl *p, Load *l, Term *t, const Vars *vars, Term *place) {
    Unit *u = l->unit;
    bool swi = pl_swi(p);
    Step step = GOES_ON;
    if (swi && vars && vars->quotations && !skipping(l))
        return expand(p, l, t, vars, place);
    if (!l->image && ((swi && conditional(p, l, t, &step)) || skipping(l)))
        return step;
    Name module = u->module, name;
    unsigned arity;
    bool unknown = false;
    Autoload *a = swi && p->library_root && has(t, ":-", 1)
                      ? missing_library(p, &module, arg(t, 0), &l->provided, &name, &arity,
                                        &unknown) : NULL;
    if (p->error)
        return IN_SENTENCE;
    bool indexes = !a && unknown && pl_looks_for_indexes(p);
    if (a || indexes) {
        postpone(p, l, t, vars, place);
        if (a)
            return request_files(p, l->request, importer(p, a, module), a->origin,
                                 autoload_request(p, a, name, arity));
        l->provided = 0;
        await(p, l, AN_INDEX, atom(p, "reload_library_index"));
        return GOES_ON;
    }
    bool body = has(t, ":-", 1) || has(t, "-->", 2) || has(t, "==>", 2) || pl_split(p, t).body;
    bool ends = has(t, "end_of_file", 0) && u != &l->own;
    if (p->library_root && !ends && !l->image &&
        (l->in->functional || rewrites(p, u, 0, body ? HOOKS : GOALS)))
        return expand(p, l, t, vars, place);
    return statement(p, l, t, vars);
}
/* The same for a quick load file. No expansion looks at its sentences again. */
static Step read_image(Pl *p, Load *l) {
    Term *item = next_item(p, l);
    if (!item)
        return IN_TEXT;
    if (has(item, "at", 1) && is_atom(arg(item, 0)))
        p->source_origin = l->in->origin = above(p, l, pl_name(arg(item, 0)));
    else if (has(item, "s", 3) && pl_tag(arg(item, 0)) == INTEGER) {
        p->source_line = l->in->term_line = l->in->at.line = (unsigned)pl_i64(arg(item, 0));
        memcpy(l->at, (uint64_t[4]){0, p->source_line, 0, 0}, sizeof(l->at));
        Vars vars = {0};
        for (Term *names = arg(item, 2); pl_is_cell(p, names); names = arg(names, 1))
            PUSH_TEMP(vars.items, vars.len, vars.cap,
                      ((Variable){.name = pl_name(arg(arg(names, 0), 0)), .var = arg(arg(names, 0), 1)}));
        ++l->sentences;
        l->sentence = arg(item, 1);
        l->fresh = true;
        Step step = sentence(p, l, l->sentence, &vars, NULL);
        pl_drop(vars.items);
        return step;
    } else if (has(item, "end", 0))
        l->last = true;
    else
        return pl_error(p, "syntax_error", "quick_load_file", NULL) ? GOES_ON : IN_TEXT;
    return GOES_ON;
}
/* Go on with a text until a goal is needed, or by one sentence. */
static Step read_text(Pl *p, Load *l) {
    Unit *u = l->unit;
    Vars vars = {0};
    Step step = GOES_ON;
    if (l->given_up) {
        drop_loads(p, NULL);
        return GOES_ON;
    }
    if (l->postponed) {
        Term *kept = l->postponed, *place = arg(kept, 2), *quotations = arg(kept, 3);
        bool stated = l->stated;
        l->postponed = NULL;
        l->stated = false;
        named(p, arg(kept, 1), &vars);
        vars.quotations = pl_is_nil(p, quotations) ? NULL : quotations;
        step = stated ? statement(p, l, arg(kept, 0), &vars)
                      : sentence(p, l, arg(kept, 0), &vars, pl_is_nil(p, place) ? NULL : place);
        pl_drop(vars.items);
        return step;
    }
    if (l->fresh) {
        l->sentence = NULL;
        l->fresh = false;
    }
    if (l->queue && pl_is_cell(p, l->queue)) {
        Term *cell = l->queue;
        l->queue = arg(cell, 1);
        named(p, l->names, &vars);
        step = statement(p, l, arg(cell, 0), &vars);
        pl_drop(vars.items);
        return step;
    }
    l->queue = l->names = NULL;
    if (l->closing) {
        PlInit *next = u->first;
        if (next) {
            u->first = next->next;
            l->starts = next;
            if (l->guarded)
                await(p, l, AN_INITIALIZER, unary(p, "$safely", next->goal));
            else {
                l->goal = next->goal;
                l->awaited = AN_INITIALIZER;
            }
        } else if (l->roots && !l->told) {
            l->told = true;
            await(p, l, A_NOTICE, functor3(p, "$quick_done", pl_stream_label(p, l->record),
                                           atom(p, l->own.origin), l->from ? l->from : nil(p)));
        } else
            pop_load(p);
        return GOES_ON;
    }
    if (l->ended || l->last || (l->stream && !stream_open(l)))
        return finish_text(p, l);
    l->sentence = l->directive = NULL;
    l->provided = 0;
    if (l->passing.head)
        arena_reset(&l->passing, (ArenaMark){0});
    if (l->image)
        return read_image(p, l);
    /* The header of a library is read before its module is there. What the program
     * calls an operator is none for a library. */
    bool header = u->library && !u->is_module;
    PlReading reading = {
        .syntax = header ? pl_plain_syntax(p) : pl_read_syntax(p, u->module),
        .module = header ? p->system : u->module,
        .places = rewrites(p, u, 1, GOALS) || rewrites(p, u, GOALS + 1, HOOKS),
    };
    Input *in = l->in;
    in->functional = false;
    Term *t = pl_read_with(p, in, &vars, &reading);
    memcpy(l->at, reading.at, sizeof(l->at));
    p->source_line = in->term_line;
    if (!t && p->error) {
        if (pl_input_failed(in))
            step = IN_TEXT;
        else if (skipping(l))
            p->error = NULL;
        else
            step = IN_SENTENCE;
    } else if (!t) {
        l->last = true;
        if (pl_swi(p) && u == &l->own && rewrites(p, u, 0, GOALS))
            step = expand(p, l, atom(p, "end_of_file"), NULL, NULL);
    } else {
        ++l->sentences;
        l->sentence = t;
        l->fresh = true;
        bool looks = pl_swi(p) && p->style & 2 && !u->library && !skipping(l);
        Term *single = looks ? pl_single_names(p, &vars) : NULL;
        if (single && pl_tell(p, "warning", binary(p, "singletons", t, single)))
            postpone(p, l, t, &vars, reading.place);
        else
            step = sentence(p, l, t, &vars, reading.place);
    }
    pl_drop(vars.items);
    return step;
}

/* Go on with the loads above BASE until one waits for a goal. NULL when
 * they are complete, or when their error has come down to BASE. */
static Load *go_on(Pl *p, const Load *base) {
    pl_idle_scan(p);
    p->context = NULL;
    p->context_arity = 0;
    while (!p->error && p->loading != base) {
        Load *l = p->loading;
        if (l->awaited)
            return l;
        if (l->notices) {
            Term *say = l->notices;
            l->notices = NULL;
            await(p, l, A_NOTICE, say);
            return l;
        }
        Mark before = mark(p);
        ArenaMark scratch = arena_mark(&p->scratch), terms = arena_mark(&p->run.scan->terms);
        Input *at = l->reads ? l->in : asking_text(l->outer);
        Step step = l->reads ? read_text(p, l) : next_file(p, l);
        if (step != GOES_ON)
            fail_load(p, base, step, at);
        if (p->loading != base && p->loading->awaited)
            return p->loading;
        if (!p->error) {
            pl_reset(p, before);
            arena_reset(&p->scratch, scratch);
            arena_reset(&p->run.scan->terms, terms);
        }
    }
    return NULL;
}
/* The awaited goal succeeded (0), failed (1) or raised the error of the
 * session (2). */
static void settle(Pl *p, const Load *base, int outcome) {
    Load *l = p->loading;
    Awaited what = l->awaited;
    l->awaited = NOTHING;
    if (what == A_PLACE) {
        if (outcome == 2) {
            l->sought = NULL;
            fail_load(p, base, IN_SENTENCE, asking_text(l->outer));
        }
    } else if (what == A_CONDITION) {
        if (outcome == 0)
            l->parts.items[l->parts.count - 1].state = READ;
        else if (outcome == 2) {
            complain(p, NULL);
            p->load_status = 2;
        }
    } else if (what == A_PERMISSION) {
        if (outcome) {
            if (outcome == 1)
                pl_permission(p, "load", "sandboxed_sentence", arg(l->postponed, 0));
            l->postponed = NULL;
            l->stated = l->permitted = false;
            fail_load(p, base, IN_SENTENCE, NULL);
        }
    } else if (what == AN_INITIALIZER && outcome && pl_swi(p)) {
        const PlInit *init = l->starts;
        Name module = init->module;
        Term *goal = pl_strip_module(p, init->goal, &module);
        Term *at = init->text ? binary(p, ":", atom(p, init->text), integer(p, init->line)) : atom(p, "-");
        goal = binary(p, ":", atom(p, module_name(module)), goal);
        if (outcome == 1) {
            if (!pl_tell(p, "warning", binary(p, "initialization_failure", goal, at)))
                fprintf(p->err, "%s: warning: initialization goal failed\n", l->in->origin);
            p->load_status = p->load_status ? p->load_status : 1;
        } else {
            if (p->error != p->memory_error)
                p->error = functor3(p, "initialization_error", goal, thrown(p->error), at);
            complain(p, NULL);
            p->load_status = 2;
        }
    } else if (outcome == 2)
        fail_load(p, base, IN_SENTENCE, NULL);
    else if (outcome == 1 && what == AN_INITIALIZER) {
        p->load_status = p->load_status ? p->load_status : 1;
        drop_loads(p, base);
    } else if (outcome == 1 && what != A_NOTICE && what != AN_INDEX) {
        l->directive = what == AN_EXPANSION ? l->sentence : l->directive;
        directive_failed(p, l);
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
    pl_module_text(p, module, NULL, 0, true);
    return own_clauses(p, module, driving);
}
/* The load is known by its request, since an exception can have left other
 * loads above it. */
static bool resume_request(Pl *p, uint64_t request, const Load **base) {
    *base = NULL;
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
static bool resume_load(Pl *p, Term *id, const Load **base) {
    *base = NULL;
    return pl_tag(id) == INTEGER ? resume_request(p, (uint64_t)pl_i64(id), base)
                                 : pl_type(p, "integer", id);
}
/* '$load_from'(+Load, +Path): where the file is that it looks for. */
bool pl_load_from(Pl *p, const PlCall *call) {
    const Load *base;
    Atom *id = pl_value(p, call->args[0]);
    Name path = pl_system_text(p, call->args[1], 0, "atom");
    if (!path || !pl_is_int64(id) || !resume_request(p, (uint64_t)id->ground.ival, &base))
        return false;
    p->loading->place = intern(p, path);
    return true;
}
/* '$quick_from'(+Load, +Stream, +Path, +Time): the text at PATH, which was written at
 * this time, is read from a quick load file. '$quick_to'(+Load, +Stream): it goes to one. */
bool pl_quick_from(Pl *p, const PlCall *call) {
    const Load *base;
    Atom *id = pl_value(p, call->args[0]);
    bool from = call->signature->arity == 4;
    Stream *s = pl_select_stream(p, call->args[1], from, -1);
    Name path = s && from ? pl_system_text(p, call->args[2], 0, "atom") : "";
    if (!s || !path || !pl_is_int64(id) || !resume_request(p, (uint64_t)id->ground.ival, &base))
        return false;
    Load *l = p->loading;
    *(from ? &l->image : &l->record) = s;
    if (!from)
        return true;
    const Atom *time = pl_value(p, call->args[3]);
    double at = time->kind == ATOM_GROUNDED && time->ground.gkind == GV_FLOAT ? time->ground.fval : 0;
    l->place = intern(p, path);
    l->written.tv_sec = (time_t)at;
    l->written.tv_nsec = (long)((at - (double)l->written.tv_sec) * 1e9);
    return true;
}
/* compiling/0: a quick load file is being made. */
bool pl_compiling(Pl *p, const PlCall *call) {
    (void)call;
    const Load *l = current_text(p);
    return l && l->record;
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
/* '$load_terms'(+Load, +Sentences, +Names): what an expansion gives. */
bool pl_load_terms(Pl *p, Term *id, Term *terms, Term *names) {
    const Load *base;
    if (!resume_load(p, id, &base))
        return false;
    wait_in_line(p, p->loading, terms, names);
    return true;
}
/* '$load_end'(+Load): forget it. */
bool pl_load_end(Pl *p, Term *id) {
    const Load *base;
    if (resume_load(p, id, &base))
        drop_loads(p, base);
    return !p->error;
}
/* A declaration as a goal speaks for the text that is loaded. */
bool pl_declare(Pl *p, const PlCall *call) {
    const Load *l = current_text(p);
    return declaration(p, l ? l->unit : NULL, NULL, call->args[0],
                       declares_predicates(p, call->signature->name));
}
bool pl_declare_meta(Pl *p, const PlCall *call) {
    return meta_declaration(p, NULL, call->args[0]);
}
/* Validate one entire signature before replacing an earlier one.
 * The declaration can precede the definition and confers no answers. */
bool pl_declare_mode(Pl *p, const PlCall *call) {
    PlDeclared *open = pl_declared(p, call->args[0], call->module);
    for (; next_declaration(p, &open, true); open = open->next) {
        Atom *head = open->part;
        if (cetta_term_is_nil(head, p->lists))
            return false;
        unsigned arity = 0;
        Name name = pl_called(p, head, &arity);
        if (!name)
            return pl_atom_type(p, "callable", head);
        char *modes = pl_raw(&p->scratch, arity + 1);
        uint32_t outputs = 0;
        for (unsigned i = 0; i < arity; ++i) {
            Atom *field = pl_value(p, pl_part(p, head, i));
            if (pl_has(field, "+", 0))
                modes[i] = '+';
            else if (pl_has(field, "?", 0))
                modes[i] = '?';
            else if (pl_has(field, "-", 0)) {
                modes[i] = '-';
                outputs |= pl_column(i);
            } else if (field->kind == ATOM_SYMBOL || cetta_term_is_nil(field, p->lists))
                return pl_atom_domain(p, "mode", field);
            else
                return pl_atom_type(p, "mode", field);
        }
        modes[arity] = 0;
        Pred *pred = pl_definition(p, open->module, name, arity);
        if (!pred)
            return false;
        DefinitionNote *note = note_for(p, pred);
        note->mode_order = ++p->serial;
        pred->modes = note->modes = intern(p, modes);
        pred->outputs = note->outputs = outputs;
        pred->columns_classified = false;
    }
    return !p->error;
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
Name pl_syntax_module(Pl *p) {
    const Load *l = current_text(p);
    return l ? l->unit->module : p->typein;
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
    for (size_t i = 0; ok && i < n; i++) {
        bool said = false;
        ok = source_clause(p, l->unit, items[i], NULL, &said) &&
             (!said || source_clause(p, l->unit, items[i], NULL, &said));
    }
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
    if (has(key, "term", 0))
        return l->sentence && unify(p, value, pl_copy(p, p->heap, l->sentence, false));
    if (has(key, "directive", 0)) {
        if (l->awaited != A_DIRECTIVE && l->awaited != A_QUERY)
            return false;
        return unify(p, value, pl_copy(p, p->heap, l->directive, false));
    }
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
        if (file && p->argc && !p->program_file)
            p->program_file = intern(p, pl_absolute_path(p, NULL, path));
        if (pl_swi(p)) {
            l->stream = pl_source_stream(p, file, text, path);
            l->stream_id = l->stream->id;
            l->stream_origin = path;
            l->owns_stream = true;
            l->in = &l->stream->input;
        } else {
            l->file = file;
            p->opening = NULL;
            l->text = (Input){.file = file, .text = text, .origin = path, .at.line = 1};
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
        if (file && pl_swi(p) && p->library_root && ends_with(path, ".qlf")) {
            /* The file is no text. A text that asks for it is. */
            fclose(file);
            file = NULL;
            if (p->argc && !p->program_file)
                p->program_file = intern(p, pl_absolute_path(p, NULL, path));
            char *ask = pl_raw(p->heap, 2 * strlen(path) + sizeof(":- load_files('',[]).")), *to = ask;
            to = stpcpy(to, ":- load_files('");
            for (const char *s = path; *s; *to++ = *s++)
                if (*s == '\'' || *s == '\\')
                    *to++ = '\\';
            strcpy(to, "',[]).");
            text = ask;
        }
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
        bool declares = has(d, "autoload", 1) || has(d, "autoload", 2);
        Step step = declares ? autoload_declaration(p, request, module, origin, d)
                             : request_files(p, request, module, origin, d);
        if (step == GOES_ON && go_on(p, base)) {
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

static FILE *open_provider(Pl *p, const Autoload *a, Name *path) {
    bool lib = has(a->spec, "library", 1);
    Name name = !lib              ? written_name(p, a->spec)
                : p->library_root ? library_name(p, arg(a->spec, 0))
                                  : NULL;
    return name ? open_source(p, a->origin, name, lib, path) : NULL;
}
static bool discover(Pl *p, Autoload *a) {
    Name path;
    FILE *file = open_provider(p, a, &path);
    if (!file)
        return false;
    Input in = {.file = file, .origin = path, .at.line = 1};
    Vars vars = {0};
    PlReading reading = {.syntax = pl_plain_syntax(p),
                         .module = in_library(p, path) ? p->system : a->module};
    Term *header = pl_read_with(p, &in, &vars, &reading);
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
/* The declaration LIST has for MODULE that provides NAME/ARITY, if any. Without
 * ANY it is one that always loads. */
static Autoload *providing(Pl *p, Autoload *list, Name module, Name name, unsigned arity,
                           bool any) {
    for (int pass = 1; pass >= 0; --pass) {
        for (Autoload *a = list; a; a = a->next) {
            if (a->module != module || a->explicit != pass)
                continue;
            if (!any && !always_loads(p, a))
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
    Input in = {.file = file, .origin = path, .at.line = 1};
    /* An earlier reading can have ended for want of memory. */
    p->catalog = NULL;
    while (file) {
        Vars vars = {0};
        PlReading reading = {.syntax = pl_plain_syntax(p), .module = p->system};
        Term *spec = pl_read_with(p, &in, &vars, &reading);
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
/* The library that defines a built-in, if one does. */
static Autoload *defining(Pl *p, Name name, unsigned arity) {
    return providing(p, catalog(p), NULL, name, arity, false);
}
/* What is declared for MODULE, or else for the first of its bases that has it. */
static Autoload *declared_for(Pl *p, Name module, Name name, unsigned arity, bool any) {
    Autoload *a = providing(p, p->autoload, module, name, arity, any);
    const Name *items;
    for (size_t i = 0, n = pl_bases(p, module, &items); !a && !p->error && i < n; i++)
        a = declared_for(p, items[i], name, arity, any);
    return a;
}
/* What loads for a call of the predicate, which can be defined under another name in
 * the module that it is imported from, or that has promised it. What this module and
 * its bases declare comes first, and the library's list last. But a built-in comes
 * before what the program declares, unless it names this predicate, and before other
 * libraries that export it. A call can also name the module of a library that is not
 * loaded yet. */
static Autoload *provider(Pl *p, Name *module_in, Name *name_in, unsigned arity) {
    const Pred *pred = pl_lookup_procedure(p, *module_in, *name_in, arity);
    if (pred && !pred->defined) {
        *module_in = pred->module;
        *name_in = pred->name;
    }
    Name module = *module_in, name = *name_in;
    bool any = p->autoloads & (module ? PL_LIBRARIES : PL_USER_LIBRARIES);
    Autoload *a = declared_for(p, module, name, arity, p->autoloads & PL_DECLARED_FILES);
    const Pred *entry = a ? pl_own_pred(p, a->module, name, arity) : NULL;
    if (a && !always_loads(p, a) && !(entry && entry->promised)) {
        Autoload *own = defining(p, name, arity);
        if (own || p->error)
            return own;
    }
    if (!a && !p->error)
        a = defining(p, name, arity);
    if (!a && !p->error)
        a = providing(p, catalog(p), NULL, name, arity, any);
    if (!a && !p->error)
        a = providing(p, p->indexed, NULL, name, arity, any);
    if (!a && !p->error && module && !pl_library_module(p, module) &&
        (any || *module == '$')) {
        for (a = p->catalog; a && a->defines != module;)
            a = a->next;
        for (a = a ? a : p->indexed; a && a->defines != module;)
            a = a->next;
    }
    return a;
}
/* clause/2,3 load a predicate only where a declaration names it. A library
 * that would provide it to a call does not make its clauses visible. */
bool pl_auto_clauses(Pl *p, Name module, Name name, unsigned arity) {
    const Pred *pred = pl_lookup_procedure(p, module, name, arity);
    return pred && pred->promised && !pred->defined && !pl_reserved(p, name, arity);
}
/* Is it a built-in that a library defines, loaded or not? */
bool pl_library_builtin(Pl *p, Name name, unsigned arity) {
    return pl_swi(p) && defining(p, name, arity);
}
/* The program has not been asked yet which other directories have libraries. Now a
 * predicate is missing that is in none of the known ones. */
bool pl_looks_for_indexes(Pl *p) {
    bool first = pl_swi(p) && p->library_root && !p->index_read &&
                 (p->autoloads & (PL_USER_LIBRARIES | PL_LIBRARIES));
    p->index_read |= first;
    return first;
}
/* '$index_library'(+File, +Module, +Exports): this library loads by itself, too, after
 * those of the system's list. '$forget_index' takes that back for all of them. */
bool pl_index_library(Pl *p, const PlCall *call) {
    Name file = pl_system_text(p, call->args[0], 0, "atom");
    Name module = file ? pl_system_text(p, call->args[1], 0, "atom") : NULL;
    if (!module)
        return false;
    p->index_read = true;
    Autoload *a = pl_alloc(&p->index, sizeof(*a)), **last = &p->indexed;
    *a = (Autoload){.origin = intern(p, ""), .defines = intern(p, module),
                    .spec = pl_copy(p, &p->index, atom(p, intern(p, file)), false),
                    .exports = pl_copy(p, &p->index, pl_fault_culprit(p, call->args[2]), false)};
    if (!pl_items(p, a->exports, false, NULL, NULL))
        return false;
    while (*last)
        last = &(*last)->next;
    *last = a;
    return true;
}
bool pl_forget_index(Pl *p, const PlCall *call) {
    (void)call;
    p->index_read = true;
    p->indexed = NULL;
    arena_free(&p->index);
    arena_init_detached(&p->index);
    return true;
}
/* A file that the program has declared stays declared when it was loaded. */
static bool is_pending(const Pl *p, const Autoload *a) {
    return !a->listed && !pl_library_module(p, a->module);
}
bool pl_declares_files(const Pl *p) {
    const Autoload *a = p->autoload;
    while (a && !is_pending(p, a))
        a = a->next;
    return a != NULL;
}
/* '$declared_files'(-Files): what autoload/1,2 has named in the program since this was
 * asked last, as declared(Module, Written, File, Imports, Text:Line). */
bool pl_declared_files(Pl *p, const PlCall *call) {
    Term *list = nil(p), **end = &list;
    for (const Autoload *a = p->autoload; a; a = a->next) {
        if (!is_pending(p, a))
            continue;
        Name path;
        FILE *file = open_provider(p, a, &path);
        if (p->error)
            return false;
        Term *x = functor(p, "declared", 5);
        *pl_arg_slot(x, 0) = atom(p, module_name(a->module));
        *pl_arg_slot(x, 1) = a->spec;
        *pl_arg_slot(x, 2) = file && !in_library(p, path) ? atom(p, path) : a->spec;
        *pl_arg_slot(x, 3) = a->explicit ? a->exports : atom(p, "all");
        *pl_arg_slot(x, 4) = binary(p, ":", atom(p, a->origin), integer(p, a->line));
        if (file)
            fclose(file);
        p->opening = NULL;
        *end = cons(p, x, nil(p));
        end = pl_arg_slot(*end, 1);
    }
    if (!pl_match_terms(p, call->args, &list, 1, NULL))
        return false;
    for (Autoload *a = p->autoload; a; a = a->next)
        a->listed = true;
    return true;
}
/* The file of a library, without its extension, or NULL if there is none. */
static Name library_file(Pl *p, const Autoload *a) {
    Name path;
    FILE *text = open_provider(p, a, &path);
    if (!text)
        return NULL;
    fclose(text);
    p->opening = NULL;
    size_t n = strlen(path);
    char *stem = pl_raw(&p->scratch, n + 1);
    memcpy(stem, path, n + 1);
    if (n > 3 && !strcmp(path + n - 3, ".pl"))
        stem[n - 3] = 0;
    return stem;
}
/* The libraries that load by themselves but do not define built-ins, from A on. */
static Autoload *next_library(Pl *p, Autoload *a, bool *indexed) {
    for (;; a = a->next) {
        if (!a && !*indexed) {
            *indexed = true;
            a = p->indexed;
        }
        if (!a || (!always_loads(p, a) && (a->exports || discover(p, a))) || p->error)
            return p->error ? NULL : a;
    }
}
/* '$in_library'(?Name, ?Arity, -File) */
bool pl_in_library(Pl *p, const PlCall *call) {
    Atom *given = pl_value(p, call->args[0]), *arity = pl_value(p, call->args[1]);
    unsigned none;
    Name name = pl_called(p, given, &none);
    if (given->kind != ATOM_VAR && given->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", given);
    if (arity->kind != ATOM_VAR && !pl_is_int64(arity))
        return pl_atom_type(p, "integer", arity);
    if (pl_looks_for_indexes(p))
        return pl_run_first(p, call, "reload_library_index");
    PlAnswers found = {0};
    bool indexed = false;
    for (Autoload *a = next_library(p, catalog(p), &indexed); a; a = next_library(p, a->next, &indexed)) {
        Atom *file = NULL;
        for (Term *l = a->exports; pl_is_cell(p, l); l = arg(l, 1)) {
            Term *x = arg(l, 0);
            bool grammar = has(x, "//", 2);
            if (!grammar && !has(x, "/", 2))
                continue;
            int64_t n = pl_i64(arg(x, 1)) + (grammar ? 2 : 0);
            if ((name && pl_name(arg(x, 0)) != name) ||
                (arity->kind != ATOM_VAR && arity->ground.ival != n))
                continue;
            if (!file) {
                Name path = library_file(p, a);
                if (!path)
                    break;
                file = pl_symbol_atom(p, path);
            }
            pl_answer(p, call, &found, pl_symbol_atom(p, pl_name(arg(x, 0))), pl_integer_atom(p, n), file);
        }
        if (p->error)
            return false;
    }
    return !p->error && pl_answers(p, call, &found);
}
/* '$find_library'(?Module, +Name, +Arity, -Home, -File): the first library with this
 * predicate, and the module that it defines. */
bool pl_find_library(Pl *p, const PlCall *call) {
    unsigned none;
    Atom *given = pl_value(p, call->args[1]);
    Name name = pl_called(p, given, &none);
    int64_t arity;
    if (given->kind != ATOM_SYMBOL)
        return pl_atom_type(p, pl_is_compound(p->run.scan, given) ? "atomic" : "callable", given);
    if (!pl_int_argument(p, call->args[2], &arity))
        return false;
    bool indexed = false;
    Autoload *a = next_library(p, catalog(p), &indexed);
    while (a && (arity < 0 || arity > PL_MAX_ARITY || !declares(p, a->exports, name, (unsigned)arity)))
        a = next_library(p, a->next, &indexed);
    Name file = a && a->defines ? library_file(p, a) : NULL;
    if (!file)
        return pl_looks_for_indexes(p) && pl_run_first(p, call, "reload_library_index");
    Atom *home = pl_symbol_atom(p, a->defines), *module = pl_value(p, call->args[0]);
    return (module->kind != ATOM_VAR || meet(p, module, home)) && meet(p, call->args[3], home) &&
           meet(p, call->args[4], pl_symbol_atom(p, file));
}
/* What the libraries that load themselves define: the built-ins, or everything. */
void pl_each_library_predicate(Pl *p, bool every, void (*visit)(void *, Name, unsigned),
                               void *data) {
    for (Autoload *a = catalog(p); a; a = a->next) {
        if (!(every || always_loads(p, a)) || (!a->exports && !discover(p, a)))
            continue;
        for (Term *list = a->exports; pl_is_cell(p, list); list = arg(list, 1)) {
            Term *x = arg(list, 0);
            if (has(x, "/", 2))
                visit(data, pl_name(arg(x, 0)), (unsigned)pl_i64(arg(x, 1)));
        }
    }
}
/* The file, without its extension, that a call of the predicate loads. */
Name pl_autoload_file(Pl *p, Name module, Name name, unsigned arity) {
    const Autoload *a = provider(p, &module, &name, arity);
    return a ? library_file(p, a) : NULL;
}
/* The module that will define it, as far as that is known without loading it. */
Name pl_autoload_module(Pl *p, Name module, Name name, unsigned arity) {
    const Autoload *a = provider(p, &module, &name, arity);
    return a ? a->defines : NULL;
}
static Term *autoload_request(Pl *p, Autoload *a, Name name, unsigned arity) {
    Term *list = nil(p);
    if (declares(p, a->exports, name, arity))
        list = cons(p, pl_indicator(p, name, arity), list);
    return binary(p, "use_module", a->spec, list);
}
/* The module that the library of A is loaded into when MODULE needs it. A built-in
 * is the system's, where every module finds it. */
static Name importer(Pl *p, const Autoload *a, Name module) {
    return !a->module && always_loads(p, a) ? p->system : module;
}
static bool provided(Pl *p, Name module, Name name, unsigned arity) {
    Pred *pred = pl_pred_in(p, module, name, arity, false);
    return (pred && pred->defined) || builtin(p, name, arity);
}
/* The same for a predicate that is missing: 0 when no declaration provides
 * it, 1 after loading it, with what remains to be done as for pl_begin_load,
 * and -1 when the load fails. The call is to be retried after that. A library
 * can export a name that it does not define. */
int pl_begin_autoload(Pl *p, Name module, Name name, unsigned arity, Term ***goals,
                      size_t *n, ArenaMark *mark) {
    *mark = arena_mark(p->saved);
    *goals = NULL;
    *n = 0;
    Autoload *a = provider(p, &module, &name, arity);
    if (!a)
        return p->error ? -1 : 0;
    /* A qualified call can load the defining module for a predicate
     * that is not exported. The system imports the library's exports,
     * but this call is resolved in the module it named. */
    Name target = importer(p, a, module);
    Name lookup = a->defines == module ? module : target;
    *goals = pl_raw(p->saved, sizeof(**goals));
    if (!begin_load(p, target, a->origin, autoload_request(p, a, name, arity), *goals))
        return -1;
    *n = **goals != NULL;
    return *n || provided(p, lookup, name, arity);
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
        /* Result slots belong to the activation but are private to the
         * reader. Append them after the names written in the query. */
        for (Term *qs = p->run.vars.quotations; goal && qs && pl_is_cell(p, qs);
             qs = raw_arg(qs, 1)) {
            Term *result = raw_arg(raw_arg(qs, 0), 3);
            PUSH_TEMP(p->run.vars.items, p->run.vars.len, p->run.vars.cap,
                      ((Variable){"_", result, 1}));
        }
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
            query = expand_quotations(p, p->typein, &p->run.vars, query);
            prepare_goal(p, query, false, true);
        }
    }
    pl_leave(&guard);
    return p->error && !p->active ? 2 : 0;
}
int cetta_prolog_query(Pl *p, const char *text) {
    Input in = {.text = text, .at.line = 1, .origin = "<query>"};
    CettaTermDomainScope scope = {0};
    if (p->symbols != g_symbols && !cetta_term_domain_enter(p->domain, &scope))
        return 2;
    int status = read_query(p, &in, true);
    if (!status && p->run.scan)
        p->run.scan->observe_residue = true;
    cetta_term_domain_leave(&scope);
    return status;
}
/* The prompt of the ISO profiles. That of SWI-Prolog is in its library. */
static int repl(Pl *p) {
    bool interactive = isatty(pl_descriptor(p->user[PL_USER_INPUT]));
    Input *in = &p->user[PL_USER_INPUT]->input;
    while (!p->halt) {
        if (interactive) {
            if (p->typein)
                fprintf(stdout, "%s:  ", p->typein);
            fputs("?- ", stdout);
            fflush(stdout);
            p->next_prompt = "";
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
static int startup_goal(Pl *p, Term *goal, const PlInit *init);
static int library_goal(Pl *p, Name module, Term *goal) {
    return startup_goal(p, pl_copy(p, &p->db, binary(p, ":", atom(p, module), goal), false), NULL);
}
/* Run a goal of the start. INIT tells which one it is to be called, if it does not succeed. */
static int startup_goal(Pl *p, Term *goal, const PlInit *init) {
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
    bool told = !p->error && (rc != 1 || p->halt);
    if (!told && init && init->text && pl_swi(p) && p->library_root && p->error != p->memory_error) {
        Name module = init->module;
        Term *plain = pl_strip_module(p, goal, &module);
        Term *at = binary(p, ":", atom(p, init->text), integer(p, init->line));
        at = binary(p, "@", binary(p, ":", atom(p, module_name(module)), plain), at);
        Term *why = p->error ? thrown(p->error) : atom(p, "failed");
        Term *say = pl_copy(p, &p->db, saying(p, "error", binary(p, "init_goal_failed", why, at)), false);
        p->error = NULL;
        startup_goal(p, say, NULL);
    } else if (p->error)
        pl_diagnostic(p, NULL);
    return rc;
}

/* Both source entry points use the same library catalog. Without the folder there are no
 * libraries, and an error is then written as it is, because its text comes from one of them. */
int pl_swi_libraries(Pl *p, const char *root) {
    char path[PATH_MAX + sizeof("/lib/prolog/")];
    struct stat folder;
    if (!root || !*root)
        return 0;
    int n = snprintf(path, sizeof(path), "%s/lib/prolog/", root);
    if (n < 0 || (size_t)n >= sizeof(path))
        return 2;
    if (stat(path, &folder) || !S_ISDIR(folder.st_mode))
        return 0;
    SymbolId id = symbol_try_intern_cstr(p->symbols, path);
    if (!id)
        return 2;
    p->library_root = symbol_bytes(p->symbols, id);
    return 0;
}

/* The program ends with STATUS. In SWI-Prolog the goals of at_halt/1 run before, and
 * other threads come to their end. If one of the goals cancels the end, that is asked
 * for once more, with status 1. */
static int end_program(Pl *p, int status) {
    Name module = intern(p, "system_halting");
    const Pred *hook = pl_own_pred(p, module, intern(p, "$run_at_halt"), 1);
    bool concerned = p->tasks || (hook && hook->defined);
    if (!concerned || p->ends || (!p->halt && status == 3))
        return status;
    for (bool asked = p->halt;; asked = false, status = 1) {
        p->halt = false;
        if (library_goal(p, "system", unary(p, "$run_at_halt", integer(p, status))) != 1 || !asked)
            return status;
    }
}

/* The program and QUERY, and then the prompt if somebody is there. */
static int run_program(Pl *p, const char *file, const char *source, const char *query) {
    int rc = 0;
    char root[PATH_MAX];
    if (pl_swi(p) && cetta_library_root_for_exec_path(*p->argv, root, sizeof root))
        rc = pl_swi_libraries(p, root);
    if (!rc && pl_swi(p) && !p->library_root)
        fputs("warning: the folder lib/prolog of this installation is missing\n", stderr);
    if (!rc && (file || source))
        rc = cetta_prolog_load(p, file, source);
    /* In SWI-Prolog a program whose errors were passed over runs. The status
     * tells of them, unless the program or its user decides it. */
    int loaded = pl_swi(p) && (rc == 1 || rc == 2) && !p->load_ended ? rc : 0;
    if (loaded && !p->halt)
        rc = 0;
    if (!rc && !p->halt && query) {
        Input in = {.text = query, .at.line = 1, .origin = "<query>"};
        rc = read_query(p, &in, true);
        if (rc)
            pl_diagnostic(p, &in);
        else {
            rc = run(p, ALL_ANSWERS, true);
            if (p->error)
                pl_diagnostic(p, NULL);
        }
    }
    for (PlInit *i = p->inits; !rc && !p->halt && i; i = i->later)
        if (!strcmp(i->when, "program"))
            rc = startup_goal(p, i->goal, i);
    if (!rc && !p->halt && p->main_goal) {
        const PlInit *main = p->inits;
        while (main && main->goal != p->main_goal)
            main = main->later;
        rc = startup_goal(p, p->main_goal, main);
        loaded = 0;
    }
    Term *goal = rc || p->halt ? NULL : pl_toplevel_goal(p);
    if (goal) {
        rc = startup_goal(p, goal, NULL);
        if (rc && !p->halt)
            rc = 1;
    } else if (!rc && !p->halt && p->prompts) {
        if (pl_swi(p) && p->library_root)
            rc = library_goal(p, "system", atom(p, "$repl"));
        else
            rc = repl(p);
    } else if (!rc && !p->halt)
        rc = loaded;
    return pl_swi(p) ? end_program(p, rc) : rc;
}
int cetta_prolog_cli(int argc, char *const *argv, int first, const char *file, const char *source,
                     const char *query, int interactive, int64_t budget, CettaProfileId profile) {
    Pl *p = cetta_prolog_new(stdin, stdout, stderr, profile);
    if (!p)
        return 2;
    CettaTermDomainScope scope = {0};
    if (!cetta_term_domain_enter(p->domain, &scope)) {
        cetta_prolog_free(p);
        return 2;
    }
    p->budget = budget;
    /* Nobody else reads the input of this process. */
    p->user[PL_USER_INPUT]->input.direct = true;
    p->exclusive_writer = true;
    if (pl_swi(p) && !cetta_parallel_worker_active()) {
        p->threading = PL_THREAD_ENABLED;
        p->gc_thread = true;
    }
    pl_set_buffering(p->user[PL_USER_OUTPUT]);
    p->argc = argc;
    p->argv = argv;
    p->first_arg = first;
    p->prompts = interactive;
    PlGuard guard;
    pl_enter(p, &guard);
    int rc;
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_diagnostic(p, NULL);
        rc = 2;
    } else {
        if (pl_swi(p))
            pl_cli_signals(p);
        rc = run_program(p, file, source, query);
    }
    pl_leave(&guard);
    cetta_term_domain_leave(&scope);
    cetta_prolog_free(p);
    return rc;
}
