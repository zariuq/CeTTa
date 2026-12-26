/* The texts that a session has read: into which modules each was loaded and who
 * asked for that, what it includes, and which goals it has for later. */
#define _POSIX_C_SOURCE 200809L
#include "sources.h"
#include <sys/stat.h>

PlSource *pl_new_source(Pl *p) {
    PlSource *s = pl_raw(&p->db, sizeof(*s));
    *s = (PlSource){.next = p->files};
    return p->files = s;
}
PlSource *pl_source_named(const Pl *p, Name origin) {
    PlSource *s = p->files;
    while (s && s->origin != origin)
        s = s->next;
    return s;
}
PlSource *pl_source_of(const Pl *p, FILE *file) {
    struct stat now;
    if (fstat(fileno(file), &now))
        return NULL;
    PlSource *s = p->files;
    while (s && (s->device != now.st_dev || s->inode != now.st_ino))
        s = s->next;
    return s;
}
bool pl_source_changed(const PlSource *s, FILE *file) {
    struct stat now;
    return fstat(fileno(file), &now) || now.st_mtim.tv_sec != s->changed.tv_sec ||
           now.st_mtim.tv_nsec != s->changed.tv_nsec;
}
void pl_free_sources(Pl *p) {
    for (PlSource *s = p->files; s; s = s->next) {
        free(s->contexts);
        free(s->inclusions);
    }
}
static void forget_inits(Pl *p, Name unit) {
    for (PlInit **at = &p->inits, *last = NULL;; at = &last->later) {
        while (*at && (*at)->unit == unit)
            *at = (*at)->later;
        if (!*at) {
            p->last_init = last;
            return;
        }
        last = *at;
    }
}
/* S is read, from FILE or else from a stream, for itself or as a part of the
 * text that includes it. */
void pl_source_begins(Pl *p, PlSource *s, FILE *file, Name origin, bool included) {
    struct stat now;
    s->changed = (struct timespec){0};
    if (file && !fstat(fileno(file), &now)) {
        s->device = now.st_dev;
        s->inode = now.st_ino;
        s->changed = now.st_mtim;
    }
    s->origin = origin;
    s->partial = s->unloaded = false;
    s->inclusion_count = 0;
    if (included)
        return;
    clock_gettime(CLOCK_REALTIME, &s->loaded);
    ++s->loads;
    s->loading = true;
    s->derived = NULL;
    if (origin)
        forget_inits(p, origin);
}
void pl_source_includes(Pl *p, PlSource *s, const PlSource *part, unsigned line) {
    PUSH(s->inclusions, s->inclusion_count, s->inclusion_room,
         ((PlInclusion){part->origin, part->changed, line}));
}
/* A load takes the place of an earlier one that was asked for at the same place. */
void pl_loaded_into(Pl *p, PlSource *s, Name into, Name text, unsigned line, Term *options) {
    PlContext now = {into, text, line, NULL};
    size_t i = 0;
    while (i < s->context_count &&
           (s->contexts[i].into != into || s->contexts[i].text != text ||
            s->contexts[i].line != line))
        ++i;
    Atom *given = pl_capture_term(p, options, p->heap);
    if (i < s->context_count) {
        now.options = s->contexts[i].options;
        memmove(s->contexts + i, s->contexts + i + 1,
                (--s->context_count - i) * sizeof(*s->contexts));
    }
    if ((!now.options || !atom_eq(now.options, given)) &&
        !(now.options = atom_deep_copy(&p->db, given)))
        pl_exhausted();
    PUSH(s->contexts, s->context_count, s->context_room, now);
    PlListWalk walk = pl_walk_list(now.options);
    Atom *option;
    Name name;
    struct stat old;
    for (Atom *v; (v = pl_next_option(p, &walk, &option, &name));) {
        Name file = !strcmp(name, "derived_from") ? pl_system_text(p, v, 0, NULL) : NULL;
        if (file && (file = pl_absolute_path(p, NULL, file)) && !stat(file, &old)) {
            s->derived = intern(p, file);
            s->derived_changed = old.st_mtim;
        }
    }
    p->error = NULL;
}
PlInit *pl_new_init(Pl *p, Name module, Term *goal, Name when) {
    PlInit *init = pl_raw(&p->db, sizeof(*init));
    *init = (PlInit){.goal = pl_copy(p, &p->db, goal, false),
                     .when = when,
                     .module = module,
                     .text = p->source_origin,
                     .unit = p->source_unit,
                     .line = p->source_line};
    if (p->last_init)
        p->last_init->later = init;
    else
        p->inits = init;
    return p->last_init = init;
}

/* A line of a text, or user. */
static Atom *place(Pl *p, Name text, unsigned line) {
    return text ? pl_term(p, ":", pl_symbol_atom(p, text), pl_integer_atom(p, line))
                : pl_symbol_atom(p, "user");
}
static Atom *facts(Pl *p, const PlSource *s) {
    Atom **items = NULL;
    size_t n = 0, room = 0;
    PUSH_TEMP(items, n, room, pl_term(p, "modified", pl_time_atom(p, s->changed)));
    if (s->loads) {
        PUSH_TEMP(items, n, room, pl_term(p, "loaded", pl_time_atom(p, s->loaded)));
        PUSH_TEMP(items, n, room, pl_term(p, "load_count", pl_integer_atom(p, s->loads)));
    } else
        PUSH_TEMP(items, n, room, pl_symbol_atom(p, "included"));
    if (s->loading && s->loads > 1)
        PUSH_TEMP(items, n, room, pl_symbol_atom(p, "reloading"));
    if (s->module)
        PUSH_TEMP(items, n, room, pl_term(p, "module", pl_symbol_atom(p, s->module)));
    if (s->derived)
        PUSH_TEMP(items, n, room, pl_term(p, "derived_from", pl_symbol_atom(p, s->derived),
                                          pl_time_atom(p, s->derived_changed)));
    for (size_t i = 0; i < s->context_count; ++i) {
        const PlContext *c = &s->contexts[i];
        PUSH_TEMP(items, n, room, pl_term(p, "context", pl_module_atom(p, c->into),
                                          place(p, c->text, c->line), pl_own_image(p, c->options)));
    }
    for (size_t i = 0; i < s->inclusion_count; ++i) {
        const PlInclusion *part = &s->inclusions[i];
        PUSH_TEMP(items, n, room, pl_term(p, "includes", pl_symbol_atom(p, part->text),
                                          pl_time_atom(p, part->changed),
                                          pl_integer_atom(p, part->line)));
    }
    Atom *list = pl_atom_list(p, items, n, NULL);
    pl_drop(items);
    return list;
}
/* The libraries that define built-ins are no texts of the program. */
static bool is_shown(const Pl *p, const PlSource *s) {
    size_t root = p->library_root ? strlen(p->library_root) : 0;
    return s->origin && !s->unloaded &&
           !(root && !strncmp(s->origin, p->library_root, root) &&
             !strncmp(s->origin + root, "system/", 7));
}
/* '$source_file'(?File, -Facts), in the order in which the texts came first */
static bool source_file(Pl *p, const PlCall *call) {
    const Atom *file = pl_value(p, call->args[0]);
    const PlSource **all = NULL;
    size_t n = 0, room = 0;
    for (const PlSource *s = p->files; s; s = s->next)
        if (is_shown(p, s) && (file->kind == ATOM_VAR || pl_has(file, s->origin, 0)))
            PUSH_TEMP(all, n, room, s);
    PlAnswers found = {0};
    while (n--)
        pl_answer(p, call, &found, pl_symbol_atom(p, all[n]->origin), facts(p, all[n]), NULL);
    pl_drop(all);
    return pl_answers(p, call, &found);
}
/* '$source_clauses'(+File, -N): how many clauses are left of a text and of what
 * it includes. */
static bool source_clauses(Pl *p, const PlCall *call) {
    const Atom *file = pl_value(p, call->args[0]);
    int64_t n = 0;
    for (const Pred *pred = p->predicates.first; pred; pred = pred->later)
        for (const Link *link = pred->all.first; link; link = link->next) {
            const Clause *c = link->clause;
            n += c->died == UINT64_MAX && c->source &&
                 (pl_has(file, c->source->unit, 0) || pl_has(file, c->source->file, 0));
        }
    return meet(p, call->args[1], pl_integer_atom(p, n));
}
/* What the text has defined is taken away. The modules that imported it keep their
 * imports: it can be loaded again. */
void pl_unload_source(Pl *p, PlSource *s) {
    pl_unload_clauses(p, s->origin);
    pl_forget_declared(p, s->origin);
    if (s->module)
        pl_module_unloaded(p, s->module);
    forget_inits(p, s->origin);
    s->module = NULL;
    s->context_count = s->inclusion_count = 0;
    s->partial = s->unloaded = true;
}
/* '$unload_file'(+File) */
static bool unload_file(Pl *p, const PlCall *call) {
    const Atom *file = pl_value(p, call->args[0]);
    PlSource *s = p->files;
    while (s && !(s->loads && is_shown(p, s) && pl_has(file, s->origin, 0)))
        s = s->next;
    if (s)
        pl_unload_source(p, s);
    return true;
}
/* '$init_goals'(-Goals): init(When, Module:Goal, Where) for each of them, also for
 * those that have run. */
static bool init_goals(Pl *p, const PlCall *call) {
    Atom **items = NULL;
    size_t n = 0, room = 0;
    for (const PlInit *i = p->inits; i; i = i->later) {
        Atom *goal = pl_capture_term(p, i->goal, &p->run.scan->terms);
        if (!pl_has(goal, ":", 2))
            goal = pl_term(p, ":", pl_module_atom(p, i->module), goal);
        PUSH_TEMP(items, n, room, pl_term(p, "init", pl_symbol_atom(p, i->when), goal,
                                          place(p, i->text, i->line)));
    }
    Atom *list = pl_atom_list(p, items, n, NULL);
    pl_drop(items);
    return meet(p, call->args[0], list);
}
/* '$style'(-Old, +New): what a text is warned of, as the sum of its bits. */
static bool style(Pl *p, const PlCall *call) {
    int64_t bits;
    if (!meet(p, call->args[0], pl_integer_atom(p, p->style)) ||
        !pl_int_argument(p, call->args[1], &bits))
        return false;
    p->style = (int)bits;
    return true;
}
const PlSignature pl_source_operations[] = {
    {"$source_file", 2, PL_ANSWERS, .holds = source_file},
    {"$source_clauses", 2, PL_COMMAND, .holds = source_clauses},
    {"$unload_file", 1, PL_PAUSES, .holds = unload_file},
    {"$init_goals", 1, PL_COMMAND, .holds = init_goals},
    {"$style", 2, PL_COMMAND, .holds = style},
    {0}};
