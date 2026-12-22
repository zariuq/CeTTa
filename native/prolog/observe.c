/* Test-build observation of the representation that executes each goal.
 * Only builds that define CETTA_PROLOG_OBSERVE compile this file. */
#define _POSIX_C_SOURCE 200809L
#include "activation.h"
#include "observe.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *const kind_names[PL_ENTRY_KINDS] = {
    "load", "query", "structured", "directive", "initializer", "main", "provider"};
static const char *const seen_names[PL_SEEN_COUNT] = {
    "attempt",         "admitted",        "entered",        "declined",
    "cell_begin",      "transfer",        "readout",        "shared_clause",
    "cell_head",       "shared_unify",    "cell_unify",     "shared_rollback",
    "cell_rollback",   "shared_collect",  "cell_collect",   "shared_step",
    "cell_step",       "control_step",    "first_commit",   "nested_shared",
    "nested_cell",     "compiled"};
static const char *const decline_names[PL_DECLINE_COUNT] = {
    "domain", "unknown", "control", "representation", "mutable", "age"};
static const char *const transfer_names[PL_TRANSFER_COUNT] = {
    "unsupported", "pressure", "unresolved", "suffix", "spelling", "undefined", "mutable"};

typedef struct {
    char key[112];
    uint64_t count;
} Tally;
typedef struct {
    Tally *items;
    size_t len, cap;
} Tallies;

struct PlObserver {
    unsigned id;
    bool open, loading, mismatch;
    PlEntryKind kind;
    char goal[128];
    uint64_t seen[PL_SEEN_COUNT], decline[PL_DECLINE_COUNT], transfer[PL_TRANSFER_COUNT];
    uint64_t load[PL_SEEN_COUNT];
    uint64_t foreign_mark, load_foreign_mark;
    char first_transfer[160];
    char witness[512];
    unsigned witnesses;
    /* Variables in the activation inventory when the goal starts. */
    size_t inventory;
    Tallies moved, calls, mutable_sites;
};
typedef struct PlObserver Observer;

static unsigned sessions;
static uint64_t foreign_calls;
static FILE *sink;
static bool sink_checked;

static FILE *output(void) {
    if (!sink_checked) {
        sink_checked = true;
        const char *path = getenv("CETTA_PROLOG_OBSERVE");
        if (path && *path)
            sink = fopen(path, "a");
    }
    return sink;
}

static Observer *observer(Pl *p) {
    if (!p)
        return NULL;
    if (!p->observer) {
        p->observer = calloc(1, sizeof(Observer));
        if (!p->observer)
            abort();
        p->observer->id = ++sessions;
    }
    return p->observer;
}

static void tally(Tallies *t, const char *key) {
    for (size_t i = 0; i < t->len; i++)
        if (!strcmp(t->items[i].key, key)) {
            t->items[i].count++;
            return;
        }
    if (t->len == t->cap) {
        t->cap = t->cap ? 2 * t->cap : 32;
        t->items = realloc(t->items, t->cap * sizeof(*t->items));
        if (!t->items)
            abort();
    }
    Tally *n = &t->items[t->len++];
    snprintf(n->key, sizeof(n->key), "%s", key);
    n->count = 1;
}

static void put_string(FILE *f, const char *s) {
    fputc('"', f);
    for (; *s; s++) {
        unsigned char c = (unsigned char)*s;
        if (c == '"' || c == '\\')
            fprintf(f, "\\%c", c);
        else if (c < 0x20)
            fprintf(f, "\\u%04x", c);
        else
            fputc(c, f);
    }
    fputc('"', f);
}
static void put_counts(FILE *f, const char *label, const uint64_t *v, const char *const *names,
                       size_t n) {
    fprintf(f, ",\"%s\":{", label);
    for (size_t i = 0; i < n; i++)
        fprintf(f, "%s\"%s\":%" PRIu64, i ? "," : "", names[i], v[i]);
    fputc('}', f);
}
static void put_tallies(FILE *f, const char *label, const Tallies *t) {
    fprintf(f, ",\"%s\":{", label);
    for (size_t i = 0; i < t->len; i++) {
        if (i)
            fputc(',', f);
        put_string(f, t->items[i].key);
        fprintf(f, ":%" PRIu64, t->items[i].count);
    }
    fputc('}', f);
}

static void indicator(char *buf, size_t size, Term *t) {
    if (!t) {
        snprintf(buf, size, "<none>");
        return;
    }
    t = deref(t);
    if (pl_tag(t) == VARIABLE)
        snprintf(buf, size, "<variable>");
    else if (pl_tag(t) != FUNCTOR)
        snprintf(buf, size, "<not callable>");
    else
        snprintf(buf, size, "%s/%u", pl_name(t), pl_arity(t));
}
static void atom_indicator(char *buf, size_t size, const Atom *a) {
    if (!a)
        snprintf(buf, size, "<none>");
    else if (a->kind == ATOM_VAR)
        snprintf(buf, size, "<variable>");
    else if (a->kind == ATOM_SYMBOL)
        snprintf(buf, size, "%.*s/0", (int)symbol_len(g_symbols, atom_symbol_current_id(a)),
                 symbol_bytes(g_symbols, atom_symbol_current_id(a)));
    else if (a->kind == ATOM_EXPR && a->expr.len && a->expr.elems[0]->kind == ATOM_SYMBOL)
        snprintf(buf, size, "%.*s/%u", (int)symbol_len(g_symbols, atom_symbol_current_id(a->expr.elems[0])),
                 symbol_bytes(g_symbols, atom_symbol_current_id(a->expr.elems[0])), (unsigned)a->expr.len - 1);
    else
        snprintf(buf, size, "<not callable>");
}

static void flush_goal(Observer *o) {
    FILE *f = output();
    if (f) {
        fprintf(f, "{\"session\":%u,\"kind\":", o->id);
        put_string(f, kind_names[o->kind]);
        fputs(",\"goal\":", f);
        put_string(f, o->goal);
        put_counts(f, "seen", o->seen, seen_names, PL_SEEN_COUNT);
        put_counts(f, "declined", o->decline, decline_names, PL_DECLINE_COUNT);
        put_counts(f, "transfers", o->transfer, transfer_names, PL_TRANSFER_COUNT);
        fputs(",\"first_transfer\":", f);
        put_string(f, o->first_transfer);
        put_tallies(f, "moved", &o->moved);
        fputs(",\"witness\":", f);
        put_string(f, o->witness);
        fprintf(f, ",\"witnesses\":%u,\"reason_mismatch\":%s,\"inventory\":%zu", o->witnesses,
                o->mismatch ? "true" : "false", o->inventory);
        put_tallies(f, "mutable_sites", &o->mutable_sites);
        put_tallies(f, "calls", &o->calls);
        fprintf(f, ",\"foreign\":%" PRIu64 "}\n", foreign_calls - o->foreign_mark);
        fflush(f);
    }
    o->open = false;
}
static void reset_goal(Observer *o) {
    memset(o->seen, 0, sizeof(o->seen));
    memset(o->decline, 0, sizeof(o->decline));
    memset(o->transfer, 0, sizeof(o->transfer));
    o->first_transfer[0] = o->witness[0] = 0;
    o->witnesses = 0;
    o->inventory = 0;
    o->mismatch = false;
    o->moved.len = o->calls.len = o->mutable_sites.len = 0;
    o->foreign_mark = foreign_calls;
}
static bool load_pending(const Observer *o) {
    for (size_t i = 0; i < PL_SEEN_COUNT; i++)
        if (o->load[i])
            return true;
    return false;
}
static void flush_load(Observer *o) {
    FILE *f = output();
    if (f && load_pending(o)) {
        fprintf(f, "{\"session\":%u,\"kind\":\"load\"", o->id);
        put_counts(f, "seen", o->load, seen_names, PL_SEEN_COUNT);
        fprintf(f, ",\"foreign\":%" PRIu64 "}\n", foreign_calls - o->load_foreign_mark);
        fflush(f);
    }
    memset(o->load, 0, sizeof(o->load));
    o->load_foreign_mark = foreign_calls;
}

static void begin(Pl *p, PlEntryKind kind, const char *goal) {
    Observer *o = observer(p);
    if (o->open)
        flush_goal(o);
    reset_goal(o);
    o->open = true;
    o->kind = kind;
    snprintf(o->goal, sizeof(o->goal), "%s", goal);
}
void pl_observe_begin(Pl *p, PlEntryKind kind, Term *goal) {
    char text[128];
    indicator(text, sizeof(text), goal);
    begin(p, kind, text);
}
void pl_observe_begin_atom(Pl *p, PlEntryKind kind, const Atom *goal) {
    char text[128];
    atom_indicator(text, sizeof(text), goal);
    begin(p, kind, text);
}
void pl_observe_end(Pl *p) {
    Observer *o = observer(p);
    if (o && o->open)
        flush_goal(o);
}
void pl_observe_load(Pl *p, bool start) {
    Observer *o = observer(p);
    if (start) {
        flush_load(o);
        o->loading = true;
    } else {
        flush_load(o);
        o->loading = false;
    }
}
void pl_observe_count(Pl *p, PlSeen seen) {
    Observer *o = observer(p);
    if (!o)
        return;
    if (o->open)
        o->seen[seen]++;
    else
        o->load[seen]++;
    if (seen == PL_SEEN_ADMITTED || seen == PL_SEEN_CELL_BEGIN)
        o->inventory = p->run.vars.len;
}
void pl_observe_free(Pl *p) {
    Observer *o = p ? p->observer : NULL;
    if (!o)
        return;
    if (o->open)
        flush_goal(o);
    flush_load(o);
    free(o->moved.items);
    free(o->calls.items);
    free(o->mutable_sites.items);
    free(o);
    p->observer = NULL;
}

void pl_observe_transfer(Pl *p, PlTransfer why, Goal *g) {
    Observer *o = observer(p);
    char text[128];
    if (!g)
        snprintf(text, sizeof(text), "<entry>");
    else if (g->compiled.code)
        indicator(text, sizeof(text), g->compiled.code->term);
    else
        atom_indicator(text, sizeof(text), g->compiled.syntax);
    pl_observe_count(p, PL_SEEN_TRANSFER);
    if (!o->open)
        return;
    o->transfer[why]++;
    char key[160];
    snprintf(key, sizeof(key), "%s %s", transfer_names[why], text);
    tally(&o->moved, key);
    if (!o->first_transfer[0])
        snprintf(o->first_transfer, sizeof(o->first_transfer), "%s", key);
}
void pl_observe_call(Pl *p, const char *name, unsigned arity) {
    Observer *o = observer(p);
    if (!o || !o->open)
        return;
    char key[128];
    snprintf(key, sizeof(key), "%s/%u", name, arity);
    tally(&o->calls, key);
}

/* Each reason that the SWI profile's admission finds for a goal, from
 * the admission's own walk, with the first reason's rule path. */
static void note(void *context, const char *kind, Name name, unsigned arity, Pred *const *path,
                 unsigned depth) {
    Observer *o = context;
    char site[112];
    snprintf(site, sizeof(site), "%s %s/%u", kind, name, arity);
    tally(&o->mutable_sites, site);
    if (o->witnesses++)
        return;
    size_t used = (size_t)snprintf(o->witness, sizeof(o->witness), "%s", site);
    for (unsigned i = 0; i < depth && used < sizeof(o->witness); i++)
        used += (size_t)snprintf(o->witness + used, sizeof(o->witness) - used, "%s%s/%u",
                                 i ? " > " : " via ", path[i]->name, path[i]->arity);
}
/* The reported reasons come from the admission's own walk in its
 * reporting mode, which visits every branch where the deciding mode stops
 * at the first reason. reason_mismatch records that the two modes
 * disagree: reasons for an admitted goal, or none for a declined one.
 * The representation checks see only the decision, so this is the check
 * that the reported reasons explain it. */
void pl_observe_mutable(Pl *p, Term *goal, bool verdict) {
    Observer *o = observer(p);
    if (!o || !o->open)
        return;
    unsigned before = o->witnesses;
    bool found = pl_mutable_reasons(p, goal, note, o);
    if (!verdict) {
        /* An admitted goal must have no reason at all. */
        o->witnesses = before;
        o->mutable_sites.len = 0;
        o->witness[0] = 0;
    }
    if (found != verdict)
        o->mismatch = true;
}

void pl_observe_decline(Pl *p, PlDecline why, Term *goal) {
    (void)goal;
    Observer *o = observer(p);
    pl_observe_count(p, PL_SEEN_DECLINED);
    if (o && o->open)
        o->decline[why]++;
}

void pl_observe_step(Pl *p, Goal *g) {
    PlSeen kind = PL_SEEN_CONTROL_STEP;
    if (g->term)
        kind = PL_SEEN_CELL_STEP;
    else
        switch (g->op) {
        case MATCH_ATOMS:
        case INSPECT_ATOMS:
        case BUILD_OUTPUT:
        case NEXT_ROW:
        case NEXT_SLICE:
        case NEXT_SPLIT: kind = PL_SEEN_SHARED_STEP; break;
        case META:
        case NEGATE: kind = PL_SEEN_SHARED_STEP; break;
        case BOTH:
        case EITHER:
        case IF:
        case SOFT_IF:
        case ARITHMETIC:
        case UNIFY:
        case CHECK_UNIFY:
        case REFUTE_UNIFY:
        case IDENTICAL:
        case DISTINCT:
        case COPY_TERM:
        case CATCH_GOAL:
        case THROW_GOAL:
            kind = !g->compiled.code || g->compiled.frame ? PL_SEEN_SHARED_STEP : PL_SEEN_CELL_STEP;
            break;
        default: break;
        }
    pl_observe_count(p, kind);
}

#if CETTA_BUILD_WITH_LIB_PROLOG
#include <SWI-Prolog.h>
/* The optional foreign interface is linked in this configuration. Native
 * Prolog never calls it; these wrappers make any such call countable. */
qid_t __real_PL_open_query(module_t, int, predicate_t, term_t);
bool __real_PL_call_predicate(module_t, int, predicate_t, term_t);
bool __real_PL_call(term_t, module_t);
qid_t __wrap_PL_open_query(module_t m, int flags, predicate_t pred, term_t args) {
    ++foreign_calls;
    return __real_PL_open_query(m, flags, pred, args);
}
bool __wrap_PL_call_predicate(module_t m, int flags, predicate_t pred, term_t args) {
    ++foreign_calls;
    return __real_PL_call_predicate(m, flags, pred, args);
}
bool __wrap_PL_call(term_t t, module_t m) {
    ++foreign_calls;
    return __real_PL_call(t, m);
}
#endif
