/* Constants without a syntax of their own. SWI-Prolog calls them blobs. Most stand for
 * something that the engine keeps, such as a stream. A library that keeps something in
 * its own clauses, such as a trie, gives out the handles that are made here. */
#include "activation.h"
#include <inttypes.h>
#include <stdio.h>

/* What a handle is one of. Three families are tries to a program: those of the library,
 * the tables, and the index of all tables. A node is an entry of a table. */
enum { LOCALE, TRIE, TABLE, TABLE_INDEX, NODE, FAMILIES };
static const struct {
    Name name, type;
} families[FAMILIES] = {[LOCALE] = {"locale", "locale"},
                        [TRIE] = {"trie", "trie"},
                        [TABLE] = {"table", "trie"},
                        [TABLE_INDEX] = {"table_index", "trie"},
                        [NODE] = {"node", "node"}};

/* The number tells it from the others of its family. A library that wants to know when
 * nothing refers to a handle any more has it in the register, which holds it once. */
typedef struct Handle {
    PlOpaque is;
    unsigned family;
    struct Handle *next, **previous;
} Handle;
struct PlHandles {
    Handle *first, *lost;
    uint64_t last;
};

static size_t display(const void *x, char *out, size_t cap) {
    const Handle *h = x;
    return (size_t)snprintf(out, cap, "<%s>(0x%" PRIx64 ")", families[h->family].type,
                            h->is.id * FAMILIES + h->family);
}
static Atom *inspect(const void *x, Arena *a) {
    (void)x;
    return atom_symbol(a, "PrologHandle");
}
static size_t bytes(const void *x) {
    (void)x;
    return sizeof(Handle);
}
static int order(const void *x, const void *y) {
    unsigned a = ((const Handle *)x)->family, b = ((const Handle *)y)->family;
    return a != b ? (a > b) - (a < b) : pl_opaque_order(x, y);
}
static bool equal(const void *x, const void *y) {
    return !order(x, y);
}
static uint64_t hash(const void *x) {
    return pl_opaque_hash(x) + ((const Handle *)x)->family * UINT64_C(0xbf58476d1ce4e5b9);
}
static const CettaStructuralClass handle_type = {
    "PrologHandle", pl_opaque_retain, pl_opaque_release, equal, order, hash, display, inspect, bytes
};

static Atom *handle_atom(Pl *p, unsigned family, uint64_t number) {
    Atom *a = pl_opaque_atom(p, &p->run.scan->terms, &handle_type, sizeof(Handle), number);
    ((Handle *)a->ground.ptr)->family = family;
    return a;
}
bool pl_is_library_handle(const Atom *a) {
    return atom_is_structural(a) && cetta_structural_class(a->ground.ptr) == &handle_type;
}
static Handle *handle_of(Pl *p, const Atom *v) {
    Handle *h = pl_is_library_handle(v) ? v->ground.ptr : NULL;
    return h && h->is.space == pl_space_identity(p) ? h : NULL;
}
static unsigned family_named(Pl *p, Atom *x) {
    const Atom *v = pl_value(p, x);
    unsigned k = 0;
    while (k < FAMILIES && !pl_has(v, families[k].name, 0))
        ++k;
    return k;
}
Atom *pl_table_atom(Pl *p, uint64_t id) {
    return handle_atom(p, TABLE, id);
}
Atom *pl_locale_handle(Pl *p, uint64_t number) {
    return handle_atom(p, LOCALE, number);
}
bool pl_locale_number(Pl *p, const Atom *v, uint64_t *number) {
    const Handle *h = handle_of(p, v);
    *number = h ? h->is.id : 0;
    return h && h->family == LOCALE;
}

/* '$handle'(?Handle, ?Family, ?Number) */
static bool handle(Pl *p, const PlCall *call) {
    const Atom *x = pl_value(p, call->args[0]);
    if (x->kind != ATOM_VAR) {
        const Handle *h = handle_of(p, x);
        return h && meet(p, call->args[1], pl_symbol_atom(p, families[h->family].name)) &&
               meet(p, call->args[2], pl_integer_atom(p, (int64_t)h->is.id));
    }
    unsigned family = family_named(p, call->args[1]);
    const Atom *number = pl_value(p, call->args[2]);
    return family < FAMILIES && pl_is_int64(number) && number->ground.ival >= 0 &&
           meet(p, call->args[0], handle_atom(p, family, (uint64_t)number->ground.ival));
}

static void enter(Handle **list, Handle *h) {
    h->next = *list;
    h->previous = list;
    if (h->next)
        h->next->previous = &h->next;
    *list = h;
}
static void leave(Handle *h) {
    *h->previous = h->next;
    if (h->next)
        h->next->previous = h->previous;
    h->next = NULL;
    h->previous = NULL;
}
/* '$new_handle'(+Family, -Handle, -Number): one in the register */
static bool new_handle(Pl *p, const PlCall *call) {
    unsigned family = family_named(p, call->args[0]);
    pl_resource_creation(p, PL_TRIE_BLOB);
    if (!p->handles && !(p->handles = calloc(1, sizeof(*p->handles))))
        pl_exhausted();
    if (family == FAMILIES || p->handles->last == INT64_MAX)
        return false;
    Atom *a = handle_atom(p, family, ++p->handles->last);
    pl_opaque_retain(a->ground.ptr);
    enter(&p->handles->first, a->ground.ptr);
    return meet(p, call->args[1], a) &&
           meet(p, call->args[2], pl_integer_atom(p, (int64_t)p->handles->last));
}
/* '$forget_handle'(+Handle): what it stood for is gone. */
static bool forget_handle(Pl *p, const PlCall *call) {
    Handle *h = handle_of(p, pl_value(p, call->args[0]));
    if (h && h->previous) {
        leave(h);
        pl_opaque_release(h);
    }
    return h;
}
/* '$handles'(+Family, -Handles) are those in the register. '$lost_handles'(+Family,
 * -Numbers) are those that nothing else held. They are told of once. */
static bool handles(Pl *p, const PlCall *call) {
    bool lost = call->signature->variant;
    unsigned family = family_named(p, call->args[0]);
    Atom **found = NULL;
    size_t n = 0, room = 0;
    Handle *h = !p->handles ? NULL : lost ? p->handles->lost : p->handles->first;
    for (Handle *next; h; h = next) {
        next = h->next;
        if (h->family != family)
            continue;
        Atom *item = lost ? pl_integer_atom(p, (int64_t)h->is.id)
                          : pl_require_atom(atom_structural(&p->run.scan->terms, h));
        PUSH_TEMP(found, n, room, item);
        if (lost) {
            leave(h);
            pl_opaque_release(h);
        }
    }
    Atom *list = pl_atom_list(p, found, n, NULL);
    pl_drop(found);
    return meet(p, call->args[1], list);
}
void pl_collect_handles(Pl *p) {
    for (Handle *h = p->handles ? p->handles->first : NULL, *next; h; h = next) {
        next = h->next;
        if (atomic_load_explicit(&h->is.holds, memory_order_acquire) == 1) {
            leave(h);
            enter(&p->handles->lost, h);
        } else
            ++p->resource_credit;
    }
}
void pl_free_handles(Pl *p) {
    Handle **lists[] = {p->handles ? &p->handles->first : NULL, p->handles ? &p->handles->lost : NULL};
    for (unsigned i = 0; i < 2; ++i)
        while (lists[i] && *lists[i]) {
            Handle *h = *lists[i];
            leave(h);
            pl_opaque_release(h);
        }
    free(p->handles);
    p->handles = NULL;
}

/* ----- Types of blobs ----- */

static const Name types[PL_BLOB_TYPES] = {
    [PL_CLAUSE_BLOB] = "clause", [PL_RECORD_BLOB] = "record", [PL_VIEW_BLOB] = "db_snapshot",
    [PL_THREAD_BLOB] = "thread", [PL_LOCALE_BLOB] = "locale", [PL_TRIE_BLOB] = "trie",
    [PL_QUEUE_BLOB] = "message_queue", [PL_MUTEX_BLOB] = "mutex", [PL_STREAM_BLOB] = "stream",
    [PL_CLOSURE_BLOB] = "closure", [PL_RESERVED_BLOB] = "reserved_symbol", [PL_TEXT_BLOB] = "text"
};
/* The flag agc_margin at 0 means that nothing is swept. No margin of a type changes that. */
void pl_count_blob(Pl *p, PlBlobType type, size_t units) {
    size_t margin = p->agc_margin ? p->blobs[type].margin : 0;
    if (margin && (p->blobs[type].made += units) >= margin) {
        p->blobs[type].made = 0;
        pl_ask_sweep(p);
    }
}
/* '$blob_types'(-Types) */
static bool blob_types(Pl *p, const PlCall *call) {
    Atom *names[PL_BLOB_TYPES];
    for (unsigned k = 0; k < PL_BLOB_TYPES; ++k)
        names[k] = pl_symbol_atom(p, types[k]);
    return meet(p, call->args[0], pl_atom_list(p, names, PL_BLOB_TYPES, NULL));
}
/* '$blob_margin'(+Type, -Old, +New) */
static bool blob_margin(Pl *p, const PlCall *call) {
    const Atom *type = pl_value(p, call->args[0]);
    unsigned k = 0;
    while (k < PL_BLOB_TYPES && !pl_has(type, types[k], 0))
        ++k;
    if (k == PL_BLOB_TYPES)
        return pl_atom_existence(p, "blob_type", call->args[0]);
    if (!meet(p, call->args[1], pl_size_atom(p, p->blobs[k].margin)))
        return false;
    return pl_size_argument(p, call->args[2], &p->blobs[k].margin);
}

const PlSignature pl_handle_operations[] = {
    {"$blob_types", 1, PL_COMMAND, .holds = blob_types},
    {"$blob_margin", 3, PL_COMMAND, .holds = blob_margin},
    {"$handle", 3, PL_COMMAND, .holds = handle},
    {"$new_handle", 3, PL_COMMAND, .holds = new_handle},
    {"$forget_handle", 1, PL_COMMAND, .holds = forget_handle},
    {"$handles", 2, PL_COMMAND, .holds = handles},
    {"$lost_handles", 2, PL_COMMAND, .holds = handles, .variant = 1},
    {0}};
