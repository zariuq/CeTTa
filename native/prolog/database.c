#include "internal.h"
#include "u64_index.h"
#include "term_parts.h"
#include <assert.h>

/* Internal names already belong to the session symbol table. */
static size_t place(Name module, Name name, unsigned arity, size_t room) {
    uint64_t key = (((uintptr_t)module >> 3) * UINT64_C(0xc2b2ae3d27d4eb4f) ^
                    ((uintptr_t)name >> 3) ^ (uint64_t)arity << 48) * UINT64_C(0x9e3779b97f4a7c15);
    return (key >> 32) & (room - 1);
}
/* Twice as many places. If memory for them is refused, the old ones hold more. */
static void widen(Pl *p) {
    size_t room = p->predicates.room ? 2 * p->predicates.room : 1024;
    Pred **table = calloc(room, sizeof(*table));
    if (!table) {
        if (!p->predicates.room)
            pl_exhausted();
        return;
    }
    for (Pred *pred = p->predicates.first; pred; pred = pred->later) {
        Pred **at = &table[place(pred->module, pred->name, pred->arity, room)];
        pred->next = *at;
        *at = pred;
    }
    free(p->predicates.table);
    p->predicates.table = table;
    p->predicates.room = room;
}
static Pred *declaration(Pl *p, Name module, Name name, unsigned arity, bool create) {
    size_t room = p->predicates.room;
    Pred *pred = room ? p->predicates.table[place(module, name, arity, room)] : NULL;
    while (pred && (pred->name != name || pred->arity != arity || pred->module != module))
        pred = pred->next;
    if (pred || !create)
        return pred;
    if (p->predicates.count >= room)
        widen(p);
    if (module)
        pl_module(p, module);
    pred = pl_alloc(&p->db, sizeof(*pred));
    pred->name = name;
    pred->module = module;
    pred->protected = pl_protected(p, name, arity);
    pred->arity = arity;
    pred->builtin = pl_signature(p, name, arity);
    if (pred->builtin && pred->builtin->holds) {
        PlModuleUse use = pl_module_use(p, name, arity);
        pred->plain = !use.goals && !use.named;
    }
    Pred **at = &p->predicates.table[place(module, name, arity, p->predicates.room)];
    pred->next = *at;
    *at = pred;
    *(p->predicates.last ? &p->predicates.last->later : &p->predicates.first) = pred;
    p->predicates.last = pred;
    ++p->predicates.count;
    p->user_inherits |= module == p->system;
    return pred;
}

/* The entry that the module itself has. It can be an import. */
Pred *pl_own_pred(Pl *p, Name module, Name name, unsigned arity) {
    return declaration(p, module, name, arity, false);
}
Pred *pl_pred_in(Pl *p, Name module, Name name, unsigned arity, bool create) {
    Pred *entry = declaration(p, module, name, arity, create);
    return create ? entry : pl_effective_pred(entry);
}
Pred *pl_pred(Pl *p, Name name, unsigned arity, bool create) {
    return pl_pred_in(p, NULL, name, arity, create);
}


/* Advance only the entry point for new calls. A suspended cursor owns
 * its link, and can still see clauses retired after its generation. */
void pl_trim_retired(const Pl *p, Chain *rows) {
    /* Even a new call can ask for an older revision while a transaction
     * is open. Leave its posting paths intact until publication. */
    if (p->transactions)
        return;
    while (rows->first && rows->first->clause->died != UINT64_MAX) {
        rows->first = rows->first->next;
        rows->count--;
    }
    if (!rows->first)
        rows->last = NULL;
}

static void link_clause(const Pl *p, Arena *pool, Chain *rows, Clause *cl, bool front) {
    if (front)
        pl_trim_retired(p, rows);
    Link *item = pl_alloc(pool, sizeof(*item));
    item->clause = cl;
    rows->count++;
    if (!rows->first)
        rows->first = rows->last = item;
    else if (front) {
        item->next = rows->first;
        rows->first = item;
    } else {
        rows->last->next = item;
        rows->last = item;
    }
}

/* The index is a candidate filter. The unifier decides equality. Keys for
 * two different positions, or for variables and literals, must be disjoint
 * so that a single clause cannot be returned twice by the merge. */
static inline uint64_t functor_word(Name name, unsigned arity) {
    return (uintptr_t)name + UINT64_C(0xd6e8feb86659fd93) * arity;
}
static inline uint64_t real_word(double f) {
    uint64_t value = 0;
    if (f != 0)
        memcpy(&value, &f, sizeof(value));
    return value;
}
static inline uint64_t posting(unsigned column, uint64_t value) {
    value = (value ^ (value >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    return ((uint64_t)column << 32) | ((uint32_t)(value ^ (value >> 32)) | 1u);
}
static uint64_t key(unsigned column, Term *x) {
    uint64_t tag = (uint64_t)column << 32;
    if (!x || pl_tag(x) == VARIABLE)
        return tag;
    uint64_t value = 0;
    if (pl_callable(x) || pl_tag(x) == PL_NIL)
        value = functor_word(pl_name(x), pl_arity(x));
    else if (pl_tag(x) == INTEGER)
        value = pl_i64(x);
    else if (pl_held_leaf(pl_tag(x)))
        value = atom_hash(pl_leaf_atom(x));
    else
        value = real_word(pl_f64(x));
    return posting(column, value);
}
/* Only a ground posting can justify hashing a caller's entire
 * argument. A list relation with open tails often has none. */
static inline uint64_t column_bit(unsigned column) {
    return UINT64_C(1) << (column % 64u);
}
static size_t hash(uint64_t k, size_t n) {
    /* A concrete posting always has its low bit set. It carries no
     * entropy within a column and would leave half the buckets empty. */
    return (((k >> 32) * 2654435761u) ^ ((uint32_t)k >> 1)) & (n - 1);
}
static Chain *chain(Postings *index, uint64_t k, Arena *insert) {
    if (insert && index->used >= index->capacity) {
        size_t size = index->capacity ? 2 * index->capacity : 16;
        Bucket **b = pl_alloc(insert, size * sizeof(*b));
        for (size_t i = 0; i < index->capacity; i++) {
            for (Bucket *e = index->slots[i], *next; e; e = next) {
                next = e->next;
                size_t j = hash(e->key, size);
                e->next = b[j];
                b[j] = e;
            }
        }
        index->slots = b;
        index->capacity = size;
    }
    if (!index->capacity)
        return NULL;
    size_t i = hash(k, index->capacity);
    for (Bucket *b = index->slots[i]; b; b = b->next)
        if (b->key == k)
            return &b->rows;
    if (!insert)
        return NULL;
    Bucket *b = pl_alloc(insert, sizeof(*b));
    b->key = k;
    b->next = index->slots[i];
    index->slots[i] = b;
    index->used++;
    return &b->rows;
}
/* Principal symbols and closed subtrees leave partially open
 * constructors in one bucket. Choose a separating part of two heads.
 * The path has the usual zero-based ports, excluding the head. */
enum { PL_PART_LIMIT = 32 };
typedef struct PlProjection {
    Postings index;
    CettaPartPath path;
    CettaExprIndex ports[];
} Projection;
const Postings *pl_part_index(const Pred *pred, const CettaExprIndex **ports, size_t *depth) {
    *ports = pred->projection->path.ports;
    *depth = pred->projection->path.length;
    return &pred->projection->index;
}
/* A borrowed part is either a program template or the immutable image
 * of a read. No variable is resolved in the writer's environment. */
typedef struct {
    Term *term;
    const Atom *atom;
} KeyPart;
typedef struct {
    KeyPart name, opposite;
} Occurrence;
typedef struct {
    Occurrence items[PL_PART_LIMIT];
    unsigned count;
} Aliases;
static bool atom_word(Pl *, const Atom *, uint64_t *);
static uint32_t part_label(Pl *p, KeyPart x) {
    if (x.term)
        return (uint32_t)key(0, x.term);
    uint64_t word;
    return atom_word(p, x.atom, &word) ? (uint32_t)posting(0, word) : 0;
}
static unsigned part_count(KeyPart x) {
    if (x.term)
        return pl_arity(x.term);
    return x.atom->kind == ATOM_EXPR && x.atom->expr.len ? x.atom->expr.len - 1 : 0;
}
static KeyPart part_child(KeyPart x, unsigned i) {
    return x.term ? (KeyPart){.term = raw_arg(x.term, i)}
                  : (KeyPart){.atom = x.atom->expr.elems[i + 1]};
}
static bool same_name(KeyPart x, KeyPart y) {
    if (x.term)
        return y.term && pl_variable_id(x.term) == pl_variable_id(y.term);
    return y.atom && var_id_eq(x.atom->var_id, y.atom->var_id);
}
static bool variable_part(KeyPart x) {
    return x.term ? pl_tag(x.term) == VARIABLE : x.atom->kind == ATOM_VAR;
}
static unsigned separating_path(Pl *p, KeyPart x, KeyPart y, CettaExprIndex *ports,
                                unsigned depth, unsigned *remaining, Aliases *seen) {
    if (!*remaining)
        return 0;
    --*remaining;
    if (x.atom == y.atom && x.term == y.term)
        return 0;
    uint32_t a = part_label(p, x), b = part_label(p, y);
    if (!a || !b) {
        if (!seen || (!a && !variable_part(x)) || (!b && !variable_part(y)) ||
            (!a && !b && same_name(x, y)))
            return 0;
        /* An alias can expose another alias on either side. Follow
         * only observed equalities, with separate namespaces and the
         * same finite work allowance (connected_rigid_keys). */
        for (unsigned i = 0; i < seen->count; ++i) {
            Occurrence o = seen->items[i];
            if (!a && same_name(x, o.name))
                return separating_path(p, o.opposite, y, NULL, depth, remaining, seen);
            if (!b && same_name(y, o.name))
                return separating_path(p, x, o.opposite, NULL, depth, remaining, seen);
        }
        if (seen->count < PL_PART_LIMIT)
            seen->items[seen->count++] = a ? (Occurrence){y, x} : (Occurrence){x, y};
        return 0;
    }
    if (a != b)
        return depth;
    unsigned count = part_count(x);
    if (count != part_count(y) || depth == PL_PART_LIMIT)
        return 0;
    for (unsigned i = 0; *remaining && i < count; i++) {
        if (ports)
            ports[depth] = i;
        unsigned n = separating_path(p, part_child(x, i), part_child(y, i), ports,
                                     depth + 1, remaining, seen);
        if (n)
            return n;
    }
    return 0;
}
/* A missing or open part cannot refute a match (ScopedRigidPaths). */
static uint64_t part_key(CettaPartPath path, Term *call) {
    for (size_t i = 0; i < path.length; i++) {
        if (path.ports[i] >= pl_arity(call))
            return 0;
        call = arg(call, path.ports[i]);
    }
    return key(0, call);
}
static void split_column(Pl *p, Pred *pred, Arena *pool, unsigned column, Term *x, Term *y) {
    CettaExprIndex ports[PL_PART_LIMIT] = {column};
    unsigned budget = 128;
    unsigned depth = separating_path(NULL, (KeyPart){.term = x}, (KeyPart){.term = y},
                                     ports, 1, &budget, NULL);
    if (depth < 2)
        return;
    /* Build privately. If allocation stops at any old occurrence, a
     * later attempt cannot see a partially indexed family. */
    Projection *q = pl_alloc(pool, sizeof(*q) + depth * sizeof(*q->ports));
    memcpy(q->ports, ports, depth * sizeof(*q->ports));
    q->path = (CettaPartPath){q->ports, depth};
    for (Link *l = pred->all.first; l; l = l->next) {
        uint64_t k = part_key(q->path, pl_pattern(l->clause));
        link_clause(p, pool, chain(&q->index, k, pool), l->clause, false);
    }
    pred->projection = q;
}
/* How many clauses key K leaves. The cursor follows them if they are fewer than BEST. */
static size_t consider(Pl *p, Postings *index, uint64_t k, Cursor *cursor, size_t *best) {
    if (!(uint32_t)k)
        return SIZE_MAX;
    Chain *exact = chain(index, k, NULL);
    Chain *wild = chain(index, k & UINT64_C(0xffffffff00000000), NULL);
    if (p->retired_clauses) {
        if (exact)
            pl_trim_retired(p, exact);
        if (wild)
            pl_trim_retired(p, wild);
    }
    size_t count = (exact ? exact->count : 0) + (wild ? wild->count : 0);
    if (count < *best) {
        *best = count;
        cursor->exact = exact ? exact->first : NULL;
        cursor->wild = wild ? wild->first : NULL;
    }
    return count;
}
/* Both representations probe the same ordered occurrence chains.
 * A variable, a name needing the reader's zero-byte
 * escape, or an incomplete traversal leaves that coordinate unconstrained. */
static bool atom_word(Pl *p, const Atom *a, uint64_t *out) {
    if (a->kind == ATOM_VAR || atom_is_rational_value(a) ||
        (a->kind == ATOM_EXPR && (!a->expr.len || a->expr.elems[0]->kind != ATOM_SYMBOL)))
        return false;
    if (a->kind == ATOM_GROUNDED) {
        if (a->ground.gkind == GV_STRING || a->ground.gkind == GV_BIGINT ||
            a->ground.gkind == GV_RATIONAL ||
            (a->ground.gkind == GV_STRUCTURAL || a->ground.gkind == GV_FOREIGN)) {
            *out = atom_hash((Atom *)a);
            return true;
        }
        if (a->ground.gkind != GV_INT && a->ground.gkind != GV_FLOAT)
            return false;
        *out = a->ground.gkind == GV_INT ? (uint64_t)a->ground.ival : real_word(a->ground.fval);
        return true;
    }
    bool expr = a->kind == ATOM_EXPR;
    SymbolId id = expr ? atom_symbol_current_id(a->expr.elems[0]) : atom_symbol_current_id(a);
    if (id == p->lists.cell || id == p->lists.nil) {
        *out = functor_word(id == p->lists.cell ? p->list_cons : p->list_nil,
                            expr ? a->expr.len - 1 : 0);
        return true;
    }
    Name name = symbol_bytes(p->symbols, id);
    if (memchr(name, 0, symbol_len(p->symbols, id)))
        return false;
    *out = functor_word(name, expr ? a->expr.len - 1 : 0);
    return true;
}

/* Selection, subscriptions and selective receive use the same
 * disjointness evidence. Zero is a wildcard on either side. An opaque
 * graph, a missing key or a collision cannot establish disjointness. */
uint32_t pl_value_key(Pl *p, const Atom *value) {
    return part_label(p, (KeyPart){.atom = value});
}
/* The head's first argument is passed on whole. Its initial
 * unification tells us just the outer key for clause selection.
 * The equation itself still runs in the original environment. */
uint32_t pl_first_key(const Clause *c) {
    return (uint32_t)key(0, pl_first_shape(c));
}
/* The column is one-based. */
uint32_t pl_read_key(Pl *p, const Atom *goal, unsigned column) {
    if (!column || goal->kind != ATOM_EXPR || atom_is_rational_value(goal) ||
        column >= goal->expr.len)
        return 0;
    return pl_value_key(p, goal->expr.elems[column]);
}
uint32_t pl_edit_key(const Clause *c, unsigned column) {
    return c && column && column <= pl_arity(c->head)
               ? (uint32_t)key(0, raw_arg(c->head, column - 1)) : 0;
}
bool pl_disjoint_head(Pl *p, const Atom *goal, const Clause *c) {
    if (goal->kind != ATOM_EXPR || atom_is_rational_value(goal) ||
        goal->expr.len != pl_arity(c->head) + 1)
        return false;
    Aliases seen;
    seen.count = 0;
    unsigned budget = 128;
    for (unsigned i = 0; budget && i < pl_arity(c->head); ++i)
        if (separating_path(p, (KeyPart){.atom = goal->expr.elems[i + 1]},
                            (KeyPart){.term = raw_arg(c->head, i)}, NULL, 1, &budget, &seen))
            return true;
    return false;
}

/* A shape key observes a node's ordered children before descending into
 * the compound children, last first. A long spine therefore needs one
 * pending node. Limit the total edges to keep shared graphs and cyclic
 * inputs bounded. An unfinished key admits every possible match. */
typedef union {
    Term *term;
    const Atom *atom;
} Part;

static inline uint64_t deep_column(unsigned column) {
    return (uint64_t)(column + PL_MAX_ARITY) << 32;
}
static inline uint64_t deep_key(Pl *p, uint64_t outer, Term *term, const Atom *atom,
                                uint32_t *remaining) {
    uint64_t tag = deep_column(outer >> 32);
    Part todo[128], root;
    size_t n = 0;
    uint32_t hash = (uint32_t)outer;
    if (atom)
        root.atom = atom;
    else
        root.term = term;
    todo[n++] = root;
    while (n) {
        Part node = todo[--n];
        unsigned count = atom ? node.atom->expr.len - 1 : pl_arity(node.term);
        if (count > *remaining)
            return tag;
        *remaining -= count;
        for (unsigned i = 0; i < count; ++i) {
            Part child;
            bool compound;
            uint32_t part;
            if (atom) {
                const Atom *a = node.atom->expr.elems[i + 1];
                if (a->kind == ATOM_VAR)
                    a = pl_scan_resolve(p, a);
                uint64_t word;
                if (!atom_word(p, a, &word))
                    return tag;
                child.atom = a;
                compound = a->kind == ATOM_EXPR && a->expr.len > 1;
                part = posting(0, word);
            } else {
                Term *x = arg(node.term, i);
                if (pl_tag(x) == VARIABLE)
                    return tag;
                child.term = x;
                compound = pl_arity(x) != 0;
                part = key(0, x);
            }
            hash = (hash ^ part) * 16777619u;
            if (compound) {
                if (n == sizeof(todo) / sizeof(*todo))
                    return tag;
                todo[n++] = child;
            }
        }
    }
    return tag | (hash | 1u);
}
/* The key of the part at PATH, if it is there and has a form. */
static bool part_word(Pl *p, CettaPartPath path, Atom *const *inputs, uint64_t *word) {
    const Atom *part = inputs[path.ports[0]];
    for (size_t i = 1; part; i++) {
        if (part->kind == ATOM_VAR)
            part = pl_scan_resolve(p, part);
        if (i == path.length)
            break;
        if (part->kind != ATOM_EXPR || atom_is_rational_value(part) ||
            part->expr.len <= 1 + path.ports[i])
            return false;
        part = part->expr.elems[1 + path.ports[i]];
    }
    return part && atom_word(p, part, word);
}

/* A known tuple of keys is one coordinate. A row uncertain anywhere
 * among them goes on a single wildcard chain. Mixing can add candidates
 * but cannot remove a possible proof (CompositeColumnKeys). */
static uint64_t joint_key(Pl *p, uint32_t mask, Term *head, Atom *const *inputs) {
    uint64_t mix = 0;
    for (unsigned j = 0; mask; ++j, mask >>= 1) {
        if (!(mask & 1u))
            continue;
        uint32_t part;
        if (head) {
            part = (uint32_t)key(j, raw_arg(head, j));
            if (!part)
                return 0;
        } else {
            const Atom *input = inputs[j];
            uint64_t word;
            if (input && input->kind == ATOM_VAR)
                input = pl_scan_resolve(p, input);
            if (!input || !atom_word(p, input, &word))
                return 0;
            part = (uint32_t)posting(j, word);
        }
        mix = (mix ^ part) * UINT64_C(0x9e3779b97f4a7c15);
    }
    return posting(0, mix);
}
static void link_joint(Pl *p, Arena *pool, Pred *pred, Postings *index, Clause *c, bool front) {
    uint64_t k = joint_key(p, pred->rent.columns, pl_pattern(c), NULL);
    link_clause(p, pool, chain(index, k, pool), c, front);
}
/* Bound the extra storage to one projection per relation. The same
 * ordered merge serves all callers, including a cursor opened before
 * publication. Failure leaves the single-coordinate offers intact. */
static void build_joint(Pl *p, Pred *pred) {
    Arena *pool = pred->movable ? &p->clauses->arena : &p->db;
    ArenaMark before = arena_mark(pool);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        arena_reset(pool, before);
    } else {
        Postings *index = pl_alloc(pool, sizeof(*index));
        for (Link *i = pred->all.first; i; i = i->next)
            link_joint(p, pool, pred, index, i->clause, false);
        pred->joint = index;
    }
    pl_leave(&guard);
    cetta_projection_spend(&pred->rent);
}
/* Bound the walk even for a head with shared subtrees. Columns built
 * together share this allowance. A single column can use it in full. */
static uint32_t shape_budget(const Clause *c) {
    size_t limit = c->bytes / sizeof(Term *) + 128;
    return limit > UINT32_MAX ? UINT32_MAX : (uint32_t)limit;
}

static void link_column(Pl *p, Pred *pred, Arena *pool, Postings *index, unsigned i,
                        Term *field, Clause *c, bool front, uint32_t *budget) {
    uint64_t k = !i && c->body_key ? pl_first_key(c) : key(i, field);
    Chain *root = chain(index, k, pool);
    /* A third occurrence under the same constructor can pay for one
     * extra coordinate. A split includes everything already in all. */
    if (!pred->projection && pl_arity(field) && root->count >= 2)
        split_column(p, pred, pool, i, field, raw_arg(pl_pattern(root->last->clause), i));
    link_clause(p, pool, root, c, front);
    if (pl_tag(field) != VARIABLE && !pl_arity(field))
        return;
    uint64_t deep = deep_column(i);
    if (pl_arity(field) && pl_template_use(field) == PL_TEMPLATE_GROUND) {
        uint32_t start = *budget;
        deep = deep_key(p, k, field, NULL, budget);
        if ((uint32_t)deep) {
            pred->deep_columns |= column_bit(i);
            if (start - *budget > pred->deep_bound)
                pred->deep_bound = start - *budget;
        }
    }
    link_clause(p, pool, chain(index, deep, pool), c, front);
}

/* The order of all occurrences is authoritative, also for duplicates
 * and wildcard rows. Build privately so refusal leaves a complete scan
 * available. Old cursors retain their own links in the clause store. */
static Postings *build_column(Pl *p, Pred *pred, unsigned i) {
    Arena *pool = pred->movable ? &p->clauses->arena : &p->db;
    ArenaMark before = arena_mark(pool);
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        arena_reset(pool, before);
        pl_leave(&guard);
        return NULL;
    }
    Pred draft = {.all = pred->all, .projection = pred->projection};
    for (Link *l = draft.all.first; l; l = l->next) {
        Term *field = raw_arg(pl_pattern(l->clause), i);
        uint32_t budget = shape_budget(l->clause);
        link_column(p, &draft, pool, &draft.index, i, field, l->clause, false, &budget);
    }
    pred->projection = draft.projection;
    pred->deep_columns |= draft.deep_columns;
    if (draft.deep_bound > pred->deep_bound)
        pred->deep_bound = draft.deep_bound;
    pred->columns[i] = (PlColumn){draft.index, draft.all.count};
    pl_leave(&guard);
    return &pred->columns[i].index;
}

static inline Postings *read_column(Pl *p, Pred *pred, unsigned i) {
    if (!pred->columns)
        return &pred->index;
    PlColumn *col = &pred->columns[i];
    if (!cetta_projection_retained(col->observed, pred->all.count))
        return build_column(p, pred, i);
    col->observed = pred->all.count;
    return &col->index;
}

/* A possible retry is observable even when a later argument makes
 * the head impossible. In particular an earlier equation may report
 * a cycle before the mismatch. Keep a distinction between the columns
 * that select a row and the rest of the equations that run on entry.
 *
 * For the SWI profile estimate the work of a secondary argument from
 * counts of its distinct keys. A lookup also visits every variable row.
 * Dispersion penalizes the estimate for an uneven distribution. */
typedef struct {
    uint32_t key;
    bool nested;
} PlFieldSample;

static int compare_postings(const void *left, const void *right) {
    uint32_t a = ((const PlFieldSample *)left)->key, b = ((const PlFieldSample *)right)->key;
    return (a > b) - (a < b);
}

static bool secondary_key(PlFieldSample *values, size_t count, size_t wild, bool dynamic) {
    if (count < 2)
        return false;
    qsort(values, count, sizeof(*values), compare_postings);
    double squares = 0, groups = 0;
    for (size_t i = 0, next; i < count; i = next) {
        size_t nested = 0;
        for (next = i; next < count && values[next].key == values[i].key; ++next)
            nested += values[next].nested;
        /* Two structured rows under one constructor permit looking
         * inside it. Two open tails alone give no such evidence. */
        if (nested > 1)
            return true;
        squares += (double)(next - i) * (next - i);
        ++groups;
    }
    double rows = (double)count + wild;
    if (groups < 2 || (wild * groups > rows && 10.0 * wild > groups))
        return false;
    /* A dynamic predicate can acquire this index even at a tie.
     * The static speed threshold is a separate admission condition. */
    if (dynamic)
        return true;
    double variance = groups * squares - (double)count * count;
    double spread = variance > 0 ? sqrt(variance) : 0;
    return 2 * rows * rows * groups > 3 * (count + wild * groups) * (rows + spread);
}

/* Use the current visibility relation. A cursor retains its mask
 * across an edit, even if a later call gets a different one. */
uint32_t pl_postponed_columns(Pl *p, Pred *pred) {
    if (!pl_swi(p) || pred->arity > 32 || pred->all.count < 2 ||
        !(pred->rigid_columns & (pred->dynamic ? ~UINT64_C(1) : pred->rigid_columns - 1)))
        return 0;
    bool shared = !p->owned.scope && !p->journal.depth;
    if (shared && pred->columns_classified)
        return pred->postponed;
    PlFieldSample small[32], *keys = small;
    uint32_t later = 0;
    ArenaMark mark = arena_mark(&p->scratch);
    if (pred->all.count > sizeof(small) / sizeof(*small)) {
        if (pred->all.count > SIZE_MAX / sizeof(*keys))
            pl_exhausted();
        keys = pl_raw(&p->scratch, pred->all.count * sizeof(*keys));
    }
    bool primary = false;
    for (uint32_t fields = (uint32_t)pred->rigid_columns; fields; fields &= fields - 1) {
        unsigned i = (unsigned)__builtin_ctz(fields);
        if (!pred->dynamic && (pred->outputs & pl_column(i)))
            continue;
        size_t count = 0, wild = 0;
        bool varied = false;
        for (const Link *l = pred->all.first; l; l = l->next) {
            const Clause *c = l->clause;
            if (!pl_present(p, c))
                continue;
            uint32_t k = !i && c->body_key ? pl_first_key(c) :
                         (uint32_t)key(0, raw_arg(pl_pattern(c), i));
            if (!k)
                ++wild;
            else {
                varied |= count && keys[0].key != k;
                keys[count++] = (PlFieldSample){k, !!(c->parts & pl_column(i))};
            }
        }
        if (!primary && (!pred->dynamic || !i))
            primary = count && (wild || varied);
        else if (count && !secondary_key(keys, count, wild, pred->dynamic))
            later |= pl_column(i);
    }
    if (keys != small)
        arena_reset(&p->scratch, mark);
    if (shared) {
        pred->postponed = later;
        pred->columns_classified = true;
    }
    return later;
}

/* A short dynamic scan on a known first argument can stop at a
 * variable row. Two matching concrete keys first require looking
 * for a better discriminator. Never cache this input-dependent step. */
static bool first_column_only(Pl *p, const Pred *pred, Atom *first) {
    if (!first)
        return false;
    uint32_t value = pl_value_key(p, pl_scan_resolve(p, first));
    if (!value)
        return false;
    bool matched = false;
    for (const Link *l = pred->all.first; l; l = l->next) {
        const Clause *c = l->clause;
        if (!pl_present(p, c))
            continue;
        uint32_t k = (uint32_t)key(0, raw_arg(pl_pattern(c), 0));
        if (!k)
            return true;
        if (k == value) {
            if (matched)
                return false;
            matched = true;
        }
    }
    return false;
}

static uint32_t deferred_inputs(Pl *p, Pred *pred, Atom *first) {
    if (pl_short_dynamic_scan(p, pred) && first_column_only(p, pred, first))
        return (uint32_t)pred->rigid_columns & ~1u;
    return pl_postponed_columns(p, pred);
}

/* Two distinct visible keys and no wildcard suffice for a dynamic
 * secondary index. A posting with at most one row settles selection
 * without collecting a histogram on every edit. Witnesses may be
 * unavailable, for example after a retraction or a private update. */
static bool isolated_posting(Pl *p, Pred *pred, unsigned i, Postings *index,
                             uint64_t k, Cursor *out) {
    Chain *wild = chain(index, (uint64_t)i << 32, NULL);
    if (wild && wild->count)
        return false;
    Chain *exact = chain(index, k, NULL);
    if (exact && exact->count > 1)
        return false;
    const Clause *a = pred->all.first->clause;
    const Clause *b = pred->all.last->clause;
    if (!pl_in_view(p, out, a) || !pl_in_view(p, out, b))
        return false;
    uint64_t left = key(i, raw_arg(pl_pattern(a), i));
    uint64_t right = key(i, raw_arg(pl_pattern(b), i));
    if (left == right && (left == k || !exact || !exact->first ||
                          !pl_in_view(p, out, exact->first->clause)))
        return false;
    out->exact = exact ? exact->first : NULL;
    out->wild = NULL;
    return true;
}

bool pl_refine_inputs(Pl *p, Pred *pred, Atom *const *inputs, Cursor *out) {
    size_t best = pred->all.count;
    /* A first-key lookup need never price the remaining columns.
     * Repeating that scan after each insertion would be quadratic. */
    bool classified = pred->joint || !pl_swi(p);
    uint32_t later = pred->dynamic ? 0 : pred->outputs;
    if (pred->joint)
        later |= deferred_inputs(p, pred, inputs[0]);
    out->open |= later;
    if (pred->joint && !(later & pred->rent.columns)) {
        uint64_t k = joint_key(p, pred->rent.columns, NULL, inputs);
        consider(p, pred->joint, k, out, &best);
        if (best <= 1)
            return true;
    }
    uint32_t useful = 0;
    uint32_t followed = 0; /* the argument whose outer form chose the clauses */
    for (unsigned j = 0; j < pred->arity && best > 1; j++) {
        if (!(pred->rigid_columns & column_bit(j)) || (later & pl_column(j)))
            continue;
        const Atom *a = inputs[j];
        if (a && a->kind == ATOM_VAR)
            a = pl_scan_resolve(p, a);
        if (!a || a->kind == ATOM_VAR) {
            out->open |= pl_column(j);
            continue;
        }
        uint64_t value;
        if (!atom_word(p, a, &value))
            continue;
        uint64_t k = posting(j, value);
        Postings *index = read_column(p, pred, j);
        if (j && !classified) {
            if (index && pred->dynamic && !pl_short_dynamic_scan(p, pred) &&
                isolated_posting(p, pred, j, index, k, out))
                return true;
            later |= deferred_inputs(p, pred, inputs[0]);
            out->open |= later;
            classified = true;
            if (later & pl_column(j))
                continue;
        }
        if (!index)
            continue;
        size_t before = best, found = consider(p, index, k, out, &best);
        if (found == pred->all.count)
            out->agreed |= pl_column(j);
        else if (j < 32)
            useful |= pl_column(j);
        if (best < before)
            followed = pl_column(j);
        /* The deep posting exists for a positive-arity template only.
         * A nullary constructor shares the outer name with its bare symbol. */
        if (best > 1 && a->kind == ATOM_EXPR && a->expr.len > 1 &&
            (pred->deep_columns & column_bit(j)) && !atom_structural_has_rational(a)) {
            uint32_t remaining = pred->deep_bound;
            before = best;
            consider(p, index, deep_key(p, k, NULL, a, &remaining), out, &best);
            if (best < before)
                followed = 0; /* clauses that are open there can have another form */
        }
    }
    if (!pred->joint && best > 1) {
        uint32_t mask = (useful & (useful - 1u)) ? useful : 0;
        if (cetta_projection_due(&pred->rent, mask, pred->all.count))
            build_joint(p, pred);
        if (pred->joint) {
            size_t before = best;
            uint64_t k = joint_key(p, pred->rent.columns, NULL, inputs);
            consider(p, pred->joint, k, out, &best);
            if (best < before)
                followed = 0;
        }
    }
    uint64_t word;
    if (best > 1 && pred->projection &&
        !(later & pl_column(pred->projection->path.ports[0])) &&
        part_word(p, pred->projection->path, inputs, &word)) {
        size_t before = best;
        consider(p, &pred->projection->index, posting(0, word), out, &best);
        if (best < before)
            followed = 0;
    }
    out->agreed |= followed;
    /* A separate head index must respect the same deferred equations. */
    return later || best < pred->all.count;
}

Clause *pl_take(const Pl *p, Cursor *cur) {
    while (cur->exact || cur->wild) {
        Link **link = pl_next_link(cur);
        Clause *cl = (*link)->clause;
        *link = (*link)->next;
        if (pl_in_view(p, cur, cl))
            return cl;
    }
    return NULL;
}

/* The instruction that executes a goal of this name. Only CALL looks
 * the name up as a predicate, so only then can a user definition answer. */
Op pl_name_opcode(const Pl *p, Name name, unsigned arity) {
    if (arity == 2) {
        Op op = pl_binary_opcode(name);
        if (op != CALL)
            return op;
    }
    Op control = pl_control_opcode(p, name, arity);
    if (control != CALL)
        return control;
    Op exception = pl_exception_op(name, arity);
    if (exception != CALL)
        return exception;
    if (arity == 3 && pl_collects(p, name, arity)) /* a program can define findall/4 */
        return COLLECT;
    return CALL;
}
Op pl_opcode(Pl *p, Term *t) {
    if (pl_tag(t) == VARIABLE)
        return META;
    if (pl_tag(t) != FUNCTOR)
        return CALL;
    return pl_name_opcode(p, pl_name(t), pl_arity(t));
}

/* The operations that give an argument of a term another value, and the one
 * that stores a term for good as it is. */
static bool linking(Name n) {
    return *n == 'n' && !strcmp(n, "nb_linkval");
}
bool pl_assigning(Name n) {
    return (*n == 's' && !strcmp(n, "setarg")) ||
           (*n == 'n' && (!strcmp(n, "nb_setarg") || !strcmp(n, "nb_linkarg") || linking(n)));
}
/* Nothing more can be learned from a text. */
static bool all_noted(const PlAssigned *a) {
    return a->all && a->links;
}
/* The first KNOWN entries have NAME with ARITY, or with every arity. */
static bool noted(const PlAssigned *a, size_t known, Name name, int64_t arity) {
    for (size_t i = 0; i < known; ++i)
        if (a->items[i].name == name && (a->items[i].arity < 0 || a->items[i].arity == arity))
            return true;
    return false;
}
bool pl_assigned_before(const Pl *p, size_t known, Name name, uint64_t arity, bool open) {
    if (!arity)
        return false;
    if (known == SIZE_MAX || (open && p->assigned.open_from && known >= p->assigned.open_from))
        /* No program sees the records of waiting goals. */
        return *name != '$' || (strcmp(name, "$attribute") && strcmp(name, "$waits") && strcmp(name, "$clpfd"));
    return noted(&p->assigned, known, name, (int64_t)arity);
}
bool pl_assigned(const Pl *p, Name name, uint64_t arity) {
    return pl_assigned_before(p, pl_assigned_by_now(p), name, arity, true);
}
/* A goal that no text showed assigns such a term. */
void pl_note_assigned(Pl *p, Name name, unsigned arity) {
    PlAssigned *a = &p->assigned;
    PL_PUSH(a->items, a->count, a->room, ((struct PlConstructor){name, arity}), false);
}
void pl_note_linking(Pl *p) {
    if (!pl_assigns(p))
        pl_note_assigned(p, NULL, 0);
}
/* A fresh variable can be an argument's own location. Retain that identity
 * even if the constructor to be written is unknown. A closed value has no
 * such alias. Its locations can wait for the first write to its shape. */
static void unknown_target(Pl *p) {
    if (!p->assigned.open_from && !p->assigned.all) {
        pl_note_assigned(p, NULL, 0);
        p->assigned.open_from = p->assigned.count;
    }
}
/* ROOT has such a goal, or the name to build one. */
bool pl_mentions_assignment(Pl *p, Term *root) {
    enum { SMALL = 64 }; /* so many compounds need no record of the visits */
    PlMap seen = {0};
    ArenaMark saved = arena_mark(&p->scratch);
    Term **todo = NULL;
    size_t n = 0, cap = 0, visits = 0;
    bool found = false;
    PUSH_TEMP(todo, n, cap, root);
    while (n && !found) {
        Term *t = deref(todo[--n]);
        found = pl_tag(t) == FUNCTOR && pl_assigning(pl_name(t));
        if (found || !pl_arity(t) || (++visits > SMALL && !pl_first_visit(p, &seen, t, NULL)))
            continue;
        for (unsigned i = has(t, "/", 2); i < pl_arity(t); ++i)
            PUSH_TEMP(todo, n, cap, raw_arg(t, i));
    }
    pl_drop(todo);
    arena_reset(&p->scratch, saved);
    return found;
}
/* Notes the constructors of the terms that ROOT, a clause or a query,
 * assigns. The text shows the constructor of a compound target, and of a
 * variable that an earlier goal of the same conjunction gave one. */
void pl_note_assignments(Pl *p, Term *root) {
    typedef struct {
        uint64_t var;
        Name name;
        int64_t arity;
    } Known;
    typedef struct {
        Term *term;
        size_t known; /* so much is known here, or KEEP */
    } Visit;
    enum { SMALL = 1024 }; /* a text with so many compounds is traced in full */
    const size_t keep = SIZE_MAX;
    PlAssigned *a = &p->assigned;
    PlMap seen = {0};
    ArenaMark saved = arena_mark(&p->scratch);
    Known *known = NULL;
    Visit *todo = NULL;
    size_t n = 0, cap = 0, facts = 0, room = 0, visits = 0;
    PUSH_TEMP(todo, n, cap, ((Visit){root, 0}));
    while (n && !all_noted(a)) {
        Visit v = todo[--n];
        if (v.known != keep)
            facts = v.known;
        if (!v.term)
            continue;
        Term *t = deref(v.term);
        unsigned arity = pl_arity(t);
        if (pl_tag(t) != FUNCTOR)
            continue;
        if (arity && ++visits > SMALL && !pl_first_visit(p, &seen, t, NULL)) {
            /* Where a shared goal runs again, its target is not traced. */
            if (pl_mentions_assignment(p, t))
                unknown_target(p);
            continue;
        }
        a->links |= pl_assigning(pl_name(t)) && *pl_name(t) == 'n';
        if (linking(pl_name(t)))
            pl_note_linking(p);
        else if (pl_assigning(pl_name(t)) && arity < 4) {
            Term *target = arity > 1 ? arg(t, 1) : NULL;
            struct PlConstructor c = {NULL, 0};
            if (target && pl_tag(target) == FUNCTOR && pl_arity(target))
                c = (struct PlConstructor){pl_name(target), pl_arity(target)};
            for (size_t i = facts; target && pl_tag(target) == VARIABLE && !c.name && i--;)
                if (known[i].var == pl_variable_id(target))
                    c = (struct PlConstructor){known[i].name, known[i].arity};
            if (!target || (!c.name && pl_tag(target) == VARIABLE))
                unknown_target(p);
            else if (c.name && !a->all && !noted(a, a->count, c.name, c.arity))
                PL_PUSH(a->items, a->count, a->room, c, false);
        }
        if (!arity)
            continue;
        if (has(t, "=", 2) || has(t, "copy_term", 2) || has(t, "duplicate_term", 2)) {
            for (unsigned i = 0; i < 2; ++i) {
                Term *x = arg(t, i), *y = arg(t, 1 - i);
                if (pl_tag(x) != VARIABLE)
                    continue;
                Known fact = {pl_variable_id(x), NULL, 0};
                if (pl_tag(y) == FUNCTOR && pl_arity(y))
                    fact.name = pl_name(y), fact.arity = pl_arity(y);
                for (size_t k = facts; !fact.name && pl_tag(y) == VARIABLE && k--;)
                    if (known[k].var == pl_variable_id(y))
                        fact.name = known[k].name, fact.arity = known[k].arity;
                if (fact.name)
                    PUSH_TEMP(known, facts, room, fact);
            }
        } else if (has(t, "functor", 3) && pl_tag(arg(t, 0)) == VARIABLE && is_atom(arg(t, 1))) {
            Term *size = arg(t, 2);
            Known fact = {pl_variable_id(arg(t, 0)), pl_name(arg(t, 1)),
                          pl_tag(size) == INTEGER ? pl_i64(size) : -1};
            PUSH_TEMP(known, facts, room, fact);
        }
        /* What a goal finds out holds in the rest of its conjunction, and
         * what a condition finds out in its branch. */
        bool both = has(t, ",", 2), branch = has(t, "->", 2) || has(t, "*->", 2);
        bool indicator = has(t, "/", 2);
        if (!both)
            PUSH_TEMP(todo, n, cap, ((Visit){NULL, facts}));
        for (unsigned i = arity; i--;) {
            Term *x = raw_arg(t, i);
            if (!indicator || pl_arity(deref(x)))
                PUSH_TEMP(todo, n, cap, ((Visit){x, both || (branch && i) ? keep : facts}));
        }
    }
    pl_drop(todo);
    pl_drop(known);
    arena_reset(&p->scratch, saved);
}

/* Mark template constants bottom-up. A list is an unbounded spine of
 * binary compounds, so following it must not consume the C call stack.
 * GIVEN is the part whose variables get their values from a call. */
static void annotate(Pl *p, Term *root, Clause *c, const Term *given) {
    uint32_t *slots = &c->slots;
    bool assigns = pl_swi(p) && !all_noted(&p->assigned);
    bool found = assigns && pl_assigning(pl_name(root));
    typedef struct {
        Term *term;
        unsigned next;
        bool ground;
    } Frame;
    Frame local[32], *stack = local;
    size_t n = 1, cap = 32;
    ArenaMark m = arena_mark(&p->scratch);
    stack[0] = (Frame){root, 0, true};
    while (n) {
        Frame *top = &stack[n - 1];
        Term *t = top->term;
        if (top->next < pl_arity(t)) {
            Term *child = raw_arg(t, top->next++);
            if (pl_tag(child) == PL_OPAQUE ||
                (pl_tag(child) == PL_NULLARY && pl_name(child) == p->list_nil))
                c->has_reference = true;
            if (pl_tag(child) == VARIABLE) {
                if (pl_variable_id(child) >= *slots)
                    *slots = pl_variable_id(child) + 1;
                if (child->occurrences < 2)
                    ++child->occurrences;
                top->ground = false;
                continue;
            }
            if (assigns && !found)
                found = pl_tag(child) == FUNCTOR && pl_assigning(pl_name(child));
            if (pl_arity(child)) {
                /* Acyclic input makes every earlier visit complete. */
                if (pl_template_use(child) == PL_TEMPLATE_GROUND)
                    continue;
                if (pl_template_use(child) != PL_TEMPLATE_NEW) {
                    pl_mark_template(child, PL_TEMPLATE_SHARED);
                    top->ground = false;
                    continue;
                }
                if (n == cap) {
                    cap *= 2;
                    Frame *more = pl_raw(&p->scratch, sizeof(Frame) * cap);
                    memcpy(more, stack, n * sizeof(Frame));
                    stack = more;
                }
                stack[n++] = (Frame){child, 0, true};
            }
            continue;
        }
        /* Template numbering visits the head before its body. */
        if (t == given)
            c->head_slots = *slots;
        pl_finish_template(t, top->ground, *slots);
        n--;
        if (n && !top->ground)
            stack[n - 1].ground = false;
    }
    arena_reset(&p->scratch, m);
    if (found)
        pl_note_assignments(p, root);
}
static bool positive(Pl *p, Term *t, bool *provided) {
    if (pl_tag(t) != FUNCTOR)
        return false;
    if (pl_opcode(p, t) != CALL && !has(t, "true", 0))
        return false;
    if (pl_known(p, pl_name(t), pl_arity(t)) && !has(t, "true", 0))
        return false;
    for (unsigned i = 0; i < pl_arity(t); i++) {
        Term *a = raw_arg(t, i);
        if (pl_arity(a))
            return false;
        if (pl_tag(a) == VARIABLE)
            provided[pl_variable_id(a)] = true;
    }
    return true;
}
typedef struct {
    Arena *pool;
    PlMap instructions;
    bool *bound;
    bool datalog;
    uint32_t earlier;
    unsigned protected_depth;
    Pred *owner;
} Compiler;

/* A meta-call resolves its goal positions at entry. Compile a known
 * control tree now only if none can change. Explicit true inside a
 * branch still needs its own transition under call/1. Bound the probe
 * on shared syntax, and defer invalid goals to their active handler. */
enum { CALL_INSPECTION = 64, NEGATION_INSPECTION = 1024, HANDLER_NESTING = 8 };
static bool static_call(Pl *p, Term *t, unsigned *remaining) {
    if (!*remaining || pl_tag(t) != FUNCTOR)
        return false;
    Op op = pl_opcode(p, t);
    if (op == DETERMINE_REST || (op == SUCCEED && *remaining < CALL_INSPECTION))
        return false;
    --*remaining;
    return !pl_branch(op) ||
           (static_call(p, raw_arg(t, 0), remaining) && static_call(p, raw_arg(t, 1), remaining));
}

/* A protected test or comparison has at most one proof and leaves
 * no substitution to restore on failure. Count every conjunction
 * and the final commit so a shorter allowance can still pause. */
static bool read_test(const Code *c) {
    return (c->op == CALL && c->supply.kind == PL_SUPPLY_TEST) ||
           (c->op == ARITHMETIC && *pl_name(c->term) != 'i') ||
           c->op == IDENTICAL || c->op == DISTINCT;
}
static uint32_t guard_steps(const Code *code) {
    uint32_t steps = 2;
    while (code->op == BOTH) {
        if (steps >= CALL_INSPECTION || !read_test(code->left))
            return 0;
        steps += 2;
        code = code->right;
    }
    return read_test(code) ? steps : 0;
}

static Code *compile(Pl *, Compiler *, Term *);
/* The goal that call/1 or catch/3 gets. */
static Code *called(Code *code) {
    code->called_goal = true;
    if (code->op == CALL && pl_names_procedure(code))
        code->supply.called = true;
    return code;
}
/* The visible unit of work in a SWI clause is a call. A tag test of
 * an existing variable and a fresh, used offset of an existing variable
 * are local operations. An arithmetic assignment to a head argument,
 * even an unbound one, still enters a call. This classification has
 * no bearing on the arithmetic result or on host transition fuel. */
static bool inline_operation(const Code *code, uint32_t earlier) {
    Term *t = code->term;
    if (code->op == CALL && pl_tag(t) == FUNCTOR && pl_arity(t) == 1) {
        Term *arg = raw_arg(t, 0);
        if (pl_tag(arg) != VARIABLE || pl_variable_id(arg) >= earlier)
            return false;
        return code->supply.kind == PL_SUPPLY_TEST || has(t, "string", 1) || has(t, "rational", 1) ||
               (code->supply.kind == PL_SUPPLY_STANDARD &&
                (has(t, "atom", 1) || has(t, "atomic", 1) || has(t, "compound", 1) ||
                 has(t, "callable", 1)));
    }
    if (code->op != ARITHMETIC || !has(t, "is", 2))
        return false;
    Term *dest = raw_arg(t, 0), *rhs = raw_arg(t, 1);
    if (pl_tag(dest) != VARIABLE || pl_variable_id(dest) != earlier ||
        dest->occurrences < 2 || !(has(rhs, "+", 2) || has(rhs, "-", 2)))
        return false;
    Term *base = raw_arg(rhs, 0), *offset = raw_arg(rhs, 1);
    if (pl_tag(base) == INTEGER && has(rhs, "+", 2)) {
        base = raw_arg(rhs, 1);
        offset = raw_arg(rhs, 0);
    }
    return pl_tag(base) == VARIABLE && pl_variable_id(base) < earlier &&
           pl_tag(offset) == INTEGER && pl_i64(offset) >= INT32_MIN && pl_i64(offset) <= INT32_MAX;
}
static void compile_goal(Pl *p, Compiler *compiler, Code *code) {
    Term *t = code->term;
    if (code->op == DETERMINE || code->op == DETERMINE_REST || code->op == REST_END) {
        compiler->datalog = false;
        if (code->op == REST_END)
            code->declaration = compiler->owner;
    } else if (code->op == CATCH_GOAL || code->op == NEGATE || code->op == META) {
        compiler->datalog = false;
        if (pl_arity(t) && compiler->protected_depth < HANDLER_NESTING) {
            pl_remember(p, &compiler->instructions, t, code);
            ++compiler->protected_depth;
            /* A negation is a control construct. Its goal is no argument, and
             * the variables that it alone has are new again afterwards. */
            unsigned budget = code->op == NEGATE ? NEGATION_INSPECTION : CALL_INSPECTION;
            if (static_call(p, raw_arg(t, 0), &budget)) {
                code->left = compile(p, compiler, raw_arg(t, 0));
                if (code->op != NEGATE)
                    called(code->left);
            }
            budget = CALL_INSPECTION;
            if (code->op == CATCH_GOAL && static_call(p, raw_arg(t, 2), &budget))
                code->right = called(compile(p, compiler, raw_arg(t, 2)));
            --compiler->protected_depth;
        }
    } else {
        if (compiler->datalog)
            compiler->datalog = positive(p, t, compiler->bound);
        bool named = code->op == CALL && pl_tag(t) == FUNCTOR;
        const PlSignature *signature = named ? pl_signature(p, pl_name(t), pl_arity(t)) : NULL;
        bool holds = signature && signature->holds;
        bool primitive = named && !holds && pl_term_operation(pl_name(t), pl_arity(t), code->op);
        if (holds && signature->kind == PL_COMMAND && pl_protected(p, pl_name(t), pl_arity(t))) {
            code->supply.kind = PL_SUPPLY_STANDARD;
            code->signature = signature;
        }
        if (primitive && pl_protected(p, pl_name(t), pl_arity(t))) {
            code->supply.kind = PL_SUPPLY_STANDARD;
            /* What a dict is does not show in its tag. */
            if (pl_arity(t) == 1 && !(p->dict && has(t, "callable", 1))) {
                uint16_t accepted = pl_type_test_mask(pl_name(t));
                if (accepted) {
                    code->supply.kind = PL_SUPPLY_TEST;
                    code->supply.accepted = accepted;
                }
            }
        }
        if (code->op == CALL && !code->supply.kind && pl_tag(t) == FUNCTOR) {
            /* The declaration belongs to this session. Its import,
             * definition and occurrence chains still change at run time. */
            Term *goal = t, *module = NULL;
            if (pl_swi(p) && has(t, ":", 2)) {
                module = raw_arg(t, 0);
                goal = raw_arg(t, 1);
            }
            if (!module || (is_atom(module) && pl_tag(goal) == FUNCTOR)) {
                Name name = module && strcmp(pl_name(module), "user") ? pl_name(module) : NULL;
                code->supply.kind = module ? PL_SUPPLY_QUALIFIED : PL_SUPPLY_PROCEDURE;
                code->declaration = declaration(p, name, pl_name(goal), pl_arity(goal), true);
            }
        }
    }
    if (p->symbols != g_symbols || code->op == ARITHMETIC)
        return;
    /* A goal within this one that was compiled has seen to its own arguments. */
    bool nested = code->op == CATCH_GOAL || code->op == NEGATE || code->op == META;
    for (unsigned i = 0; i < pl_arity(t); ++i)
        if (!nested || !(i ? i == 2 && code->right : code->left != NULL))
            pl_keep_closed(p, compiler->pool, raw_arg(t, i));
}
/* The program may share branch nodes. Compile each branch once but execute
 * it once per incoming edge, preserving order, effects and duplicate proofs.
 * A body can nest to any depth. */
static Code *compile(Pl *p, Compiler *compiler, Term *t) {
    typedef struct {
        Term *t;
        Code **at;
        Code *guarded; /* a choice whose condition is compiled now */
    } Part;
    Code *root;
    Part few[16], *todo = few;
    size_t n = 1, cap = sizeof(few) / sizeof(*few);
    few[0] = (Part){.t = t, .at = &root};
    while (n) {
        Part part = todo[--n];
        if (part.guarded) {
            part.guarded->guard_steps = guard_steps(part.guarded->left->left);
            continue;
        }
        Code *code = *part.at = pl_lookup(&compiler->instructions, part.t);
        if (code)
            continue;
        *part.at = code = pl_alloc(compiler->pool, sizeof(*code));
        code->term = t = part.t;
        code->op = pl_opcode(p, t);
        if (!pl_branch(code->op)) {
            uint32_t earlier = compiler->earlier;
            compile_goal(p, compiler, code);
            code->inline_test = inline_operation(code, earlier);
            uint32_t end = pl_tag(t) == VARIABLE ? pl_variable_id(t) + 1
                                                 : pl_template_slot_limit(t, UINT32_MAX);
            if (end > compiler->earlier)
                compiler->earlier = end;
            continue;
        }
        pl_remember(p, &compiler->instructions, t, code);
        if (code->op != BOTH)
            compiler->datalog = false;
        if (n + 3 > cap)
            todo = pl_spill(todo, few, &cap, sizeof(*todo));
        /* The left side comes first. It binds variables of the right one. */
        todo[n++] = (Part){.t = raw_arg(t, 1), .at = &code->right};
        if (code->op == EITHER && pl_opcode(p, raw_arg(t, 0)) == IF)
            todo[n++] = (Part){.guarded = code};
        todo[n++] = (Part){.t = raw_arg(t, 0), .at = &code->left};
    }
    if (todo != few)
        pl_drop(todo);
    return root;
}
/* A structural tail call may pass one child to the same input
 * position while returning the enclosing constructor around the
 * recursive output. All other inputs are unchanged. Linear variables
 * and a single output hole make that link private to the call. */
static void output_rule(Clause *c) {
    Term *head = c->head, *body = c->code->term;
    unsigned n = pl_arity(head);
    if (c->code->op == CALL && pl_names_procedure(c->code) && c->code->declaration == c->owner)
        body = pl_plain_goal(c->code);
    if (n < 2 || c->code->op != CALL || pl_name(body) != pl_name(head) || pl_arity(body) != n ||
        c->slots != c->head_slots)
        return;
    Term *out = raw_arg(head, n - 1), *tail = raw_arg(body, n - 1);
    if (!pl_arity(out) || pl_tag(tail) != VARIABLE)
        return;
    unsigned input = 0, child = 0;
    uint32_t next = 0;
    for (unsigned i = 0; i + 1 < n; ++i) {
        Term *in = raw_arg(head, i), *arg = raw_arg(body, i);
        if (pl_tag(arg) != VARIABLE)
            return;
        if (pl_tag(in) == VARIABLE) {
            if (in != arg || pl_variable_id(in) != next++)
                return;
            continue;
        }
        if (child || !pl_arity(in) || pl_arity(in) != pl_arity(out) || pl_name(in) != pl_name(out))
            return;
        input = i;
        for (unsigned j = 0; j < pl_arity(in); ++j) {
            Term *field = raw_arg(in, j);
            if (pl_tag(field) != VARIABLE || pl_variable_id(field) != next++)
                return;
            if (field == arg) {
                if (raw_arg(out, j) != tail)
                    return;
                child = j + 1;
            } else if (raw_arg(out, j) != field)
                return;
        }
        if (!child)
            return;
    }
    if (child && pl_variable_id(tail) == next) {
        c->input = input;
        c->child = child;
    }
}

/* A static predicate's index is complete when execution begins.
 * Ignore the shortcut if a wildcard, duplicate or collision could
 * cause an additional attempt. */
bool pl_unique_constructor(Clause *c) {
    Pred *p = c->owner;
    unsigned i = c->input;
    if (p->movable || p->tabled || i >= p->arity || (p->outputs & pl_column(i)))
        return false;
    Postings *index = p->columns ? &p->columns[i].index : &p->index;
    Chain *exact = chain(index, key(i, raw_arg(c->head, i)), NULL);
    Chain *wild = chain(index, (uint64_t)i << 32, NULL);
    return exact && exact->count == 1 && (!wild || !wild->count);
}

/* A protected straight line that cannot enter another predicate or
 * produce alternatives leaves the following arithmetic in the same
 * activation. No hidden call may observe its as-yet unassigned slots. */
static bool single_path(Code *c, unsigned *budget) {
    if (!c || !*budget)
        return false;
    --*budget;
    switch (c->op) {
    case BOTH:
    case CATCH_GOAL: return single_path(c->left, budget) && single_path(c->right, budget);
    case CALL:
        if (has(c->term, "atom_concat", 3))
            return is_atom(raw_arg(c->term, 0)) || is_atom(raw_arg(c->term, 1));
        return pl_static_term(c);
    case ARITHMETIC:
    case THROW_GOAL:
    case CUT:
    case SUCCEED:
    case FAIL: return true;
    default: return pl_binary_term_op(c->op);
    }
}
static bool inventory_slots(Term *t, unsigned *budget, uint32_t *next) {
    if (!*budget)
        return false;
    --*budget;
    if (pl_tag(t) == VARIABLE) {
        uint32_t i = pl_variable_id(t);
        if (i >= *next)
            *next = i + 1;
    } else
        for (unsigned i = 0; i < pl_arity(t); ++i)
            if (!inventory_slots(raw_arg(t, i), budget, next))
                return false;
    return true;
}
/* Only the first catch on an unshared spine can have these slots.
 * The protected computation cannot retry. Its first result and each
 * new variable of the catcher therefore have a single supplier. */
static void handler_slots(Clause *c) {
    Code *code = c->code;
    while (code->op == BOTH) {
        if (pl_template_use(code->term) == PL_TEMPLATE_SHARED)
            return;
        code = code->left;
    }
    unsigned budget = 128;
    if (code->op != CATCH_GOAL || c->slots >= UINT16_MAX ||
        pl_template_use(code->term) == PL_TEMPLATE_SHARED || !single_path(code, &budget))
        return;
    uint32_t next = c->head_slots;
    if (!inventory_slots(raw_arg(code->term, 0), &budget, &next))
        return;
    code->pattern = next + 1;
    Code *first = code->left;
    while (first->op == BOTH)
        first = first->left;
    Term *t = first->term, *out = NULL;
    if (first->op == UNIFY || has(t, "is", 2))
        out = raw_arg(t, 0);
    else if (has(t, "atom_length", 2))
        out = raw_arg(t, 1);
    if (out && pl_tag(out) == VARIABLE && pl_variable_id(out) == c->head_slots)
        code->output = c->head_slots + 1;
}
/* Variables are numbered on their first occurrence. A direct slot
 * assignment is safe if no earlier instruction can observe the slot
 * and no choice left by that prefix can return to it. */
typedef struct {
    uint32_t first, next;
    unsigned budget;
} Locals;
static bool uses_earlier(Term *t, Locals *locals) {
    uint32_t limit = locals->next;
    return inventory_slots(t, &locals->budget, &limit) && limit == locals->next;
}
static bool fresh_field(Term *t, uint32_t slot) {
    return pl_tag(t) == VARIABLE && pl_variable_id(t) == slot;
}
static bool supplier(Code *code, Locals *locals, PlSupplier kind, unsigned count) {
    if (locals->next > UINT16_MAX)
        return false;
    code->supply.first = locals->next;
    code->supply.kind = kind;
    locals->next += count;
    return true;
}
static bool assigned_prefix(Pl *p, Code *code, Locals *locals, bool tail) {
    if (!locals->budget)
        return false;
    --locals->budget;
    if (code->op == BOTH)
        return assigned_prefix(p, code->left, locals, false) &&
               assigned_prefix(p, code->right, locals, tail);
    Term *t = code->term;
    if (code->op == CUT || code->op == SUCCEED)
        return true;
    if (code->op == EITHER && code->left->op == IF) {
        /* Commit removes every alternative of the condition. Check
         * both exits, including the path on which the condition failed. */
        if (!single_path(code->left->right, &locals->budget) ||
            !uses_earlier(code->left->term, locals))
            return false;
        /* At the end of a clause no continuation can read a local
         * introduced in the other arm. */
        if (tail)
            return assigned_prefix(p, code->right, locals, true);
        return single_path(code->right, &locals->budget) && uses_earlier(t, locals);
    }
    if (code->op == ARITHMETIC) {
        if (has(t, "is", 2)) {
            Term *lhs = raw_arg(t, 0);
            if (pl_tag(lhs) == VARIABLE && pl_variable_id(lhs) == locals->next)
                ++locals->next;
        }
        return true;
    }
    if (code->op == UNIFY) {
        Term *x = raw_arg(t, 0), *y = raw_arg(t, 1);
        if (fresh_field(x, locals->next) && uses_earlier(y, locals))
            return supplier(code, locals, PL_SUPPLY_LEFT, 1);
        if (fresh_field(y, locals->next) && uses_earlier(x, locals))
            return supplier(code, locals, PL_SUPPLY_RIGHT, 1);
        return false;
    }
    if (code->op == CALL && code->supply.kind == PL_SUPPLY_STANDARD) {
        uint32_t pos = locals->next;
        if (has(t, "compare", 3) && fresh_field(raw_arg(t, 0), pos) &&
            uses_earlier(raw_arg(t, 1), locals) && uses_earlier(raw_arg(t, 2), locals))
            return supplier(code, locals, PL_SUPPLY_ORDER, 1);
        if (has(t, "arg", 3) && fresh_field(raw_arg(t, 2), pos) &&
            uses_earlier(raw_arg(t, 0), locals) && uses_earlier(raw_arg(t, 1), locals))
            return supplier(code, locals, PL_SUPPLY_FIELD, 1);
        if (has(t, "functor", 3) && fresh_field(raw_arg(t, 1), pos) &&
            fresh_field(raw_arg(t, 2), pos + 1) && uses_earlier(raw_arg(t, 0), locals))
            return supplier(code, locals, PL_SUPPLY_FUNCTOR, 2);
        if (has(t, "=..", 2) && uses_earlier(raw_arg(t, 0), locals)) {
            Term *pair = raw_arg(t, 1);
            if (pl_is_cell(p, pair) && fresh_field(raw_arg(pair, 0), pos) &&
                fresh_field(raw_arg(pair, 1), pos + 1))
                return supplier(code, locals, PL_SUPPLY_PARTS, 2);
        }
    }
    if (code->op == CATCH_GOAL && single_path(code, &locals->budget)) {
        uint32_t next = locals->next;
        if (!inventory_slots(t, &locals->budget, &next))
            return false;
        locals->first = locals->next = next;
        return true;
    }
    return false;
}
static bool integer_input(Term *t, uint32_t output, uint32_t limit) {
    if (pl_tag(t) == INTEGER) {
        const Atom *held = pl_kept_atom(t);
        return !held || atom_is_plain_integer(held);
    }
    return pl_tag(t) == VARIABLE && pl_variable_id(t) != output && pl_variable_id(t) < limit;
}

/* In a straight-line clause, each local has one supplier and is read
 * only afterwards. The final goal alone sees the result argument. A
 * recursive application must reestablish uniqueness on its own inputs. */
static bool integer_rule(const Clause *c) {
    Code *code = c->code;
    uint32_t n = c->head_slots;
    if (!c->distinct_variables || n < 2 || n > PL_INPUT_LIMIT || code->op != BOTH ||
        code->left->op != ARITHMETIC)
        return false;
    Term *guard = code->left->term;
    uint32_t out = n - 1, next = n;
    if (has(guard, "is", 2) || !integer_input(raw_arg(guard, 0), out, n) ||
        !integer_input(raw_arg(guard, 1), out, n))
        return false;
    for (unsigned i = 0; i < CALL_INSPECTION; ++i) {
        code = code->right;
        bool tail = code->op != BOTH;
        Code *step = tail ? code : code->left;
        Term *t = step->term;
        unsigned to = tail ? out : next;
        if (step->op == ARITHMETIC && has(t, "is", 2) && fresh_field(raw_arg(t, 0), to)) {
            Term *e = raw_arg(t, 1);
            if (!integer_input(e, out, next) &&
                !((has(e, "+", 2) || has(e, "-", 2) || has(e, "*", 2)) &&
                  integer_input(raw_arg(e, 0), out, next) &&
                  integer_input(raw_arg(e, 1), out, next)))
                return false;
        } else if (step->op == CALL && pl_tag(t) == FUNCTOR &&
                   pl_name(t) == pl_name(c->head) && pl_arity(t) == n &&
                   fresh_field(raw_arg(t, out), to)) {
            for (unsigned j = 0; j < out; ++j)
                if (!integer_input(raw_arg(t, j), out, next))
                    return false;
        } else if (step->op == UNIFY && tail) {
            Term *a = raw_arg(t, 0), *b = raw_arg(t, 1);
            if (!((fresh_field(a, out) && integer_input(b, out, next)) ||
                  (fresh_field(b, out) && integer_input(a, out, next))))
                return false;
        } else
            return false;
        if (tail)
            return next == c->slots;
        ++next;
    }
    return false;
}
/* Only a protected first test can exclude a candidate before any
 * observable step. Unification cannot change a rigid outer constructor. */
static void leading_type_test(Clause *c) {
    Code *first = c->code;
    while (first->op == BOTH)
        first = first->left;
    Term *t = first->term;
    if (first->op != CALL || first->supply.kind != PL_SUPPLY_TEST ||
        pl_tag(raw_arg(t, 0)) != VARIABLE)
        return;
    for (unsigned i = 0; i < pl_arity(c->head); ++i) {
        if (raw_arg(c->head, i) != raw_arg(t, 0))
            continue;
        c->tested_argument = i + 1;
        c->accepted = first->supply.accepted;
        return;
    }
}
/* The parts of a clause to be compiled. */
typedef struct {
    PlNeck neck;
    Term *head, *match; /* MATCH is HEAD but for some guards, see PlRule */
    Term *body;         /* as it is read */
    Term *goals;        /* as it runs: with the modules, without what MATCH says */
    bool body_key;
    uint16_t entry_tests;
    uint32_t source_slots;
} PlParts;
/* What follows the guard of a rule that needs no alternative to try it. */
static Code *after_tests(const Clause *c) {
    Code *at = c->code;
    if (c->neck != PL_GUARDED)
        return at;
    for (; at->op == BOTH; at = at->right) {
        const Code *goal = at->left;
        if (goal->op == CUT)
            return at->right;
        if (goal->op != SUCCEED &&
            !(read_test(goal) && pl_template_slot_limit(goal->term, c->slots) <= c->head_slots))
            break;
    }
    return NULL;
}
static void compile_clause(Pl *p, Arena *pool, Clause *c, const PlParts *parts) {
    Term *head = parts->head, *body = parts->body;
    bool unifies = parts->neck == PL_UNIFIES;
    /* Facts share a single immutable true/0 instruction. A rule needs
     * one traversal of both terms to keep variable slots in agreement. */
    bool fact = unifies && has(body, "true", 0), taken = parts->match != head;
    Term *given = taken ? binary(p, ",", head, parts->match) : head;
    Term *source = fact ? head : binary(p, ":-", given, parts->goals);
    /* A module's implicit qualifications belong to the executable
     * instructions. Keep the relation's own syntax for reflection.
     * One graph copy shares data arguments and numbers each slot once. */
    bool local = !fact && body != parts->goals;
    if (local)
        source = binary(p, ",", source, body);
    ClauseStore *store = p->building ? p->building : p->clauses;
    Term *stored = fact && pool == &store->arena && pl_arity(source) == 2
                       ? pl_copy_fact_path(p, store, source) : NULL;
    c->shared_path = stored != NULL;
    if (!stored)
        stored = pl_copy(p, pool, source, true);
    Term *all = stored;
    if (local)
        stored = raw_arg(stored, 0);
    given = fact ? stored : raw_arg(stored, 0);
    c->head = taken ? raw_arg(given, 0) : given;
    c->body = fact ? p->fact.term : local ? raw_arg(all, 1) : raw_arg(stored, 1);
    c->neck = parts->neck;
    c->body_key = parts->body_key;
    c->entry_tests = parts->entry_tests;
    c->source_slots = parts->source_slots;
    if (!unifies) {
        c->rule = pl_alloc(pool, sizeof(*c->rule));
        c->rule->match = taken ? raw_arg(given, 1) : given;
    }
    annotate(p, all, c, given);
    ArenaMark m = arena_mark(&p->scratch);
    Compiler compiler = {.pool = pool, .datalog = unifies, .owner = c->owner,
                         .earlier = c->head_slots};
    if (fact) {
        c->code = &p->fact;
        compiler.datalog = c->slots == 0;
    } else {
        compiler.bound = pl_alloc(&p->scratch, (c->slots + 1) * sizeof(bool));
        c->code = compile(p, &compiler, raw_arg(stored, 1));
    }
    /* The whole head of a closed fact is built when it is first read. */
    if ((!fact || c->slots) && p->symbols == g_symbols)
        for (unsigned i = 0; i < pl_arity(c->head); ++i)
            pl_keep_closed(p, pool, raw_arg(pl_pattern(c), i));
    /* Distinct head variables occupy the first slots in argument order. */
    c->distinct_variables = true;
    for (unsigned i = 0; i < pl_arity(c->head); i++) {
        Term *a = raw_arg(c->head, i);
        if (pl_tag(a) != VARIABLE || pl_variable_id(a) != i) {
            c->distinct_variables = false;
            break;
        }
    }
    for (unsigned i = 0; compiler.datalog && i < pl_arity(c->head); i++) {
        Term *a = raw_arg(c->head, i);
        compiler.datalog =
            !pl_arity(a) && (pl_tag(a) != VARIABLE || compiler.bound[pl_variable_id(a)]);
    }
    c->datalog = compiler.datalog;
    c->computed_from = c->slots;
    if (c->head_slots < c->slots) {
        handler_slots(c);
        Locals locals = {c->head_slots, c->head_slots, 256};
        /* A closed deterministic command cannot observe any local.
         * Defer the decision until the call resolves. A user definition
         * can leave alternatives, in which case every slot must be fresh. */
        Code *first = c->code->op == BOTH ? c->code->left : NULL;
        const PlSignature *command = first && first->op == CALL && pl_names_procedure(first)
                                         ? first->declaration->builtin : NULL;
        if (command && command->kind == PL_COMMAND &&
            pl_template_use(first->term) == PL_TEMPLATE_GROUND) {
            assigned_prefix(p, c->code->right, &locals, true);
            if (locals.first == c->head_slots && locals.next == c->slots)
                c->after_command = true;
            else
                locals.next = locals.first;
        } else
            assigned_prefix(p, c->code, &locals, true);
        if (locals.first < locals.next) {
            c->computed_from = locals.first;
            c->computed_to = locals.next;
        }
    }
    if (!unifies)
        c->rule->chosen = after_tests(c);
    else if (!fact) {
        output_rule(c);
        leading_type_test(c);
        if (integer_rule(c))
            c->code->left->entry_guard = pl_compile_entry_guard(pool, c->code->left->term);
    }
    arena_reset(&p->scratch, m);
}
/* A goal whose own goals are being visited. */
typedef struct {
    Term *from, *node; /* NODE is a copy as soon as one of them differs */
    Term *module;
    unsigned goals, at; /* those still to visit, and the one visited now */
} OpenGoal;
static bool condition(Pl *p, Term *t) {
    Op op = pl_tag(t) == FUNCTOR ? pl_control_opcode(p, pl_name(t), pl_arity(t)) : CALL;
    return op == IF || op == SOFT_IF;
}
static void put_goal(Pl *p, OpenGoal *o, Term *goal) {
    if (has(o->from, ":", 2)) {
        o->node = goal;
        return;
    }
    if (goal == raw_arg(o->node, o->at))
        return;
    /* In (m:(A->B) ; C) the second branch belongs to no condition. */
    if (!o->at && has(o->node, ";", 2) && condition(p, goal) &&
        !condition(p, arg(o->from, 0)))
        goal = binary(p, ",", goal, atom(p, "true"));
    if (o->node == o->from) {
        o->node = pl_named(p, pl_name(o->from), pl_arity(o->from));
        pl_fill(o->node, 0, pl_children(o->from), pl_arity(o->from));
    }
    *pl_arg_slot(o->node, o->at) = goal;
}
/* What tells one module from another in a table. */
static const void *module_key(const Term *module) {
    return module && pl_tag(module) != VARIABLE ? (const void *)pl_name(module) : module;
}
/* (A,B),C as A,(B,C), also where a module stands before (A,B). A conjunction
 * that was OPENED before stays as it is, unless REPEATS are allowed. */
static Term *nested_right(Pl *p, Term *t, PlMap *opened, bool repeats) {
    while (has(t, ",", 2)) {
        Term *left = arg(t, 0), *module = NULL;
        while (has(left, ":", 2) && is_atom(arg(left, 0))) {
            module = arg(left, 0);
            left = arg(left, 1);
        }
        if (!has(left, ",", 2) || !(repeats || pl_first_visit(p, opened, left, NULL)))
            break;
        Term *first = arg(left, 0), *second = arg(left, 1);
        if (module) {
            first = binary(p, ":", module, first);
            second = binary(p, ":", module, second);
        }
        t = binary(p, ",", first, binary(p, ",", second, arg(t, 1)));
    }
    return t;
}
/* Rebuild the control expression T from what LEAF makes of its goals. LEAF
 * can have the goals inside one of them visited, too. A qualifier that it
 * opens gives way to its goal then. All this can nest to any depth. A shared
 * part is visited once for each module, except in a small expression. In a
 * FLAT result no conjunction begins with another one. */
Term *pl_map_goals(Pl *p, Term *t, PlGoalMap *leaf, void *data, bool flat) {
    ArenaMark mark = arena_mark(&p->scratch);
    unsigned budget = 64;
    PlMap seen = {0}, opened = {0};
    Term unfinished, *done, *module = NULL;
    OpenGoal few[16], *open = few;
    size_t n = 0, cap = sizeof(few) / sizeof(*few);
    for (;;) {
        t = flat ? nested_right(p, deref(t), &opened, budget) : deref(t);
        PlInside in = {.module = module};
        if (pl_tag(t) == FUNCTOR && pl_branch(pl_control_opcode(p, pl_name(t), pl_arity(t))))
            in.goals = 3;
        else if (!(t = leaf(p, t, &in, data))) {
            done = NULL;
            break;
        }
        done = t;
        if (in.goals) {
            void **known = budget ? NULL : pl_entry(p, &seen, t, module_key(in.module));
            if (known && *known == &unfinished) {
                pl_error(p, "representation_error", "cyclic_term", NULL);
                done = NULL;
                break;
            }
            done = known ? *known : NULL;
            if (!done) {
                if (known)
                    *known = &unfinished;
                else
                    --budget;
                if (n == cap)
                    open = pl_spill(open, few, &cap, sizeof(*open));
                Term *node = *pl_name(t) == '|' ? binary(p, ";", raw_arg(t, 0), raw_arg(t, 1)) : t;
                open[n++] = (OpenGoal){t, node, in.module, in.goals, 0};
            }
        }
        while (n) {
            OpenGoal *o = &open[n - 1];
            if (done)
                put_goal(p, o, done);
            if (o->goals)
                break;
            done = o->node;
            if (seen.cap)
                *pl_entry(p, &seen, o->from, module_key(o->module)) = done;
            --n;
        }
        if (!n)
            break;
        OpenGoal *o = &open[n - 1];
        o->at = (unsigned)__builtin_ctz(o->goals);
        o->goals &= o->goals - 1;
        t = raw_arg(o->from, o->at);
        module = o->module;
    }
    if (open != few)
        pl_drop(open);
    arena_reset(&p->scratch, mark);
    return done;
}
static Term *plain_goal(Pl *p, Term *t, PlInside *in, void *whole) {
    (void)in;
    if (pl_tag(t) == VARIABLE)
        return unary(p, "call", t);
    if (pl_tag(t) == PL_NULLARY)
        return pl_named(p, pl_name(t), 0);
    if (pl_callable(t))
        return t;
    pl_type(p, "callable", whole);
    return NULL;
}
/* The goals of a call, or of the body of a CLAUSE that runs in the module
 * CONTEXT. An error names the WHOLE of them. */
typedef struct {
    Term *whole, *clause;
    Name context;
    PlMap once; /* the variables that occur once in the clause */
    size_t repeated;
    bool counted, guards; /* $/0 is among the goals */
    bool reverse; /* reflection can put a variable on the left */
} Body;
static bool never_bound(Pl *p, Body *b, Term *v) {
    if (b->clause && !b->counted) {
        size_t n;
        Term **vars = pl_singletons(p, b->clause, &n, &b->repeated);
        for (size_t i = 0; i < n; ++i)
            pl_remember(p, &b->once, vars[i], b);
        pl_drop(vars);
        b->counted = true;
    }
    return pl_lookup(&b->once, v) != NULL;
}
/* Something in the body is no goal. The error names the whole, or misses the
 * module or the goal that the whole should have. */
static Term *no_body(Pl *p, const Body *b) {
    if (pl_tag(b->whole) == VARIABLE || has(b->whole, ":", 2))
        pl_instantiation(p);
    else
        pl_type(p, "callable", b->whole);
    return NULL;
}
/* SWI-Prolog compiles what \+/1, $/1 and a qualifier hold with the rest of the
 * body: a variable there is called, unless nothing can bind it, and what is no
 * goal is an error before anything runs. A qualifier goes to the goals, where
 * a module that is still a variable needs a call/1. */
static Term *body_goal(Pl *p, Term *t, PlInside *in, void *data) {
    Body *b = data;
    if (has(t, ":", 2)) {
        Term *by = arg(t, 0);
        if (pl_tag(by) == VARIABLE ? never_bound(p, b, by) : !is_atom(by)) {
            pl_type(p, "module", by);
            return NULL;
        }
        *in = (PlInside){by, 2};
        return t;
    }
    Term *module = in->module;
    if (pl_tag(t) == VARIABLE)
        return never_bound(p, b, t) ? no_body(p, b)
                                    : unary(p, "call", module ? binary(p, ":", module, t) : t);
    if (pl_tag(t) == PL_NULLARY)
        t = pl_named(p, pl_name(t), 0);
    if (!pl_callable(t))
        return no_body(p, b);
    if (!pl_procedure_arity(p, pl_arity(t)))
        return NULL;
    Op op = pl_name_opcode(p, pl_name(t), pl_arity(t));
    b->guards |= op == DETERMINE_REST;
    if (b->clause && op == UNIFY) {
        /* Count uses in the original clause once. Eliminating a private
         * equation cannot make its other operand private in this pass.
         * A call's data arguments never reach this goal visitor. */
        Term *x = arg(t, 0), *y = arg(t, 1);
        if ((pl_tag(x) == VARIABLE && (never_bound(p, b, x) || x == y)) ||
            (pl_tag(y) == VARIABLE && never_bound(p, b, y)))
            return atom(p, "true");
        if (pl_tag(x) != VARIABLE && pl_tag(y) == VARIABLE)
            b->reverse = true;
    }
    in->goals = op == NEGATE || op == DETERMINE;
    if (!module || pl_in_place(op))
        return t;
    if (pl_tag(module) == VARIABLE)
        return unary(p, "call", binary(p, ":", module, t));
    bool here = b->clause && !strcmp(pl_name(module), b->context ? b->context : "user");
    return here ? t : binary(p, ":", module, t);
}
static Term *body_goals(Pl *p, Body *b, Term *t) {
    PlRound round = {0};
    while (has(b->whole, ":", 2) && is_atom(arg(b->whole, 0)))
        if (pl_comes_back(&round, b->whole = arg(b->whole, 1)))
            break;
    return pl_map_goals(p, t, body_goal, b, b->clause);
}
/* Freeze goal positions when a clause or meta-call is entered. A variable
 * already bound to ! is a cut here. A variable bound later is an implicit
 * call/1, with its own cut boundary. Ordinary predicate arguments stay shared. */
Term *pl_goal_term(Pl *p, Term *t) {
    t = deref(t);
    return pl_swi(p) ? body_goals(p, &(Body){.whole = t}, t)
                     : pl_map_goals(p, t, plain_goal, t, false);
}

const Name pl_neck_names[] = {[PL_UNIFIES] = ":-", [PL_MATCHES] = "=>", [PL_GUARDED] = "?=>"};
PlSplit pl_split(const Pl *p, Term *clause) {
    for (unsigned neck = PL_UNIFIES; neck <= (pl_swi(p) ? PL_GUARDED : PL_UNIFIES); ++neck)
        if (has(clause, pl_neck_names[neck], 2)) {
            Term *head = arg(clause, 0), *body = arg(clause, 1);
            if (neck == PL_MATCHES && has(head, ",", 2))
                return (PlSplit){PL_GUARDED, arg(head, 0), arg(head, 1), body};
            return (PlSplit){neck, head, NULL, body};
        }
    return (PlSplit){PL_UNIFIES, clause, NULL, NULL};
}
static Term *own_copy(Pl *p, Term *t) {
    Term *copy = pl_named(p, pl_name(t), pl_arity(t));
    pl_fill(copy, 0, pl_children(t), pl_arity(t));
    return copy;
}
static Term *before(Pl *p, Term *goal, Term *rest) {
    return rest ? binary(p, ",", goal, rest) : goal;
}
/* While the GOALS of a guarded rule begin with unifications, those of an
 * argument with a term say what the call has to look like. The first one of
 * each argument goes to the pattern, and to the head if nothing else needs
 * the argument as a whole. If something does, the unification stays in front
 * of the goals for whoever reads the clause. SHOWN counts those. */
static Term *take_patterns(Pl *p, PlParts *parts, Term *goals, size_t *shown) {
    typedef struct {
        Term *variable, *pattern;
        unsigned at;
    } Taken;
    Taken *taken = NULL;
    Term **todo = NULL, **kept = NULL, *rest = NULL;
    size_t count = 0, space = 0, n = 0, cap = 0, stay = 0, room = 0;
    PlMap places = {0}, seen = {0};
    for (unsigned i = pl_arity(parts->head); i--;)
        if (pl_tag(arg(parts->head, i)) == VARIABLE)
            pl_remember(p, &places, arg(parts->head, i), (void *)(uintptr_t)(i + 1));
    PUSH_TEMP(todo, n, cap, goals);
    while (n) {
        Term *goal = deref(todo[n - 1]);
        if (has(goal, ",", 2) && pl_first_visit(p, &seen, goal, NULL)) {
            todo[n - 1] = arg(goal, 1);
            PUSH_TEMP(todo, n, cap, arg(goal, 0));
            continue;
        }
        bool equation = has(goal, "=", 2);
        if (!equation && !has(goal, "true", 0))
            break;
        --n;
        Term *v = equation ? arg(goal, 0) : goal, *t = equation ? arg(goal, 1) : goal;
        if (pl_tag(v) != VARIABLE) {
            Term *other = v;
            v = t;
            t = other;
        }
        uintptr_t place = pl_tag(v) == VARIABLE && pl_tag(t) != VARIABLE
                              ? (uintptr_t)pl_lookup(&places, v) : 0;
        if (place) {
            PUSH_TEMP(taken, count, space, ((Taken){v, t, (unsigned)place - 1}));
            pl_remember(p, &places, v, NULL);
        } else
            PUSH_TEMP(kept, stay, room, goal);
    }
    for (size_t i = 0; i < n; ++i)
        rest = before(p, todo[i], rest);
    while (stay)
        rest = before(p, kept[--stay], rest);
    if (count) {
        if (!rest)
            rest = atom(p, "true");
        Term *head = own_copy(p, parts->head), *match = own_copy(p, parts->head), *others = rest;
        for (size_t i = 0; i < count; ++i) {
            *pl_arg_slot(head, taken[i].at) = atom(p, "true");
            others = binary(p, ",", taken[i].pattern, others);
        }
        size_t used;
        Term **needed = pl_vars(p, binary(p, ",", head, others), &used);
        PlMap elsewhere = {0};
        for (size_t i = 0; i < used; ++i)
            pl_remember(p, &elsewhere, needed[i], needed[i]);
        pl_drop(needed);
        while (count) {
            Taken t = taken[--count];
            bool whole = pl_lookup(&elsewhere, t.variable);
            *pl_arg_slot(match, t.at) = t.pattern;
            *pl_arg_slot(head, t.at) = whole ? t.variable : t.pattern;
            if (whole) {
                rest = binary(p, ",", binary(p, "=", t.variable, t.pattern), rest);
                ++*shown;
            }
        }
        parts->head = head;
        parts->match = *shown ? match : head;
    }
    pl_drop(taken);
    pl_drop(todo);
    pl_drop(kept);
    return rest;
}
static Clause *install(Pl *p, Arena *pool, Pred *pred, const PlParts *parts, bool front,
                       bool local, uint64_t scope) {
    size_t start = pool->live_bytes;
    Clause *c = pl_alloc(pool, local ? sizeof(PlLocalClause) : sizeof(*c));
    if (local) {
        c->local = true;
        ((PlLocalClause *)c)->scope = scope;
    }
    c->owner = pred;
    compile_clause(p, pool, c, parts);
    const Term *pattern = pl_pattern(c);
    c->bytes = pool->live_bytes - start;
    /* A table of facts can have many columns that no call ever binds.
     * Rules may need their constructor keys before the first call. */
    if ((pred->dynamic || (c->code == &p->fact && !c->slots)) && pred->arity &&
        !pred->columns && !pred->all.count && !pred->index.capacity)
        pred->columns = pl_alloc(pool, pred->arity * sizeof(*pred->columns));
    link_clause(p, pool, &pred->all, c, front);
    if (pred->projection) {
        uint64_t k = part_key(pred->projection->path, pl_pattern(c));
        link_clause(p, pool, chain(&pred->projection->index, k, pool), c, front);
    }
    if (pred->joint)
        link_joint(p, pool, pred, pred->joint, c, front);
    uint32_t budget = shape_budget(c);
    for (unsigned i = 0; i < pl_arity(pattern); i++) {
        Term *field = raw_arg(pattern, i);
        if (pl_tag(field) != VARIABLE || (!i && c->body_key)) {
            pred->rigid_columns |= column_bit(i);
            c->forms |= pl_column(i);
            if (!i && c->body_key && pl_arity(pl_first_shape(c)))
                c->parts |= pl_column(0);
            for (unsigned k = 0; k < pl_arity(field); ++k)
                if (pl_tag(raw_arg(field, k)) != VARIABLE) {
                    c->parts |= pl_column(i);
                    break;
                }
        }
        Postings *index = &pred->index;
        if (pred->columns) {
            PlColumn *col = &pred->columns[i];
            if (col->observed && !cetta_projection_retained(col->observed, pred->all.count))
                *col = (PlColumn){0};
            index = col->observed ? &col->index : NULL;
        }
        if (index)
            link_column(p, pred, pool, index, i, field, c, front, &budget);
    }
    return c;
}

/* The head is available even for a retraction or an edit undone by a
 * transaction. A change to the definition itself affects every call. */
static void revise(Pl *p, Pred *pred, const Clause *c, uint64_t generation, PlEditScope scope) {
    pred->revision = generation;
    pred->reads_classified = false;
    pred->columns_classified = false;
    if (pred->dynamic && (scope == PL_DIRECT_EDIT || scope == PL_PUBLISHED_EDIT))
        pl_module_changed(p, pred, generation, c && c->died == UINT64_MAX);
    if (pred->readers || (p->transactions && (pred->source_modes || (pred->kept & PL_CURRENT))))
        pl_table_source_changed(p, pred, c, scope);
}
static void expire(Pl *p, Clause *c, uint64_t generation) {
    c->died = generation;
    if (c->code != &p->fact)
        c->owner->rules--;
    p->retired_clauses++;
    p->retired_bytes += c->bytes;
    p->live_movable -= c->owner->movable;
}

/* Repack the list of owned identities only when it would grow. A
 * transaction may still restore an erased occurrence. Its identity
 * remains needed until the transaction has settled. */
static void reserve_local_row(Pl *p) {
    PlOwnedRows *o = &p->owned;
    if (o->count < o->capacity)
        return;
    size_t kept = 0;
    for (size_t i = 0; i < o->count; ++i) {
        Clause *c = pl_live(p, o->births[i]);
        if (c && c->died == UINT64_MAX)
            o->births[kept++] = c->born;
    }
    o->count = kept;
    if (kept >= o->capacity / 2)
        o->births = pl_grow(o->births, &o->capacity, sizeof(*o->births), false);
}

void pl_release_local_rows(Pl *p) {
    PlOwnedRows *o = &p->owned;
    for (size_t i = 0; i < o->count; ++i) {
        Clause *c = pl_live(p, o->births[i]);
        if (!c)
            continue;
        assert(c->local && pl_accessible(c, o->scope));
        if (c->died == UINT64_MAX) {
            expire(p, c, ++p->generation);
            revise(p, c->owner, c, p->generation, PL_PRIVATE_EDIT);
        }
        pl_publish_retirement(p, c);
    }
    free(o->births);
    *o = (PlOwnedRows){0};
}

/* Each invocation pins its own generation inside the transaction's
 * fixed public revision. The first change for an identity also holds
 * its local retirement stamp. A retry never scans the undo log. */
bool pl_transaction_visible(const PlJournal *j, const Clause *c, uint64_t time) {
    if (c->born > time || c->died <= j->base)
        return false;
    bool committed = c->published <= j->base;
    uint32_t first;
    if (!j->count || !cetta_u64_index_find(&j->touched, c->born, &first))
        return committed;
    const PlChange *edit = &j->items[first];
    return (committed || (edit->kind == PL_CHANGE_ADDED && time < c->died)) &&
           (!edit->retired || time < edit->retired);
}

/* Reserve all storage before the change. A refused insertion can leave
 * a gap in the sequence of identities but cannot publish a partial row. */
static PlChange *change(PlJournal *j, Clause *c) {
    if (j->count >= UINT32_MAX)
        pl_exhausted();
    if (j->count == j->capacity)
        j->items = pl_grow(j->items, &j->capacity, sizeof(*j->items), false);
    uint32_t first;
    if (!cetta_u64_index_find(&j->touched, c->born, &first)) {
        first = (uint32_t)j->count;
        if (cetta_u64_index_insert(&j->touched, c->born, first) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
            pl_exhausted();
    }
    PlChange *edit = &j->items[j->count++];
    *edit = (PlChange){.row = c, .first = first, .previous = j->top, .watched = c->owner->watched};
    j->top = (uint32_t)j->count;
    return edit;
}

void pl_retire(Pl *p, Clause *c, uint64_t generation) {
    PlJournal *j = &p->journal;
    if (j->depth && !(c->owner->marks & PL_NOT_UNDONE)) {
        uint32_t first;
        if (cetta_u64_index_find(&j->touched, c->born, &first) && j->items[first].retired)
            return;
        PlChange *edit = change(j, c);
        PlChange *initial = &j->items[edit->first];
        initial->retired = generation;
        edit->kind = PL_CHANGE_ERASED;
        /* If both writes belong to this savepoint there is no enclosing
         * branch that can restore the reference. An older invocation can
         * still read the row until its private retirement stamp. */
        if (initial->kind == PL_CHANGE_ADDED && edit->first >= j->start &&
            c->died == UINT64_MAX) {
            expire(p, c, generation);
            pl_publish_retirement(p, c);
        }
        revise(p, c->owner, c, generation, PL_PRIVATE_RETRACT);
    } else if (c->died == UINT64_MAX) {
        if (p->transactions) {
            expire(p, c, generation);
            pl_publish_retirement(p, c);
        } else {
            pl_unpublish(p, c);
            expire(p, c, generation);
        }
        revise(p, c->owner, c, generation, PL_DIRECT_EDIT);
    }
}

void pl_host_retire(Pl *p, Clause *c) {
    if (pl_committed(c)) {
        expire(p, c, ++p->generation);
        revise(p, c->owner, c, p->generation, PL_DIRECT_EDIT);
        pl_publish_retirement(p, c);
    }
}

/* Nested success keeps the delta. Undo only the edits of this owner.
 * Publish the outermost delta over the current committed store, in one
 * generation. Readers opened during the transaction keep their old
 * answer even when an already reserved row has just become public. */
void pl_end_transaction(Pl *p, size_t start, bool commit) {
    PlJournal *j = &p->journal;
    if (p->views)
        pl_finish_views(p, j->depth, commit && j->depth > 1);
    bool outer = !--j->depth;
    if (outer) {
        --p->transactions;
        pl_refresh_sources(p, false);
    }
    if (commit && !outer)
        return;
    if (j->top > start)
        ++p->generation;
    /* Skip whole rolled-back subtransactions on later unwinds. */
    while (j->top > start) {
        PlChange *edit = &j->items[j->top - 1];
        j->top = edit->previous;
        Clause *c = edit->row;
        if (edit->kind == PL_CHANGE_UNDONE)
            continue;
        if (commit) {
            if (c->died != UINT64_MAX)
                continue;
            if (edit->kind == PL_CHANGE_ADDED)
                c->published = p->generation;
            else {
                expire(p, c, p->generation);
                pl_publish_retirement(p, c);
            }
            if (c->published != UINT64_MAX)
                revise(p, c->owner, c, p->generation, PL_PUBLISHED_EDIT);
        } else {
            if (edit->kind == PL_CHANGE_ERASED)
                j->items[edit->first].retired = 0;
            else if (c->died == UINT64_MAX) {
                expire(p, c, c->born);
                c->owner->matches = edit->matched;
                pl_publish_retirement(p, c);
            }
            PlEditScope undone = edit->kind == PL_CHANGE_ADDED ? PL_UNDO_ADDITION
                                                               : PL_UNDO_RETRACTION;
            edit->kind = PL_CHANGE_UNDONE;
            revise(p, c->owner, c, p->generation, undone);
        }
    }
    if (p->tables)
        pl_settle_table_edits(p, start, commit);
    if (outer) {
        cetta_u64_index_free(&j->touched);
        j->count = 0;
    }
}

void pl_dynamic(Pl *p, Pred *pred) {
    /* The default profile can declare an existing predicate dynamic. */
    if (!pred->movable)
        p->live_movable += pred->all.count;
    if (!pred->dynamic && pred->all.count) /* what was derived from its clauses is out of date */
        revise(p, pred, NULL, ++p->generation, PL_DIRECT_EDIT);
    pred->dynamic = pred->movable = true;
}

static void clear_index(Pred *pred) {
    pred->all = (Chain){0};
    pred->index = (Postings){0};
    pred->columns = NULL;
    pred->projection = NULL;
    pred->joint = NULL;
    pred->rent = (CettaProjectionRent){0};
    pred->rigid_columns = pred->deep_columns = 0;
    pred->columns_classified = false;
    pred->deep_bound = 0;
}
void pl_abolish(Pl *p, Pred *pred) {
    if (pred->tabled)
        pl_table_forget(p, pred);
    uint64_t died = ++p->generation;
    /* Abolishing a predicate is a definition change. The declaration
     * and all of its clauses disappear even on transaction rollback. */
    for (Link *i = pred->all.first; i; i = i->next) {
        Clause *c = i->clause;
        if (c->died == UINT64_MAX) {
            pl_unpublish(p, c);
            expire(p, c, died);
        }
    }
    revise(p, pred, NULL, died, PL_DIRECT_EDIT);
    clear_index(pred);
    if (pl_swi(p) && pred->builtin && pred->defined && !pred->protected)
        pred->local_name = true;
    pred->system_link = false;
    pred->system_definition = false;
    pred->table_closure = NULL;
    pred->limits = NULL;
    pred->declarations = NULL;
    pred->uses = NULL;
    pred->meta_arguments = 0;
    pred->modes = NULL;
    pred->outputs = 0;
    pred->defined = pred->dynamic = pred->movable = pred->sourced = pred->multifile = false;
    pred->nonterminal = pred->discontiguous = pred->matches = pred->watched = pred->clausable = false;
    pred->quasi_syntax = false;
    pred->marks = pred->kept = pred->source_modes = 0;
    pl_enclose(pred);
}

/* The predicate is itself again. */
void pl_unwrap(Pred *pred) {
    if (pred->wrapping) {
        arena_free(&pred->wrapping->store);
        free(pred->wrapping);
    }
    pred->wrapping = NULL;
    pl_enclose(pred);
}

static void free_store(ClauseStore *store) {
    arena_free(&store->arena);
    free(store);
}

/* After the return to a state of EPOCH nothing refers to a store that was
 * built later, except the current one. */
void pl_release_older(Pl *p, uint64_t epoch) {
    ClauseStore *current = p->clauses;
    if (!current->older)
        return;
    epoch = pl_work_epoch(p, epoch);
    while (current->older && current->older->epoch > epoch) {
        ClauseStore *unused = current->older;
        current->older = unused->older;
        free_store(unused);
    }
}

/* A collection asks this for all code and every cursor it keeps. */
uint64_t pl_clause_epoch(Pl *p, const void *at) {
    for (ClauseStore *store = p->clauses; store; store = store->older)
        if (arena_owns_ptr(&store->arena, at)) {
            store->read = true;
            return store->epoch;
        }
    return 0;
}
/* Rollback frees stores from the newest on. One between two stores in use
 * goes when the search has moved out of it and no other job can need it. */
void pl_release_unread(Pl *p) {
    uint64_t held = pl_work_epoch(p, 0);
    p->clauses->read = false;
    for (ClauseStore **at = &p->clauses->older; *at;) {
        ClauseStore *store = *at;
        if (store->read || store->epoch <= held) {
            store->read = false;
            at = &store->older;
        } else {
            *at = store->older;
            free_store(store);
        }
    }
}

void pl_discard_build(Pl *p) {
    if (p->building) {
        free_store(p->building);
        p->building = NULL;
    }
}
static void rebuild_clauses(Pl *, void *);
void pl_collect_clauses(Pl *p, uint64_t epoch) {
    if (p->views)
        pl_sweep_views(p, false);
    if ((!p->retired_clauses && !pl_saved_syntax(p)) || p->transactions)
        return;
    pl_collection_turn(p, rebuild_clauses, &epoch);
}

/* How many arguments of predicates, or groups of them, have an index now. */
size_t pl_clause_indexes(const Pl *p) {
    size_t n = 0;
    for (const Pred *pred = p->predicates.first; pred; pred = pred->later) {
        n += pred->joint && pred->joint->capacity;
        for (unsigned i = 0; pred->columns && i < pred->arity; ++i)
            n += pred->columns[i].index.capacity > 0;
    }
    return n;
}
/* Build indexes privately. A failed allocation must not publish half a
 * predicate or strand a cursor on storage that is about to be retired. */
static void rebuild_clauses(Pl *p, void *state) {
    double started = pl_thread_cputime();
    size_t retired = p->retired_clauses, indexes = pl_clause_indexes(p);
    uint64_t epoch = pl_work_epoch(p, *(uint64_t *)state);
    pl_flush_retired(p);
    ClauseStore *old = p->clauses;
    ClauseStore *next = malloc(sizeof(*next));
    if (!next)
        return;
    if (!arena_try_init_detached(&next->arena)) {
        free(next);
        return;
    }
    p->building = next;
    next->paths = NULL;
    next->read = false;
    next->epoch = old->epoch + 1;
    next->older = epoch == old->epoch ? old : old->older;
    typedef struct Rebuild {
        struct Rebuild *next;
        Pred *target, value;
    } Rebuild;
    Rebuild *built = NULL;
    ArenaMark temp = arena_mark(p->heap);
    for (Pred *pred = p->predicates.first; pred; pred = pred->later) {
        if (!pred->movable)
            continue;
        Rebuild *row = pl_alloc(p->heap, sizeof(*row));
        row->target = pred;
        if (pred->dynamic && pred->arity)
            row->value.columns = pl_alloc(&next->arena, pred->arity * sizeof(*pred->columns));
        if (pred->joint) {
            row->value.rent = pred->rent;
            row->value.joint = pl_alloc(&next->arena, sizeof(Postings));
        }
        row->next = built;
        built = row;
        for (Link *link = pred->all.first; link; link = link->next) {
            Clause *c = link->clause;
            if (c->died != UINT64_MAX)
                continue;
            ArenaMark m = arena_mark(p->heap);
            PlParts parts = {c->neck, c->head, pl_pattern(c), c->body, c->code->term,
                             c->body_key, c->entry_tests, c->source_slots};
            Clause *fresh = install(p, &next->arena, &row->value, &parts, false,
                                    c->local, c->local ? ((PlLocalClause *)c)->scope : 0);
            fresh->owner = pred;
            fresh->source = c->source;
            fresh->context = c->context;
            fresh->initial = c->initial;
            fresh->front = c->front;
            fresh->published = c->published;
            fresh->born = c->born;
            fresh->died = UINT64_MAX;
            arena_reset(p->heap, m);
        }
    }
    ArenaMark mark = arena_mark(&p->scratch);
    PlMap saved = {0};
    pl_copy_references(p, &next->arena, &saved);
    for (Rebuild *row = built; row; row = row->next) {
        for (Link *i = row->value.all.first; i; i = i->next)
            pl_relocate(p, i->clause);
        row->target->all = row->value.all;
        row->target->index = row->value.index;
        row->target->columns = row->value.columns;
        row->target->rigid_columns = row->value.rigid_columns;
        row->target->deep_columns = row->value.deep_columns;
        row->target->columns_classified = false;
        row->target->projection = row->value.projection;
        row->target->joint = row->value.joint;
        row->target->deep_bound = row->value.deep_bound;
    }
    pl_move_references(p, &saved);
    arena_reset(&p->scratch, mark);
    arena_reset(p->heap, temp);
    p->statistics.clause_sweeps++;
    p->statistics.clauses_freed += retired;
    p->statistics.indexes_dropped += indexes;
    p->statistics.clearing += pl_thread_cputime() - started;
    p->retired_clauses = p->retired_bytes = 0;
    p->clauses = next;
    p->building = NULL;
    if (next->older != old)
        free_store(old);
    if (p->owns_domain)
        term_universe_collect_at_safe_point(cetta_term_domain_universe(p->domain), NULL);
}

/* A protected built-in cannot be defined. Neither can a predicate this
 * module imports or is promised by a file, unless it is a weak import: that
 * one gives way to the local definition with a warning, as in SWI-Prolog. */
Pred *pl_definition(Pl *p, Name module, Name name, unsigned arity) {
    Pred *pred = pl_pred_in(p, module, name, arity, true);
    if (pred->imported) {
        const Pred *from = pl_effective_pred(pred);
        if (!pred->weak) {
            pl_permission(p, "redefine",
                          pl_is_system(p, from->module) ? "built_in_procedure" : "imported_procedure",
                          pl_owner_indicator(p, from));
            return NULL;
        }
        pl_weak_import(p, module, name, arity, from->module);
        pl_drop_import(p, pred);
    }
    if (pred->protected) {
        pl_permission(p, "modify", "static_procedure", pl_indicator(p, name, arity));
        return NULL;
    }
    if (pred->system_link) {
        pl_permission(p, "redefine", "built_in_procedure", pl_indicator(p, name, arity));
        return NULL;
    }
    if (pred->promised && !pred->defined) {
        pl_permission(p, "redefine", "imported_procedure", pl_owner_indicator(p, pred));
        return NULL;
    }
    return pred;
}

/* A reload owns the clauses of this file alone. Keep each predicate's
 * unchanged prefix (including duplicate occurrences and their references).
 * The saved identities survive a collection while a directive runs. */
typedef struct {
    uint64_t birth, confirmed;
    size_t cursor, end;
    bool changed;
} Original;
typedef struct PlReload {
    CettaU64Index predicates, positions;
    Original *rows;
    size_t count, capacity, originals;
    uint64_t opened;
    bool settled;
} Reload;

static void record_source_row(Reload *r, uint64_t birth, uint64_t confirmed) {
    if (r->count >= UINT32_MAX || cetta_u64_index_insert(&r->positions, birth,
            (uint32_t)r->count) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        pl_exhausted();
    PUSH(r->rows, r->count, r->capacity, ((Original){.birth = birth, .confirmed = confirmed}));
}

void pl_begin_reload(Pl *p, Name file) {
    Reload *r = p->reload = calloc(1, sizeof(*r));
    if (!r) pl_exhausted();
    r->opened = ++p->generation;
    for (Pred *pred = p->predicates.first; pred; pred = pred->later) {
        size_t start = r->count;
        for (Link *link = pred->all.first; link; link = link->next) {
            Clause *c = link->clause;
            if (c->source && c->source->file == file && pl_committed(c))
                record_source_row(r, c->born, 0);
        }
        if (r->count == start) continue;
        if (start >= UINT32_MAX || cetta_u64_index_insert(&r->predicates,
                (uintptr_t)pred, start) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
            pl_exhausted();
        r->rows[start].cursor = start;
        r->rows[start].end = r->count;
    }
    r->originals = r->count;
}

/* During expansion a read of this text sees only the prefix already
 * read in this pass. An earlier reader keeps its entry generation.
 * The birth names an occurrence across storage relocation. */
bool pl_reload_visible(const Reload *r, const Clause *c, uint64_t time, bool visible) {
    uint32_t i;
    if (time < r->opened || r->settled || !cetta_u64_index_find(&r->positions, c->born, &i))
        return visible;
    if (i >= r->originals)
        return c->born <= time && time < c->died;
    return visible && r->rows[i].confirmed && r->rows[i].confirmed <= time;
}

bool pl_reload_declared(const Pl *p, const Pred *pred) {
    uint32_t i;
    if (pred->dynamic || pred->discontiguous || pred->multifile ||
        !cetta_u64_index_find(&p->reload->predicates, (uintptr_t)pred, &i))
        return true;
    for (const Link *l = pred->all.first; l; l = l->next)
        if (pl_present(p, l->clause))
            return true;
    return false;
}

/* The text of C has it no longer. */
static void retire_loaded(Pl *p, Clause *c) {
    Pred *owner = c->owner;
    if (owner->dynamic) {
        pl_host_retire(p, c);
        return;
    }
    pl_unpublish(p, c);
    c->died = ++p->generation;
    revise(p, owner, c, c->died, PL_DIRECT_EDIT);
    p->live_movable -= owner->movable;
    if (c->code != &p->fact)
        --owner->rules;
}
/* All clauses of a text and of what it includes. A static predicate goes with
 * the last of its clauses, unless it is declared for several places. */
void pl_unload_clauses(Pl *p, Name unit) {
    for (Pred *pred = p->predicates.first; pred; pred = pred->later) {
        size_t of_text = 0, others = 0;
        for (Link *l = pred->all.first; l; l = l->next)
            if (l->clause->died == UINT64_MAX)
                ++*(l->clause->source && l->clause->source->unit == unit ? &of_text : &others);
        if (!of_text)
            continue;
        if (!others && !pred->dynamic && !pred->multifile && !pred->discontiguous) {
            pl_abolish(p, pred);
            continue;
        }
        for (Link *l = pred->all.first, *next; l; l = next) {
            next = l->next;
            if (l->clause->died == UINT64_MAX && l->clause->source &&
                l->clause->source->unit == unit)
                retire_loaded(p, l->clause);
        }
        if (!pred->dynamic)
            pl_trim_retired(p, &pred->all);
    }
}

static void retire_suffix(Pl *p, Original *run, uint64_t publication) {
    Pred *owner = NULL;
    while (run->cursor < run->end) {
        Clause *c = pl_live(p, p->reload->rows[run->cursor++].birth);
        if (!c || c->died != UINT64_MAX) continue;
        owner = c->owner;
        expire(p, c, publication);
        pl_publish_retirement(p, c);
        revise(p, owner, c, publication, PL_DIRECT_EDIT);
    }
    if (owner && !owner->dynamic) {
        pl_trim_retired(p, &owner->all);
        if (!owner->all.first && !owner->multifile)
            owner->defined = false;
    }
}

static bool retain_original(Pl *p, Pred *pred, const PlParts *parts) {
    uint32_t at;
    if (!cetta_u64_index_find(&p->reload->predicates, (uintptr_t)pred, &at))
        return false;
    Original *run = &p->reload->rows[at];
    if (run->changed || run->cursor == run->end)
        return false;
    Clause *c = pl_live(p, p->reload->rows[run->cursor].birth);
    if (c && c->died == UINT64_MAX && c->neck == parts->neck &&
        c->source_slots == parts->source_slots &&
        pl_host_variant(p, binary(p, ":-", parts->head, parts->body),
                        binary(p, ":-", c->head, c->body))) {
        /* Reconsultation can move an unchanged occurrence. Its
         * references still observe the original identity. */
        c->source->line = p->source_line;
        c->source->unit = p->source_unit;
        p->reload->rows[run->cursor++].confirmed = ++p->generation;
        return true;
    }
    run->changed = true;
    return false;
}

/* Private clause occurrences already have their final positions. At
 * end of file give the replacement and retirement the same public
 * instant. Readers already in flight retain the preceding edition. */
void pl_finish_reload(Pl *p) {
    Reload *r = p->reload;
    if (!r || r->settled)
        return;
    uint64_t publication = ++p->generation;
    for (size_t i = 0; i < r->originals; i = r->rows[i].end)
        retire_suffix(p, &r->rows[i], publication);
    for (size_t i = r->originals; i < r->count; ++i) {
        Clause *c = pl_live(p, r->rows[i].birth);
        if (c && c->died == UINT64_MAX) {
            c->published = publication;
            revise(p, c->owner, c, publication, PL_PUBLISHED_EDIT);
        }
    }
    r->settled = true;
}

void pl_release_reload(Pl *p) {
    Reload *r = p->reload;
    if (!r) return;
    if (!r->settled) {
        /* Dropping a suspended directive cannot leave unowned rows. */
        for (size_t i = r->originals; i < r->count; ++i) {
            Clause *c = pl_live(p, r->rows[i].birth);
            if (c && c->published == UINT64_MAX && c->died == UINT64_MAX) {
                expire(p, c, c->born);
                pl_publish_retirement(p, c);
                revise(p, c->owner, c, p->generation, PL_UNDO_ADDITION);
            }
        }
    }
    cetta_u64_index_free(&r->predicates);
    cetta_u64_index_free(&r->positions);
    free(r->rows);
    free(r);
}

/* What user or the system defines is named without the module. */
Term *pl_owner_indicator(Pl *p, const Pred *pred) {
    Term *id = pl_indicator(p, pred->name, pred->arity);
    bool named = pred->module && !pred->protected && !pl_is_system(p, pred->module);
    return named ? binary(p, ":", atom(p, pred->module), id) : id;
}

/* Runtime updates follow the local import, even when the owner has
 * no remaining rows. Only a source definition overrides a weak import. */
Pred *pl_writable_predicate(Pl *p, Name module, Name name, unsigned arity) {
    if (!pl_procedure_arity(p, arity))
        return NULL;
    Pred *pred = pl_effective_pred(pl_pred_in(p, module, name, arity, true));
    if (pred->protected || pred->system_link || (pred->defined && !pred->dynamic)) {
        pl_permission(p, "modify", "static_procedure", pl_owner_indicator(p, pred));
        return NULL;
    }
    return pred;
}

static bool has_clauses(const Pred *pred) {
    for (const Link *l = pred->all.first; l; l = l->next)
        if (l->clause->died == UINT64_MAX)
            return true;
    return false;
}

/* How often each variable comes in T, as far as the budget LEFT goes. */
static bool count_variables(Pl *p, PlMap *counts, Term *t, unsigned *left) {
    for (;; t = arg(t, pl_arity(t) - 1)) {
        t = deref(t);
        if (!*left)
            return false;
        --*left;
        if (pl_tag(t) == VARIABLE) {
            void **n = pl_entry(p, counts, t, NULL);
            *n = (void *)((uintptr_t)*n + 1);
        }
        if (!pl_arity(t))
            return true;
        for (unsigned i = 0; i + 1 < pl_arity(t); ++i)
            if (!count_variables(p, counts, arg(t, i), left))
                return false;
    }
}
static uintptr_t times(Pl *p, PlMap *counts, const Term *v) {
    return (uintptr_t)pl_lookup(counts, v);
}
/* The variables that stand for a term of the body while the clause is stored. */
typedef struct {
    Term *variables[32];
    unsigned count;
    bool prefix, empty;
} Moved;
/* What is left of GOAL when the HEAD has taken over its unifications, or NULL. After a goal
 * of another kind the later ones are no longer the FIRST of the body. */
static Term *left_in_body(Pl *p, Term *head, PlMap *counts, Term *goal, Moved *moved, bool *first) {
    enum { MOST = sizeof(moved->variables) / sizeof(*moved->variables) };
    goal = deref(goal);
    if (has(goal, ",", 2)) {
        Term *a = left_in_body(p, head, counts, arg(goal, 0), moved, first), *b = arg(goal, 1);
        if (*first)
            b = left_in_body(p, head, counts, b, moved, first);
        return a && b ? binary(p, ",", a, b) : a ? a : b;
    }
    if (has(goal, "true", 0))
        return goal;
    if (!has(goal, "=", 2) || moved->count == MOST) {
        *first = false;
        return goal;
    }
    for (unsigned side = 0; side < 2; ++side) {
        Term *v = arg(goal, side), *t = arg(goal, 1 - side);
        if (pl_tag(v) != VARIABLE)
            continue;
        for (unsigned i = 0; pl_tag(t) != VARIABLE && times(p, counts, v) == 2 && i < pl_arity(head); ++i)
            if (arg(head, i) == v) {
                moved->variables[moved->count++] = v;
                v->ref = t;
                return NULL;
            }
    }
    return goal;
}
/* The body of a clause of a predicate that is not dynamic yet. As in SWI-Prolog its head takes
 * over what the first goals unify with the variables that stand in it: p(X) :- X = f(Y), q(Y) is
 * p(f(Y)) :- q(Y). That is for a variable that comes nowhere else, and for a term, not for
 * another variable. */
static Term *without_first_unifications(Pl *p, Term *head, Term *body, Moved *moved) {
    enum { MOST = 10000 };
    Term *first = deref(body);
    while (has(first, ",", 2) || has(first, "true", 0)) {
        if (!pl_arity(first))
            break;
        first = arg(first, 0);
    }
    if (!has(first, "=", 2) && !has(first, "true", 0))
        return body;
    if (!pl_flag_atom(p, "optimise_unify") || strcmp(pl_flag_atom(p, "optimise_unify"), "true"))
        return body;
    ArenaMark before = arena_mark(&p->scratch);
    PlMap counts = {0};
    unsigned left = MOST;
    bool on = true;
    if (count_variables(p, &counts, head, &left) && count_variables(p, &counts, body, &left)) {
        moved->prefix = true;
        body = left_in_body(p, head, &counts, body, moved, &on);
        moved->empty = !body;
        body = body ? body : atom(p, "true");
    }
    arena_reset(&p->scratch, before);
    return body;
}

/* Only compiled goal positions are reconstructed. An equation inside
 * data or in the argument of a meta-call keeps its original spelling. */
static Term *show_equation(Pl *p, Term *t, PlInside *in, void *unused) {
    (void)unused;
    Op op = pl_opcode(p, t);
    in->goals = op == NEGATE || op == DETERMINE;
    if (op == UNIFY && pl_tag(arg(t, 0)) != VARIABLE && pl_tag(arg(t, 1)) == VARIABLE)
        return binary(p, "=", arg(t, 1), arg(t, 0));
    return t;
}

/* The first constructor test of each head variable belongs to the
 * head, in argument order. Other goals retain their relative order.
 * The displayed body can additionally have aliases for shared slots. */
static Term *initial_equations(Pl *p, PlParts *parts, const Moved *moved) {
    Term *head = parts->head, *body = parts->body;
    if (!pl_arity(head))
        return body;
    ArenaMark mark = arena_mark(&p->scratch);
    PlMap places = {0};
    for (unsigned i = pl_arity(head); i--;) {
        Term *v = arg(head, i);
        if (pl_tag(v) == VARIABLE)
            pl_remember(p, &places, v, (void *)(uintptr_t)(i + 1));
    }
    Term **selected = pl_alloc(&p->scratch, pl_arity(head) * sizeof(*selected));
    Term **other = NULL, *tail = moved->empty ? NULL : body;
    size_t kept = 0, room = 0;
    unsigned last = 0;
    bool changed = false;
    while (tail) {
        bool more = has(tail, ",", 2);
        Term *goal = more ? arg(tail, 0) : tail;
        bool equation = has(goal, "=", 2);
        if (!equation && !has(goal, "true", 0))
            break;
        bool reverse = equation && pl_tag(arg(goal, 0)) != VARIABLE;
        unsigned pos = equation && pl_tag(arg(goal, !reverse)) != VARIABLE
                     ? (unsigned)(uintptr_t)pl_lookup(&places, arg(goal, reverse)) : 0;
        if (pos && !selected[pos - 1]) {
            selected[pos - 1] = reverse ? binary(p, "=", arg(goal, 1), arg(goal, 0)) : goal;
            ++parts->entry_tests;
            changed |= reverse || kept || pos < last;
            last = pos;
        } else
            PUSH_TEMP(other, kept, room, goal);
        tail = more ? arg(tail, 1) : NULL;
    }
    parts->body_key = selected[0] != NULL;
    if (changed) {
        while (kept)
            tail = before(p, other[--kept], tail);
        body = tail;
        for (unsigned i = pl_arity(head); i--;)
            if (selected[i])
                body = before(p, selected[i], body);
        parts->goals = body;
        changed = false;
    }
    /* A later argument first encountered in an earlier lifted pattern
     * has an explicit alias in the reconstructed clause. It shares
     * that variable. No extra unification runs on a call. */
    for (unsigned i = 0; i + 1 < pl_arity(head); ++i) {
        Term *pattern = selected[i] ? arg(selected[i], 1) : NULL;
        if (!pattern && pl_tag(raw_arg(head, i)) == VARIABLE)
            for (unsigned j = 0; j < moved->count; ++j)
                if (raw_arg(head, i) == moved->variables[j]) {
                    pattern = arg(head, i);
                    break;
                }
        if (!pattern || !pl_arity(pattern))
            continue;
        size_t count;
        Term **vars = pl_vars(p, pattern, &count);
        for (size_t j = 0; j < count; ++j) {
            unsigned pos = (unsigned)(uintptr_t)pl_lookup(&places, vars[j]);
            if (pos > i + 1 && !selected[pos - 1]) {
                selected[pos - 1] = binary(p, "=", vars[j], vars[j]);
                changed = true;
            }
        }
        pl_drop(vars);
    }
    if (changed) {
        while (kept)
            tail = before(p, other[--kept], tail);
        for (unsigned i = pl_arity(head); i--;)
            if (selected[i])
                tail = before(p, selected[i], tail);
        body = tail;
    }
    pl_drop(other);
    arena_reset(&p->scratch, mark);
    return body;
}

static bool add(Pl *p, Term *source, bool front, PlInsertion insertion, Moved *moved) {
    bool dynamic = insertion != PL_SOURCE;
    p->added = NULL;
    source = deref(source);
    if (!pl_acyclic(p, source))
        return pl_error(p, "representation_error", "cyclic_term", NULL);
    /* M:(H :- B) sets the interpretation of both parts. In
     * (M:H :- B) only the head moves. The body keeps its caller. */
    Name context = NULL;
    if (pl_swi(p) && !(source = pl_strip_module_as(p, source, &context, "module")))
        return false;
    PlSplit given = pl_split(p, source);
    Term *head = given.head;
    Name module = context;
    if (pl_swi(p) && !(head = pl_strip_module_as(p, head, &module, "module")))
        return false;
    if (pl_tag(head) == PL_NULLARY)
        head = pl_named(p, pl_name(head), 0);
    if (!pl_callable(head))
        return pl_type(p, "callable", head);
    if (!pl_procedure_arity(p, pl_arity(head)))
        return false;
    PlParts parts = {given.neck, head, head, p->fact.term, p->fact.term, false, 0, 0};
    Body goals = {.clause = source, .context = context, .whole = given.body};
    if (given.guard)
        goals.whole = binary(p, ",", given.guard, binary(p, ",", atom(p, "!"), given.body));
    size_t shown = 0;
    if (given.body) {
        Term *body = goals.whole;
        if (given.neck == PL_GUARDED)
            body = take_patterns(p, &parts, body, &shown);
        body = pl_swi(p) ? body_goals(p, &goals, body) : pl_goal_term(p, body);
        if (!body)
            return false;
        if (pl_swi(p) && given.neck == PL_UNIFIES) {
            const Pred *known = pl_pred_in(p, module, pl_name(head), pl_arity(head), false);
            if (!known || !known->dynamic)
                body = without_first_unifications(p, head, body, moved);
        }
        if (goals.repeated > UINT32_MAX)
            pl_exhausted();
        parts.source_slots = (uint32_t)goals.repeated;
        parts.body = parts.goals = body;
        for (; shown; --shown)
            parts.goals = arg(parts.goals, 1);
    }
    Pred *pred = dynamic ? pl_writable_predicate(p, module, pl_name(head), pl_arity(head))
                         : pl_definition(p, module, pl_name(head), pl_arity(head));
    if (!pred)
        return false;
    if (moved->prefix && !dynamic && !pred->dynamic && context == pred->module)
        parts.body = initial_equations(p, &parts, moved);
    if (given.body && (context || pred->module)) {
        Name runs_in = context ? context : intern(p, "user");
        if (!(parts.goals = pl_module_body(p, runs_in, parts.goals)))
            return false;
        if (context != pred->module && !has(parts.body, "true", 0))
            parts.body = binary(p, ":", atom(p, runs_in), parts.body);
    }
    if (goals.guards)
        parts.goals = binary(p, ",", parts.goals, atom(p, PL_REST_END));
    if (pl_swi(p) && given.neck == PL_UNIFIES && given.body) {
        if (goals.reverse)
            parts.body = pl_map_goals(p, parts.body, show_equation, NULL, false);
        if (!parts.body)
            return false;
    }
    if (!dynamic && p->reload && retain_original(p, pred, &parts))
        return true;
    /* The clauses of a predicate are all of one kind. */
    bool matches = given.neck != PL_UNIFIES, matched = pred->matches;
    if (matches != matched && has_clauses(pred))
        return pl_permission(p, "assert", "procedure", pl_owner_indicator(p, pred));
    if (p->limits_programs &&
        !pl_program_space(p, pred, pl_term_size(p, source) * sizeof(Term *)))
        return false;
    bool local = (pred->marks & PL_THREAD_LOCAL) != 0;
    if (local && p->owned.scope)
        reserve_local_row(p);
    bool undone = insertion == PL_ASSERT && p->journal.depth && !(pred->marks & PL_NOT_UNDONE);
    if (dynamic)
        pl_dynamic(p, pred);
    /* Zero-initialized occurrences are invisible until every posting
     * has been installed and their lifetime is published below. */
    Arena *pool = pred->movable ? &p->clauses->arena : &p->db;
    Clause *c = install(p, pool, pred, &parts, front, local, p->owned.scope);
    c->context = context;
    if (!dynamic && p->source_origin && pl_swi(p)) {
        PlSourceSite *site = pl_raw(&p->db, sizeof(*site));
        *site = (PlSourceSite){p->source_origin, p->source_unit, p->source_line};
        c->source = site;
    }
    bool replacing = p->reload && c->source;
    PlEditScope scope = undone || replacing ? PL_PRIVATE_EDIT : PL_DIRECT_EDIT;
    if (pred->readers && (pred->source_modes & PL_MONOTONIC))
        pl_reserve_table_additions(p, pred, c, scope);
    c->born = ++p->generation;
    c->published = undone || replacing ? UINT64_MAX : c->born;
    if (replacing)
        record_source_row(p->reload, c->born, c->born);
    c->front = front;
    PlChange *edit = undone ? change(&p->journal, c) : NULL;
    pl_publish(p, c);
    if (local && p->owned.scope)
        p->owned.births[p->owned.count++] = c->born;
    pl_define(p, pred);
    pred->matches = matches;
    p->live_movable += pred->movable;
    if (c->code != &p->fact)
        pred->rules++;
    c->died = UINT64_MAX;
    revise(p, pred, c, p->generation, scope);
    if (edit) {
        edit->kind = PL_CHANGE_ADDED;
        edit->matched = matched;
    }
    p->added = c;
    return true;
}
bool pl_add(Pl *p, Term *source, bool front, PlInsertion insertion) {
    Moved moved = {.count = 0};
    bool ok = add(p, source, front, insertion, &moved);
    while (moved.count)
        moved.variables[--moved.count]->ref = NULL;
    return ok;
}

typedef struct {
    CettaU64Index seen;
    Pred **predicates;
    size_t count, capacity;
} Reachable;

static bool enqueue(Reachable *work, Pred *pred) {
    if (!pred || !pred->defined)
        return false;
    switch (cetta_u64_index_insert(&work->seen, (uintptr_t)pred, 0)) {
    case CETTA_GSLT_U32_INDEX_INSERTED_V1:
        PUSH(work->predicates, work->count, work->capacity, pred);
        return true;
    case CETTA_GSLT_U32_INDEX_DUPLICATE_V1: return true;
    default: return false;
    }
}
static bool dependencies(Pl *p, Reachable *work, Term *body) {
    if (has(body, "true", 0))
        return true;
    if (has(body, ",", 2)) {
        switch (cetta_u64_index_insert(&work->seen, (uintptr_t)body, 0)) {
        case CETTA_GSLT_U32_INDEX_DUPLICATE_V1: return true;
        case CETTA_GSLT_U32_INDEX_INSERTED_V1:
            return dependencies(p, work, raw_arg(body, 0)) &&
                   dependencies(p, work, raw_arg(body, 1));
        default: return false;
        }
    }
    return enqueue(work, pl_pred(p, pl_name(body), pl_arity(body), false));
}
static bool reachable(Pl *p, const char *name, unsigned arity, Reachable *work) {
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        return false;
    }
    bool ok = enqueue(work, pl_pred(p, intern(p, name), arity, false));
    for (size_t i = 0; ok && i < work->count; i++) {
        /* Admission is a host observation. It must see the same rows as
         * a committed Space view even during a suspended transaction. */
        for (Link *link = work->predicates[i]->all.first; ok && link; link = link->next) {
            Clause *c = link->clause;
            if (pl_committed(c))
                ok = c->datalog && dependencies(p, work, c->code->term);
        }
    }
    pl_leave(&guard);
    return ok;
}
bool cetta_prolog_datalog_fragment(Pl *p, const char *name, unsigned arity) {
    Reachable work = {0};
    bool ok = reachable(p, name, arity, &work);
    cetta_u64_index_free(&work.seen);
    free(work.predicates);
    return ok;
}
