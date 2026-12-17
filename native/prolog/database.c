#include "internal.h"
#include "u64_index.h"

/* Internal names already belong to the session symbol table. */
Pred *pl_pred(Pl *p, Name name, unsigned arity, bool create) {
    size_t i = (((uintptr_t)name >> 2) ^ (arity * 2654435761u)) % PL_PRED_BUCKETS;
    for (Pred *pred = p->preds[i]; pred; pred = pred->next)
        if (pred->name == name && pred->arity == arity)
            return pred;
    if (!create)
        return NULL;
    Pred *pred = pl_alloc(&p->db, sizeof(*pred));
    pred->name = name;
    pred->reserved = pl_known(name, arity);
    pred->arity = arity;
    pred->next = p->preds[i];
    p->preds[i] = pred;
    return pred;
}

/* Advance only the entry point for new calls. A suspended cursor owns
 * its link, and can still see clauses retired after its generation. */
static void trim_retired(Chain *rows) {
    while (rows->first && rows->first->clause->died != UINT64_MAX) {
        rows->first = rows->first->next;
        rows->count--;
    }
    if (!rows->first)
        rows->last = NULL;
}

static void link_clause(Arena *pool, Chain *rows, Clause *cl, bool front) {
    if (front)
        trim_retired(rows);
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
    if (pl_tag(x) == FUNCTOR)
        value = functor_word(pl_name(x), pl_arity(x));
    else if (pl_tag(x) == INTEGER)
        value = pl_i64(x);
    else if (pl_tag(x) == PL_TEXT_STRING)
        value = atom_hash(pl_string_value(x));
    else
        value = real_word(pl_f64(x));
    return posting(column, value);
}
/* For ground compounds a second posting can discriminate on the entire
 * shape. A partial head is also a candidate for every ground query. Limit
 * the traversal of cycles and very large shared terms. Declining a probe
 * never removes a possible match. */
static bool ground_hash(Term *x, unsigned *remaining, uint32_t *hash) {
    if (!*remaining)
        return false;
    (*remaining)--;
    x = deref(x);
    if (pl_tag(x) == VARIABLE)
        return false;
    *hash = (*hash ^ (uint32_t)key(0, x)) * 16777619u;
    for (unsigned i = 0; i < pl_arity(x); i++)
        if (!ground_hash(raw_arg(x, i), remaining, hash))
            return false;
    return true;
}
static uint64_t deep_key(unsigned column, Term *x) {
    uint64_t tag = (uint64_t)(column + PL_MAX_ARITY) << 32;
    uint32_t value = 2166136261u;
    unsigned budget = 128;
    return x && ground_hash(x, &budget, &value) ? tag | (value | 1u) : tag;
}
static size_t hash(uint64_t k, size_t n) {
    return (((k >> 32) * 2654435761u) ^ (uint32_t)k) & (n - 1);
}
static Chain *chain(Pred *pred, uint64_t k, Arena *insert) {
    if (insert && pred->keys >= pred->index_size) {
        size_t size = pred->index_size ? 2 * pred->index_size : 16;
        Bucket **b = pl_alloc(insert, size * sizeof(*b));
        for (size_t i = 0; i < pred->index_size; i++) {
            for (Bucket *e = pred->index[i], *next; e; e = next) {
                next = e->next;
                size_t j = hash(e->key, size);
                e->next = b[j];
                b[j] = e;
            }
        }
        pred->index = b;
        pred->index_size = size;
    }
    if (!pred->index_size)
        return NULL;
    size_t i = hash(k, pred->index_size);
    for (Bucket *b = pred->index[i]; b; b = b->next)
        if (b->key == k)
            return &b->rows;
    if (!insert)
        return NULL;
    Bucket *b = pl_alloc(insert, sizeof(*b));
    b->key = k;
    b->next = pred->index[i];
    pred->index[i] = b;
    pred->keys++;
    return &b->rows;
}
static void consider(Pl *p, Pred *pred, uint64_t k, Cursor *cursor, size_t *best) {
    if (!(uint32_t)k)
        return;
    Chain *exact = chain(pred, k, NULL);
    Chain *wild = chain(pred, k & UINT64_C(0xffffffff00000000), NULL);
    if (p->retired_clauses) {
        if (exact)
            trim_retired(exact);
        if (wild)
            trim_retired(wild);
    }
    size_t count = (exact ? exact->count : 0) + (wild ? wild->count : 0);
    if (count >= *best)
        return;
    *best = count;
    cursor->exact = exact ? exact->first : NULL;
    cursor->wild = wild ? wild->first : NULL;
}
Cursor pl_cursor(Pl *p, Pred *pred, Term *call) {
    Cursor cursor = {.generation = p->generation};
    if (!pred)
        return cursor;
    /* A checkpoint only needs stores the branch actually visited. */
    if (pred->dynamic)
        p->borrowed_epoch = p->clauses->epoch;
    if (p->retired_clauses)
        trim_retired(&pred->all);
    cursor.exact = pred->all.first;
    size_t best = pred->all.count;
    if (call)
        for (unsigned j = 0; j < pl_arity(call) && best > 1; j++) {
            Term *t = arg(call, j);
            if (pl_tag(t) == VARIABLE)
                continue;
            consider(p, pred, key(j, t), &cursor, &best);
            if (pl_arity(t) && best > 1)
                consider(p, pred, deep_key(j, t), &cursor, &best);
        }
    return cursor;
}
/* Both representations probe the ordered occurrence chains built at
 * clause publication. A variable, a name needing the reader's zero-byte
 * escape, or an incomplete traversal leaves that coordinate unconstrained. */
static bool atom_word(Pl *p, const Atom *a, uint64_t *out) {
    if (a->kind == ATOM_VAR || atom_is_rational_value(a))
        return false;
    if (a->kind == ATOM_GROUNDED) {
        if (a->ground.gkind != GV_INT && a->ground.gkind != GV_FLOAT)
            return false;
        *out = a->ground.gkind == GV_INT ? (uint64_t)a->ground.ival : real_word(a->ground.fval);
        return true;
    }
    bool expr = a->kind == ATOM_EXPR;
    SymbolId id = expr ? a->expr.elems[0]->sym_id : a->sym_id;
    Name name = symbol_bytes(p->symbols, id);
    if (memchr(name, 0, symbol_len(p->symbols, id)))
        return false;
    *out = functor_word(name, expr ? a->expr.len - 1 : 0);
    return true;
}
static bool deep_atom_hash(Pl *p, const Atom *a, unsigned *budget, uint32_t *hash) {
    uint64_t word;
    if (!*budget)
        return false;
    if (a->kind == ATOM_VAR)
        a = pl_scan_resolve(p, a);
    if (!atom_word(p, a, &word))
        return false;
    --*budget;
    *hash = (*hash ^ (uint32_t)posting(0, word)) * 16777619u;
    if (a->kind == ATOM_EXPR)
        for (CettaExprIndex i = 1; i < a->expr.len; i++)
            if (!deep_atom_hash(p, a->expr.elems[i], budget, hash))
                return false;
    return true;
}

bool pl_atom_inputs(Pl *p, Pred *pred, Atom *const *inputs, Cursor *out) {
    *out = pl_cursor(p, pred, NULL);
    size_t best = pred->all.count;
    for (unsigned j = 0; j < pred->arity && best > 1; j++) {
        const Atom *a = inputs[j];
        if (!a)
            continue;
        if (a->kind == ATOM_VAR)
            a = pl_scan_resolve(p, a);
        uint64_t value;
        if (!atom_word(p, a, &value))
            continue;
        consider(p, pred, posting(j, value), out, &best);
        if (best > 1 && a->kind == ATOM_EXPR && !atom_structural_has_rational(a)) {
            unsigned budget = 128;
            uint32_t hash = 2166136261u;
            if (deep_atom_hash(p, a, &budget, &hash))
                consider(p, pred, ((uint64_t)(j + PL_MAX_ARITY) << 32) | (hash | 1u), out, &best);
        }
    }
    return best < pred->all.count;
}

Clause *pl_take(Cursor *cur) {
    while (cur->exact || cur->wild) {
        Link **link =
            !cur->wild || (cur->exact && cur->exact->clause->order < cur->wild->clause->order)
                ? &cur->exact
                : &cur->wild;
        Clause *cl = (*link)->clause;
        *link = (*link)->next;
        if (cl->born <= cur->generation && cur->generation < cl->died)
            return cl;
    }
    return NULL;
}

Op pl_opcode(Term *t) {
    if (pl_tag(t) == VARIABLE)
        return META;
    if (pl_tag(t) != FUNCTOR)
        return CALL;
    if (pl_arity(t) == 2) {
        Op op = pl_binary_opcode(pl_name(t));
        if (op != CALL)
            return op;
    }
    Op control = pl_control_opcode(pl_name(t), pl_arity(t));
    if (control != CALL)
        return control;
    if (has(t, "throw", 1))
        return THROW_GOAL;
    if (has(t, "catch", 3))
        return CATCH_GOAL;
    if (has(t, "findall", 3) || has(t, "bagof", 3) || has(t, "setof", 3))
        return COLLECT;
    return CALL;
}

/* Mark template constants bottom-up. A list is an unbounded spine of
 * binary compounds, so following it must not consume the C call stack. */
static void annotate(Pl *p, Term *root, Clause *c) {
    uint32_t *slots = &c->slots;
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
            if (pl_tag(child) == VARIABLE) {
                if (pl_variable_id(child) >= *slots)
                    *slots = pl_variable_id(child) + 1;
                top->ground = false;
            } else if (pl_arity(child)) {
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
        if (t == c->head)
            c->head_slots = *slots;
        pl_mark_template(t, top->ground ? PL_TEMPLATE_GROUND : PL_TEMPLATE_OPEN);
        n--;
        if (n && !top->ground)
            stack[n - 1].ground = false;
    }
    arena_reset(&p->scratch, m);
}
static bool positive(Term *t, bool *provided) {
    if (pl_tag(t) != FUNCTOR)
        return false;
    if (pl_opcode(t) != CALL && !has(t, "true", 0))
        return false;
    if (pl_known(pl_name(t), pl_arity(t)) && !has(t, "true", 0))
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
    bool datalog, prefix_done;
    uint32_t initialized;
} Compiler;

/* The program may share branch nodes. Compile each branch once but execute
 * it once per incoming edge, preserving order, effects and duplicate proofs. */
static Code *compile(Pl *p, Compiler *compiler, Term *t) {
    Code *code = pl_lookup(&compiler->instructions, t);
    if (code)
        return code;
    code = pl_alloc(compiler->pool, sizeof(*code));
    code->term = t;
    code->op = pl_opcode(t);
    /* A straight line of arithmetic cannot capture a choice. Track
     * locals it initializes in template order during the original
     * left-to-right walk. Revisited code cannot assign a new slot. */
    if (!compiler->prefix_done && code->op != BOTH) {
        if (code->op != ARITHMETIC)
            compiler->prefix_done = true;
        else if (has(t, "is", 2)) {
            Term *left = raw_arg(t, 0);
            if (pl_tag(left) == VARIABLE && pl_variable_id(left) == compiler->initialized)
                ++compiler->initialized;
        }
    }
    if (code->op == BOTH || code->op == EITHER || code->op == IF) {
        pl_remember(p, &compiler->instructions, t, code);
        if (code->op != BOTH)
            compiler->datalog = false;
        code->left = compile(p, compiler, raw_arg(t, 0));
        code->right = compile(p, compiler, raw_arg(t, 1));
    } else if (compiler->datalog)
        compiler->datalog = positive(t, compiler->bound);
    return code;
}
static void compile_clause(Pl *p, Arena *pool, Clause *c, Term *head, Term *body) {
    /* Facts share a single immutable true/0 instruction. A rule needs
     * one traversal of both terms to keep variable slots in agreement. */
    bool fact = has(body, "true", 0);
    Term *source = fact ? head : binary(p, ":-", head, body);
    Term *stored = pl_copy(p, pool, source, true);
    c->head = fact ? stored : raw_arg(stored, 0);
    annotate(p, stored, c);
    ArenaMark m = arena_mark(&p->scratch);
    Compiler compiler = {.pool = pool, .datalog = true, .initialized = c->head_slots};
    if (fact) {
        c->code = &p->fact;
        compiler.datalog = c->slots == 0;
    } else {
        compiler.bound = pl_alloc(&p->scratch, (c->slots + 1) * sizeof(bool));
        c->code = compile(p, &compiler, raw_arg(stored, 1));
    }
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
    c->computed_locals = c->head_slots < c->slots && compiler.initialized == c->slots;
    arena_reset(&p->scratch, m);
}
/* Freeze goal positions when a clause or meta-call is entered. A variable
 * already bound to ! is a cut here. A variable bound later is an implicit
 * call/1, with its own cut boundary. Ordinary predicate arguments stay shared. */
static Term *normalize(Pl *p, Term *t, unsigned depth, PlMap *seen) {
    if (depth > 1024) {
        pl_error(p, "resource_error", "goal_depth", NULL);
        return NULL;
    }
    t = deref(t);
    if (pl_tag(t) == VARIABLE)
        return unary(p, "call", t);
    if (pl_tag(t) != FUNCTOR)
        return NULL;
    if (has(t, ",", 2) || has(t, ";", 2) || has(t, "->", 2)) {
        Term *cached = pl_lookup(seen, t);
        if (cached)
            return cached;
        Term *left = normalize(p, raw_arg(t, 0), depth + 1, seen);
        Term *right = left ? normalize(p, raw_arg(t, 1), depth + 1, seen) : NULL;
        if (!right)
            return NULL;
        Term *node = (left == raw_arg(t, 0) && right == raw_arg(t, 1))
                         ? t
                         : binary(p, pl_name(t), left, right);
        pl_remember(p, seen, t, node);
        return node;
    }
    return t;
}
Term *pl_goal_term(Pl *p, Term *t) {
    PlMap seen = {0};
    ArenaMark m = arena_mark(&p->scratch);
    Term *goal = normalize(p, t, 0, &seen);
    if (seen.cap)
        arena_reset(&p->scratch, m);
    if (!goal && !p->error)
        pl_type(p, "callable", deref(t));
    return goal;
}
static Clause *install(Pl *p, Arena *pool, Pred *pred, Term *head, Term *body, bool front) {
    Clause *c = pl_alloc(pool, sizeof(*c));
    compile_clause(p, pool, c, head, body);
    link_clause(pool, &pred->all, c, front);
    for (unsigned i = 0; i < pl_arity(head); i++) {
        Term *field = raw_arg(c->head, i);
        link_clause(pool, chain(pred, key(i, field), pool), c, front);
        if (pl_tag(field) == VARIABLE || pl_arity(field))
            link_clause(pool, chain(pred, deep_key(i, field), pool), c, front);
    }
    return c;
}

void pl_retire(Pl *p, Clause *c, uint64_t generation) {
    if (c->died != UINT64_MAX)
        return;
    pl_unpublish(p, c);
    c->died = generation;
    c->owner->revision = generation;
    if (c->code != &p->fact)
        c->owner->rules--;
    p->retired_clauses++;
    p->live_dynamic--;
}

void pl_dynamic(Pl *p, Pred *pred) {
    if (!pred->dynamic) {
        /* The default profile can declare an existing predicate dynamic. */
        p->live_dynamic += pred->all.count;
        pred->dynamic = true;
    }
}

static void clear_index(Pred *pred) {
    pred->all = (Chain){0};
    pred->index = NULL;
    pred->keys = pred->index_size = 0;
}
void pl_abolish(Pl *p, Pred *pred) {
    uint64_t died = ++p->generation;
    for (Link *i = pred->all.first; i; i = i->next)
        pl_retire(p, i->clause, died);
    clear_index(pred);
    pred->defined = pred->dynamic = pred->sourced = pred->multifile = false;
}

static void free_store(ClauseStore *store) {
    arena_free(&store->arena);
    free(store);
}

/* No older checkpoint can have borrowed a clause from an arena
 * created after this one. New bindings of older variables are trailed. */
void pl_release_older(Pl *p, uint64_t epoch) {
    ClauseStore *current = p->clauses;
    while (current->older && current->older->epoch > epoch) {
        ClauseStore *unused = current->older;
        current->older = unused->older;
        free_store(unused);
    }
}

void pl_discard_build(Pl *p) {
    if (p->building) {
        free_store(p->building);
        p->building = NULL;
    }
}
/* Build indexes privately. A failed allocation must not publish half a
 * predicate or strand a cursor on storage that is about to be retired. */
void pl_collect_clauses(Pl *p, uint64_t epoch) {
    if (!pl_reclaim_due(p))
        return;
    ClauseStore *old = p->clauses;
    ClauseStore *next = malloc(sizeof(*next));
    if (!next)
        return;
    if (!arena_try_init_detached(&next->arena)) {
        free(next);
        return;
    }
    p->building = next;
    next->epoch = old->epoch + 1;
    next->older = epoch == old->epoch ? old : old->older;
    typedef struct Rebuild {
        struct Rebuild *next;
        Pred *target, value;
    } Rebuild;
    Rebuild *built = NULL;
    ArenaMark temp = arena_mark(p->heap);
    for (size_t i = 0; i < PL_PRED_BUCKETS; i++)
        for (Pred *pred = p->preds[i]; pred; pred = pred->next) {
            if (!pred->dynamic)
                continue;
            Rebuild *row = pl_alloc(p->heap, sizeof(*row));
            row->target = pred;
            row->next = built;
            built = row;
            for (Link *link = pred->all.first; link; link = link->next) {
                Clause *c = link->clause;
                if (c->died != UINT64_MAX)
                    continue;
                ArenaMark m = arena_mark(p->heap);
                Clause *fresh =
                    install(p, &next->arena, &row->value, c->head, c->code->term, false);
                fresh->owner = pred;
                fresh->order = c->order;
                fresh->born = c->born;
                fresh->died = UINT64_MAX;
                arena_reset(p->heap, m);
            }
        }
    for (Rebuild *row = built; row; row = row->next) {
        for (Link *i = row->value.all.first; i; i = i->next)
            pl_relocate(p, i->clause);
        row->target->all = row->value.all;
        row->target->index = row->value.index;
        row->target->keys = row->value.keys;
        row->target->index_size = row->value.index_size;
    }
    arena_reset(p->heap, temp);
    p->retired_clauses = 0;
    p->clauses = next;
    p->building = NULL;
    if (next->older != old)
        free_store(old);
    if (p->owns_domain)
        term_universe_collect_at_safe_point(cetta_term_domain_universe(p->domain), NULL);
}

bool pl_add(Pl *p, Term *source, bool front, bool dynamic) {
    source = deref(source);
    if (!pl_acyclic(p, source))
        return pl_error(p, "representation_error", "cyclic_term", NULL);
    bool rule = has(source, ":-", 2);
    Term *head = rule ? arg(source, 0) : source;
    if (pl_tag(head) != FUNCTOR)
        return pl_type(p, "callable", head);
    Term *body = rule ? pl_goal_term(p, arg(source, 1)) : p->fact.term;
    if (!body)
        return false;
    Pred *pred = pl_pred(p, pl_name(head), pl_arity(head), true);
    if (pred->reserved || (dynamic && pred->defined && !pred->dynamic))
        return pl_permission(p, "modify", "static_procedure",
                             pl_indicator(p, pl_name(head), pl_arity(head)));
    if (dynamic)
        pl_dynamic(p, pred);
    /* Zero-initialized occurrences are invisible until every posting
     * has been installed and their lifetime is published below. */
    Arena *pool = pred->dynamic ? &p->clauses->arena : &p->db;
    Clause *c = install(p, pool, pred, head, body, front);
    c->owner = pred;
    c->born = p->generation + 1;
    pl_publish(p, c);
    pred->defined = true;
    if (pred->dynamic)
        p->live_dynamic++;
    p->generation = pred->revision = c->born;
    if (c->code != &p->fact)
        pred->rules++;
    c->died = UINT64_MAX;
    c->order = front ? -(int64_t)c->born : (int64_t)c->born;
    return true;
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
        Cursor cursor = pl_cursor(p, work->predicates[i], NULL);
        Clause *clause;
        while (ok && (clause = pl_take(&cursor)))
            ok = clause->datalog && dependencies(p, work, clause->code->term);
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
