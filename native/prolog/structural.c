#include "activation.h"
#include "string_ops.h"
#include "term_canon.h"
#include "native_sha256.h"
#include "swi_term_hash.h"
#include "var_index.h"

/* Detect a cycle of list tails without imposing acyclicity on the elements. */
Term *pl_list_tail(Term *x, size_t *count, bool swi) {
    Term *slow = x;
    size_t n = 0;
    while (has(x, swi ? "[|]" : ".", 2)) {
        x = arg(x, 1);
        if (++n % 2 == 0)
            slow = arg(slow, 1);
        if (x == slow)
            return NULL;
    }
    if (count)
        *count = n;
    return pl_tag(x) == VARIABLE || (swi ? pl_tag(x) == PL_NIL : has(x, "[]", 0)) ? x : NULL;
}
bool pl_items(Pl *p, Term *x, bool open, Term ***items, size_t *count) {
    size_t n;
    Term *start = x, *tail = pl_list_tail(x, &n, pl_swi(p));
    if (!tail)
        return pl_type(p, "list", x);
    if (!open && pl_tag(tail) == VARIABLE)
        return pl_instantiation(p);
    if (count)
        *count = n;
    if (items) {
        *items = pl_raw(p->heap, (n + 1) * sizeof(Term *));
        for (size_t i = 0; i < n; i++) {
            (*items)[i] = arg(start, 0);
            start = arg(start, 1);
        }
    }
    return true;
}

/* length/2. When neither the end of the list nor its length is known, the list
 * is at first as long as it is, and one longer at each retry. */
/* X becomes ITEM, or nothing changes. */
static bool can_be(Pl *p, Atom *x, Atom *item) {
    Scan *s = p->run.scan;
    item = pl_scan_resolve(p, item);
    bool leaves = (x->kind != ATOM_EXPR && !atom_is_rational_value(x)) ||
                  (item->kind != ATOM_EXPR && !atom_is_rational_value(item));
    if (leaves || (!atom_has_vars(x) && !atom_has_vars(item)))
        return meet(p, x, item);
    uint32_t placed = s->placed;
    ChoicePoint before = search_context_save(&s->search);
    if (meet(p, x, item))
        return true;
    s->placed = placed;
    search_context_rollback(&s->search, before);
    return false;
}
/* memberchk/2. What waits for a variable can refuse an element, so that then a
 * library does it. */
bool pl_memberchk(Pl *p, const PlCall *call) {
    Atom *x = pl_scan_resolve(p, call->args[0]), *item;
    if (pl_waits(p))
        return pl_replace_call(p, call, pl_term(p, "$memberchk", x, call->args[1]));
    PlListWalk walk = pl_walk_list(call->args[1]);
    PlListPart part;
    while ((part = pl_next_item(p, &walk, &item)) == PL_ITEM)
        if (can_be(p, x, item))
            return true;
        else if (p->error)
            return false;
    if (part == PL_LIST_OPEN) {
        PlMade made = {0};
        Atom *more = pl_new_variable(p, &p->run.scan->terms, &made);
        return meet(p, walk.rest, pl_atom_list(p, &x, 1, more));
    }
    return part == PL_NO_LIST && pl_atom_type(p, "list", walk.rest);
}
bool pl_length(Pl *p, const PlCall *call) {
    Atom *length = pl_scan_resolve(p, call->args[1]);
    size_t size, before = 0;
    bool continued = call->signature->arity == 3;
    if (!pl_natural(p, length, &size) ||
        (continued && !pl_natural(p, pl_scan_resolve(p, call->args[2]), &before)))
        return false;
    PlListWalk walk = pl_walk_list(call->args[0]);
    PlListPart end = pl_list_end(p, &walk);
    if (end == PL_NO_LIST)
        return !continued && pl_atom_type(p, "list", call->args[0]);
    walk.count += before;
    if (end == PL_LIST_END)
        return pl_gives_count(p, length, walk.count);
    Atom *rest = pl_scan_resolve(p, walk.rest);
    bool open = size == PL_ANY_COUNT;
    if (open && var_id_eq(rest->var_id, length->var_id))
        return false;
    if (open && !call->position && pl_is_awaited(p, rest))
        return pl_replace_call(p, call, pl_term(p, "$open_length", rest, length,
                                                pl_integer_atom(p, (int64_t)walk.count)));
    if (open)
        size = call->position ? call->position : walk.count;
    if (size < walk.count)
        return false;
    if (size - walk.count > INT32_MAX / 2)
        return pl_stack_exhausted(p);
    /* Each fresh position needs a distinct variable and a cons. */
    if (!pl_result_fits(p, 0, size - walk.count, 2 * sizeof(Atom) + 3 * sizeof(Atom *)))
        return false;
    if (open)
        pl_further(p, call, size + 1);
    return pl_gives_count(p, length, size) &&
           meet(p, rest, pl_atom_list(p, NULL, size - walk.count, NULL));
}

/* The name and the arguments of a compound. */
typedef struct {
    Atom *name, *const *args;
    size_t arity;
} Compound;
static Compound taken_apart(Pl *p, const Atom *x) {
    if (x->kind == ATOM_EXPR)
        return (Compound){x->expr.elems[0], x->expr.elems + 1, x->expr.len - 1};
    const CettaTermGraphRef *ref = atom_term_graph_ref(x);
    Atom *name = atom_symbol_id(&p->run.scan->terms, term_graph_name(ref->graph, ref->node));
    if (!name)
        pl_exhausted();
    return (Compound){.name = name};
}
/* X is the compound with this name and the N items of LIST. */
static bool composed(Pl *p, Atom *x, Atom *name, size_t n, Atom *list) {
    if (n)
        return pl_construct(p, x, name, n, list);
    Atom *made = pl_nullary_atom(&p->run.scan->terms, name);
    if (!made)
        pl_exhausted();
    return meet(p, x, made);
}
bool pl_compound_arguments(Pl *p, const PlCall *call) {
    Atom *x = pl_value(p, call->args[0]), *list = call->args[2];
    if (x->kind != ATOM_VAR) {
        if (!pl_is_compound(p->run.scan, x))
            return pl_atom_type(p, "compound", x);
        Compound of = taken_apart(p, x);
        return meet(p, call->args[1], of.name) && pl_gives_parts(p, of.args, of.arity, list);
    }
    Atom *name = pl_value(p, call->args[1]);
    if (name->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", name);
    PlListWalk walk = pl_walk_list(list);
    PlListPart end = pl_list_end(p, &walk);
    if (end == PL_LIST_OPEN)
        return pl_instantiation(p);
    return end == PL_NO_LIST ? pl_atom_type(p, "list", list) : composed(p, x, name, walk.count, list);
}
bool pl_compound_arity(Pl *p, const PlCall *call) {
    Atom *x = pl_value(p, call->args[0]);
    if (x->kind != ATOM_VAR) {
        if (!pl_is_compound(p->run.scan, x))
            return pl_atom_type(p, "compound", x);
        Compound of = taken_apart(p, x);
        return meet(p, call->args[1], of.name) && pl_gives_count(p, call->args[2], of.arity);
    }
    Atom *name = pl_value(p, call->args[1]);
    if (name->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", name);
    size_t n;
    if (!pl_count_argument(p, call->args[2], &n))
        return false;
    return n == PL_ANY_COUNT ? pl_instantiation(p) : composed(p, x, name, n, NULL);
}

/* numbervars/3. In SWI-Prolog its errors are those of numbervars/4. */
bool pl_number_variables(Pl *p, const PlCall *call) {
    Scan *s = p->run.scan;
    Atom *x = call->args[0], *start = pl_value(p, call->args[1]);
    p->context_arity = 4;
    if (pl_is_bigint(start))
        return pl_unrepresentable(p, "long", start);
    if (!pl_is_int64(start))
        return pl_atom_type(p, "integer", start);
    const PlFrame *vars = pl_variable_frame(s, pl_ordered_image(p, x));
    int64_t next = start->ground.ival;
    if (next > INT64_MAX - (int64_t)vars->count)
        return pl_error(p, "representation_error", "max_integer", NULL);
    for (size_t i = 0; i < vars->count; ++i)
        if (pl_waits_for(p, vars->slots[i]))
            return pl_atom_type(p, "free_of_attvar", x);
    Atom *name = atom_symbol(&s->terms, "$VAR");
    if (!name)
        pl_exhausted();
    for (size_t i = 0; i < vars->count; ++i) {
        Atom *number = pl_integer_atom(p, next++);
        if (!meet(p, vars->slots[i], pl_compose(p, name, &number, 1)))
            return false;
    }
    return meet(p, call->args[2], pl_integer_atom(p, next));
}

/* What stands for the part X of a term each time it is met. A part of a closed
 * graph is opened. */
static const void *identity(Scan *s, Atom **x) {
    if (!atom_is_rational_value(*x))
        return *x;
    const void *key = term_graph_assumption_key(&s->keys, *x, 0);
    if (!key)
        pl_exhausted();
    *x = pl_open_term(s, *x);
    return key;
}
/* The unbounded public hash folds children into their parent once
 * complete. The bounded one visits labels in preorder with a single
 * accumulator. Both traverse the same constructor presentation. */
typedef struct {
    uint32_t hash;
    bool active, cyclic;
} HashPart;
typedef struct {
    Atom *node;
    CettaExprIndex next;
    HashPart *part;
} HashLevel;

static void put_part(uint32_t *root, HashPart *parent, const HashPart *child) {
    if (!parent) {
        *root = child->hash;
        return;
    }
    /* A path into a cycle contributes SWI's fixed cycle marker. */
    bool cyclic = child->active || child->cyclic;
    parent->cyclic |= cyclic;
    cetta_swi_fold_hash(cyclic ? UINT32_C(123456) : child->hash, &parent->hash);
}

static bool public_hash(Pl *p, Atom *term, bool bounded, int64_t depth, uint32_t *root) {
    Scan *s = p->run.scan;
    PlMap visits = {0};
    HashLevel local[32], *stack = local;
    size_t used = 0, cap = sizeof(local) / sizeof(*local);
    pl_new_walk(s);
    *root = CETTA_SWI_HASH_SEED;
    if (!depth)
        return true;
    bool ground = true;
    for (;;) {
        HashPart *parent = used ? stack[used - 1].part : NULL;
        uint32_t *target = bounded || !parent ? root : &parent->hash;
        /* The depth-limited observation reads no bindings below its
         * frontier. In particular depth zero never inspects the term. */
        if (bounded && term->kind == ATOM_VAR)
            term = pl_scan_resolve(p, term);
        const void *key = identity(s, &term);
        if (term->kind == ATOM_VAR) {
            ground = false;
            break;
        }
        if (cetta_term_is_nil(term, p->lists)) {
            if (!cetta_swi_fold_atom("[]", 2, target))
                pl_exhausted();
        } else if (pl_is_compound(s, term)) {
            if (term->kind != ATOM_EXPR) {
                term = term_graph_open_compound(&s->terms, term, p->lists);
                if (!term)
                    pl_exhausted();
            }
            void **at = pl_entry(p, &visits, key, NULL);
            HashPart *part = *at;
            if (part && (!bounded || part->active)) {
                if (bounded)
                    cetta_swi_fold_hash(*root, root);
                else
                    put_part(root, parent, part);
            } else {
                if (!part)
                    *at = part = pl_alloc(&p->scratch, sizeof(*part));
                const Atom *name = term->expr.elems[0];
                uint32_t symbol;
                if (!cetta_swi_name_hash(atom_symbol_bytes(name),
                                          atom_symbol_length(name), &symbol))
                    pl_exhausted();
                if (bounded)
                    cetta_swi_fold_word((uint64_t)symbol + term->expr.len - 1, root);
                else {
                    part->hash = CETTA_SWI_HASH_SEED;
                    cetta_swi_fold_hash(symbol, &part->hash);
                }
                if (term->expr.len > 1 && (depth < 0 || used + 1 < (uint64_t)depth)) {
                    part->active = true;
                    if (used == cap)
                        stack = pl_spill(stack, local, &cap, sizeof(*stack));
                    stack[used++] = (HashLevel){term, 2, part};
                    term = term->expr.elems[1];
                    continue;
                }
                if (!bounded)
                    put_part(root, parent, part);
            }
        } else if (term->kind == ATOM_GROUNDED &&
                   (term->ground.gkind == GV_FOREIGN || term->ground.gkind == GV_STRUCTURAL)) {
            /* Opaque values have only a session-local identity. */
            cetta_swi_fold_hash(atom_hash(term), target);
        } else if (!cetta_swi_fold_value(term, bounded, target))
            pl_exhausted();

        /* Return through completed nodes until a sibling is available. */
        while (used && stack[used - 1].next == stack[used - 1].node->expr.len) {
            HashPart *done = stack[--used].part;
            done->active = false;
            if (!bounded)
                put_part(root, used ? stack[used - 1].part : NULL, done);
        }
        if (!used)
            break;
        HashLevel *top = &stack[used - 1];
        term = top->node->expr.elems[top->next++];
    }
    if (stack != local)
        pl_drop(stack);
    return ground;
}

bool pl_term_hash(Pl *p, const PlCall *call) {
    bool bounded = call->signature->arity == 4;
    int64_t depth = -1, range = 0;
    if (bounded) {
        Atom *v = pl_value(p, call->args[1]);
        if (pl_is_bigint(v))
            return pl_unrepresentable(p, "int64_t", v);
        if (!pl_is_int64(v))
            return pl_atom_type(p, "integer", v);
        depth = v->ground.ival;
        if (depth < -1)
            return pl_atom_domain(p, "not_less_than_zero", v);
        if (!pl_int_argument(p, call->args[2], &range))
            return false;
        /* The SWI exception names the depth for a nonpositive range. */
        if (range < 1)
            return pl_atom_domain(p, "not_less_than_one", v);
    }
    uint32_t hash;
    Atom *image = bounded ? call->args[0] : pl_ordered_image(p, call->args[0]);
    if ((!bounded && atom_has_vars(image)) || !public_hash(p, image, bounded, depth, &hash))
        return true;
    return meet(p, call->args[bounded ? 3 : 1],
                pl_integer_atom(p, bounded ? hash % (uint32_t)range : hash));
}
/* The cells of 64 bits that SWI-Prolog takes for a term without arguments. */
static size_t leaf_cells(Pl *p, Atom *x) {
    if (x->kind != ATOM_GROUNDED)
        return 0;
    switch (x->ground.gkind) {
    case GV_FLOAT: return 3;
    case GV_INT: return x->ground.ival >> 55 == x->ground.ival >> 63 ? 0 : 4;
    case GV_BIGINT: return 3 + pl_number_words(p, x);
    case GV_RATIONAL: return 4 + pl_number_words(p, x);
    case GV_STRING: {
        CettaText t = atom_string_text(x);
        size_t n = cetta_text_length(t), wide = 0;
        /* A character beyond Latin-1 makes all of them wide. */
        for (size_t i = 0; i < t.len && !wide; ++i)
            wide = (unsigned char)t.bytes[i] > 0xc3;
        return 3 + (wide ? 4 * n + 4 : n + 1) / 8;
    }
    default: return 0;
    }
}
/* term_size/2. A part that is shared counts once. */
bool pl_term_cells(Pl *p, const PlCall *call) {
    Scan *s = p->run.scan;
    PlMap seen = {0};
    Atom **todo = NULL;
    size_t n = 0, cap = 0, cells = 0;
    pl_new_walk(s);
    PUSH_TEMP(todo, n, cap, pl_ordered_image(p, call->args[0]));
    while (n) {
        Atom *x = todo[--n];
        const void *key = identity(s, &x);
        if (!pl_is_compound(s, x)) {
            cells += leaf_cells(p, x);
            continue;
        }
        if (!pl_first_visit(p, &seen, key, NULL))
            continue;
        Compound of = taken_apart(p, x);
        cells += 1 + of.arity;
        for (size_t i = of.arity; i--;)
            PUSH_TEMP(todo, n, cap, of.args[i]);
    }
    pl_drop(todo);
    return meet(p, call->args[1], pl_integer_atom(p, (int64_t)cells));
}
/* Whether an argument of the compound X has more than MOST compounds in it. A part that is
 * shared counts each time. The walk ends with the first one too many. */
bool pl_oversized(Pl *p, Atom *x, uint64_t most) {
    Scan *s = p->run.scan;
    x = pl_value(p, x);
    if (!pl_is_compound(s, x))
        return false;
    Compound whole = taken_apart(p, x);
    Atom **todo = NULL;
    size_t n = 0, cap = 0;
    bool more = false;
    for (size_t i = 0; i < whole.arity && !more; ++i) {
        uint64_t left = most;
        PUSH_TEMP(todo, n, cap, whole.args[i]);
        while (n && !more) {
            Atom *y = pl_value(p, todo[--n]);
            if (!pl_is_compound(s, y))
                continue;
            more = !left--;
            Compound part = taken_apart(p, y);
            for (size_t j = part.arity; j-- && !more;)
                PUSH_TEMP(todo, n, cap, part.args[j]);
        }
    }
    pl_drop(todo);
    return more;
}
/* A part of the term that size_abstract_term/3 looks at. Its value goes to PLACE. */
typedef struct {
    Atom *x;
    size_t place;
} Part;
/* A compound that stays. The values of its arguments begin at FIRST. */
typedef struct {
    Compound of;
    size_t first, place;
} Kept;
/* size_abstract_term(+Size, +Term, -Abstract). Each argument of Term has its own allowance of
 * compounds, which the parts on the left spend first. A new variable stands for each compound
 * that is too much. Constants and variables stay. */
bool pl_abstract_term(Pl *p, const PlCall *call) {
    size_t most;
    if (!pl_size_argument(p, call->args[0], &most))
        return false;
    Atom *x = pl_value(p, call->args[1]);
    if (x->kind == ATOM_VAR)
        return true;
    if (!pl_oversized(p, x, most))
        return meet(p, call->args[2], x);
    Scan *s = p->run.scan;
    Compound whole = taken_apart(p, x);
    Part *todo = NULL;
    Kept *kept = NULL;
    Atom **values = NULL;
    size_t n = 0, cap = 0, count = 0, room = 0, used = 0, most_values = 0;
    PlMade made = {0};
    for (size_t i = 0; i < whole.arity; ++i)
        PUSH_TEMP(values, used, most_values, NULL);
    for (size_t i = 0; i < whole.arity; ++i) {
        size_t left = most;
        PUSH_TEMP(todo, n, cap, ((Part){whole.args[i], i}));
        while (n) {
            Part part = todo[--n];
            Atom *y = pl_value(p, part.x);
            if (!pl_is_compound(s, y)) {
                values[part.place] = y;
                continue;
            }
            if (!left) {
                values[part.place] = pl_new_variable(p, &s->terms, &made);
                continue;
            }
            --left;
            Compound of = taken_apart(p, y);
            size_t first = used;
            PUSH_TEMP(kept, count, room, ((Kept){of, first, part.place}));
            for (size_t j = 0; j < of.arity; ++j)
                PUSH_TEMP(values, used, most_values, NULL);
            for (size_t j = of.arity; j--;)
                PUSH_TEMP(todo, n, cap, ((Part){of.args[j], first + j}));
        }
    }
    /* A compound comes after the one that has it as an argument. */
    while (count--) {
        const Kept *k = &kept[count];
        Atom *built = k->of.arity ? pl_compose(p, k->of.name, values + k->first, k->of.arity)
                                  : pl_nullary_atom(&s->terms, k->of.name);
        if (!built)
            pl_exhausted();
        values[k->place] = built;
    }
    Atom *result = pl_compose(p, whole.name, values, whole.arity);
    if (!result)
        pl_exhausted();
    pl_drop(todo);
    pl_drop(kept);
    pl_drop(values);
    return meet(p, call->args[2], result);
}
/* The number of a leaf, which is new if none before is identical to it. */
typedef struct Leaf {
    struct Leaf *next;
    Atom *atom;
    size_t number;
} Leaf;
static size_t leaf_number(Pl *p, PlMap *leaves, Atom *x, size_t next) {
    uintptr_t hash = x->kind == ATOM_VAR ? cetta_var_index_hash(x->var_id) : atom_hash(x);
    Leaf **first = (Leaf **)pl_entry(p, leaves, (void *)((hash + 1) << 3), p);
    for (const Leaf *l = *first; l; l = l->next)
        if (pl_identical(p, l->atom, x))
            return l->number;
    Leaf *made = pl_raw(&p->scratch, sizeof(*made));
    *made = (Leaf){*first, x, next};
    *first = made;
    return next;
}
/* '$term_graph'(+Term, -States): a state for each compound cell, in the order of a
 * walk from left to right, with the numbers of the states of its arguments. After
 * them come the distinct leaves, as the compounds mention them. */
bool pl_term_graph(Pl *p, const PlCall *call) {
    Scan *s = p->run.scan;
    PlMap numbers = {0}, leaves = {0};
    Atom **todo = NULL, **states = NULL, **parts = NULL;
    size_t n = 0, cap = 0, count = 0, room = 0, most = 0, used = 0;
    pl_new_walk(s);
    PUSH_TEMP(todo, n, cap, pl_ordered_image(p, call->args[0]));
    Atom *root = todo[0];
    while (n) {
        Atom *x = todo[--n];
        const void *key = identity(s, &x);
        if (!pl_is_compound(s, x))
            continue;
        void **number = pl_entry(p, &numbers, key, NULL);
        if (*number)
            continue;
        *number = (void *)(uintptr_t)(count + 1);
        PUSH_TEMP(states, count, room, x);
        Compound of = taken_apart(p, x);
        for (size_t i = of.arity; i--;)
            PUSH_TEMP(todo, n, cap, of.args[i]);
    }
    if (!count)
        PUSH_TEMP(states, count, room, root);
    else
        for (size_t i = 0, compounds = count; i < compounds; ++i) {
            Compound of = taken_apart(p, states[i]);
            used = 0;
            for (size_t j = 0; j < of.arity; ++j) {
                Atom *x = of.args[j];
                const void *key = identity(s, &x);
                size_t number = (uintptr_t)pl_lookup(&numbers, key);
                if (!number && (number = leaf_number(p, &leaves, x, count + 1)) > count)
                    PUSH_TEMP(states, count, room, x);
                PUSH_TEMP(parts, used, most, pl_integer_atom(p, (int64_t)number));
            }
            states[i] = of.arity ? pl_compose(p, of.name, parts, of.arity)
                                 : pl_nullary_atom(&s->terms, of.name);
            if (!states[i])
                pl_exhausted();
        }
    pl_drop(todo);
    pl_drop(parts);
    Atom *list = pl_atom_list(p, states, count, NULL);
    pl_drop(states);
    return meet(p, call->args[1], list);
}
/* A digest of a part has what is needed to tell it from every other one: the kind, the
 * length and the bytes of a leaf, and the name, the arity and the parts of a compound. */
typedef struct {
    uint8_t bytes[32];
} Digest;
typedef struct {
    Atom *x;
    Digest *digest;
    size_t next;
} DigestStep;
static void digest_bytes(CettaNativeSha256 *sha, char kind, const void *bytes, uint64_t length) {
    cetta_native_sha256_update(sha, (const uint8_t *)&kind, 1);
    cetta_native_sha256_update(sha, (const uint8_t *)&length, sizeof(length));
    if (length)
        cetta_native_sha256_update(sha, bytes, (size_t)length);
}
static bool digest_leaf(Pl *p, CettaNativeSha256 *sha, Atom *x, PlMap *places) {
    if (cetta_term_is_nil(x, p->lists))
        digest_bytes(sha, 'n', NULL, 0);
    else if (x->kind == ATOM_VAR) {
        uint64_t place = leaf_number(p, places, x, 0);
        digest_bytes(sha, 'v', &place, sizeof(place));
    } else if (x->kind == ATOM_SYMBOL)
        digest_bytes(sha, 'a', symbol_bytes(p->symbols, atom_symbol_current_id(x)), symbol_len(p->symbols, atom_symbol_current_id(x)));
    else if (x->kind != ATOM_GROUNDED)
        return false;
    else if (x->ground.gkind == GV_INT)
        digest_bytes(sha, 'i', &x->ground.ival, sizeof(x->ground.ival));
    else if (x->ground.gkind == GV_FLOAT)
        digest_bytes(sha, 'f', &x->ground.fval, sizeof(x->ground.fval));
    else if (x->ground.gkind == GV_STRING) {
        CettaText text = atom_string_text(x);
        digest_bytes(sha, 's', text.bytes, text.len);
    } else {
        CettaText text;
        if ((x->ground.gkind != GV_BIGINT && x->ground.gkind != GV_RATIONAL) ||
            !pl_argument_text(p, x, PL_TEXT_NUMBER, "atomic", &text))
            return false;
        digest_bytes(sha, 'r', text.bytes, text.len);
    }
    return true;
}
/* '$term_digest'(+Term, -Hash): 40 digits for a finite term, up to the names of its
 * variables. It is made from the leaves upwards, with each variable known by the place where
 * it is met first. So it depends on the tree alone, while a part that is shared is looked
 * at once. It fails for a cyclic term and for one with handles in it. */
bool pl_term_digest(Pl *p, const PlCall *call) {
    Scan *s = p->run.scan;
    Atom *root = pl_ordered_image(p, call->args[0]);
    if (pl_is_cyclic(root))
        return false;
    PlMap parts = {0}, places = {0};
    DigestStep *steps = NULL;
    size_t n = 0, cap = 0, variables = 0;
    pl_new_walk(s);
    CettaNativeSha256 sha;
    Digest whole;
    cetta_native_sha256_init(&sha);
    const void *key = identity(s, &root);
    if (!pl_is_compound(s, root)) {
        if (root->kind == ATOM_VAR)
            leaf_number(p, &places, root, ++variables);
        if (!digest_leaf(p, &sha, root, &places))
            return false;
        cetta_native_sha256_finish(&sha, whole.bytes);
    } else {
        *pl_entry(p, &parts, key, NULL) = &whole;
        PUSH_TEMP(steps, n, cap, ((DigestStep){root, &whole, 0}));
    }
    bool ok = true;
    while (ok && n) {
        DigestStep *top = &steps[n - 1];
        Compound of = taken_apart(p, top->x);
        Atom *x = NULL;
        Digest *made = NULL;
        while (!made && top->next < of.arity) {
            x = of.args[top->next++];
            key = identity(s, &x);
            if (pl_is_compound(s, x)) {
                void **known = pl_entry(p, &parts, key, NULL);
                if (!*known)
                    *known = made = pl_raw(&p->scratch, sizeof(*made));
            } else if (x->kind == ATOM_VAR && leaf_number(p, &places, x, variables + 1) > variables)
                ++variables;
        }
        if (made) {
            PUSH_TEMP(steps, n, cap, ((DigestStep){x, made, 0}));
            continue;
        }
        cetta_native_sha256_init(&sha);
        digest_bytes(&sha, 'c', symbol_bytes(p->symbols, atom_symbol_current_id(of.name)),
                     symbol_len(p->symbols, atom_symbol_current_id(of.name)));
        for (size_t i = 0; ok && i < of.arity; ++i) {
            x = of.args[i];
            key = identity(s, &x);
            if (pl_is_compound(s, x))
                digest_bytes(&sha, 'p', pl_lookup(&parts, key), sizeof(Digest));
            else
                ok = digest_leaf(p, &sha, x, &places);
        }
        cetta_native_sha256_finish(&sha, top->digest->bytes);
        --n;
    }
    pl_drop(steps);
    if (!ok)
        return false;
    char digits[41];
    for (size_t i = 0; i < 20; ++i)
        snprintf(digits + 2 * i, 3, "%02x", whole.bytes[i]);
    return meet(p, call->args[1], pl_symbol_atom(p, digits));
}
/* term_singletons/2. A part that is met a second time repeats each variable in
 * it, so it is walked twice, and never again. */
bool pl_term_singletons(Pl *p, const PlCall *call) {
    Scan *s = p->run.scan;
    Atom *root = pl_ordered_image(p, call->args[0]);
    if (pl_is_cyclic(root))
        return pl_error(p, "representation_error", "acyclic_term", NULL);
    PlMap met = {0}, repeated = {0};
    CettaVarMap vars = {0};
    PlVarScope scope;
    pl_guard_vars(&scope, &vars);
    Atom **todo = NULL;
    size_t n = 0, cap = 0;
    pl_new_walk(s);
    PUSH_TEMP(todo, n, cap, root);
    while (n) {
        Atom *x = todo[--n];
        if (!atom_has_vars(x))
            continue;
        const void *key = identity(s, &x);
        if (x->kind == ATOM_VAR) {
            Atom *first = cetta_var_map_lookup(&vars, x->var_id);
            if (first)
                pl_remember(p, &repeated, first, first);
            else if (!cetta_var_map_add(&vars, x->var_id, x))
                pl_exhausted();
        } else if (pl_first_visit(p, &met, key, NULL) || pl_first_visit(p, &repeated, key, NULL))
            for (size_t i = x->expr.len; --i;)
                PUSH_TEMP(todo, n, cap, x->expr.elems[i]);
    }
    pl_drop(todo);
    Atom **single = pl_raw(&p->scratch, (vars.len + 1) * sizeof(*single));
    size_t count = 0;
    for (uint32_t i = 0; i < vars.len; ++i)
        if (!pl_lookup(&repeated, vars.items[i].mapped_var))
            single[count++] = vars.items[i].mapped_var;
    pl_close_vars(&scope);
    return meet(p, call->args[1], pl_atom_list(p, single, count, NULL));
}
