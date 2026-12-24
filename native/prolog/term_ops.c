#include "activation.h"
#include "term_canon.h"
#include "string_ops.h"
#include "utf8.h"

bool pl_term_operation(Name name, unsigned arity, Op op) {
    switch (arity) {
    case 1:
        return pl_type_test_name(name) || !strcmp(name, "ground") ||
               !strcmp(name, "acyclic_term");
    case 2:
        if (*name == '@')
            return !strcmp(name, "@<") || !strcmp(name, "@=<") ||
                   !strcmp(name, "@>") || !strcmp(name, "@>=");
        return op == ARITHMETIC || pl_binary_term_op(op) || !strcmp(name, "subsumes_term") ||
               !strcmp(name, "term_variables") || !strcmp(name, "atom_length") ||
               !strcmp(name, "atom_chars") || !strcmp(name, "atom_codes") ||
               !strcmp(name, "char_code") || !strcmp(name, "=..") ||
               !strcmp(name, "sort") || !strcmp(name, "keysort") || !strcmp(name, "same_term");
    case 3: return !strcmp(name, "arg") || !strcmp(name, "functor") || !strcmp(name, "compare");
    default: return false;
    }
}

/* TERM with the values of its variables. One that contains itself becomes a
 * closed graph. Copies and variable enumeration observe where a back edge
 * first closes. A finite prefix added to the same infinite unfolding can
 * change which free variable is encountered first. */
Atom *pl_ordered_image(Pl *p, Atom *term) {
    Scan *s = p->run.scan;
    term = pl_scan_resolve(p, term);
    if (term->kind == ATOM_VAR || !atom_has_vars(term))
        return term;
    Atom *out = bindings_apply_graph(&s->search.bindings.current, &s->terms, term);
    if (out && s->marked && cetta_cycle_marked(out))
        out = cetta_unify_graph(&s->search, term, s->constructors);
    if (!out)
        pl_exhausted();
    return out;
}
/* Inspect a single constructor. A recursive child remains a graph
 * reference, so arg/3 never unfolds a list spine. */
Atom *pl_open_term(Scan *s, Atom *value) {
    const CettaTermGraphRef *ref = atom_term_graph_ref(value);
    if (ref && term_graph_kind(ref->graph, ref->node) == CETTA_TERM_GRAPH_COMPOUND &&
        !term_graph_arity(ref->graph, ref->node))
        return value;
    Atom *node = term_graph_open_compound(&s->terms, value, s->constructors);
    if (!node)
        pl_exhausted();
    return node;
}
static bool nullary(Scan *s, const Atom *value) {
    if (value->kind == ATOM_EXPR)
        return value->expr.len == 1 && !cetta_term_is_nil(value, s->constructors);
    const CettaTermGraphRef *ref = atom_term_graph_ref(value);
    return ref && term_graph_kind(ref->graph, ref->node) == CETTA_TERM_GRAPH_COMPOUND &&
           !term_graph_arity(ref->graph, ref->node);
}
static bool compound(Scan *s, const Atom *value) {
    return value->kind == ATOM_EXPR ? !cetta_term_is_nil(value, s->constructors) : nullary(s, value);
}
static bool cycle(const Atom *a, void *unused) {
    (void)unused;
    const CettaTermGraphRef *ref = atom_term_graph_ref(a);
    return ref && term_graph_infinite(ref->graph, ref->node);
}
/* All compounds, including a zero-argument application, have the same
 * truth values for the ISO type tests. */
Tag pl_constructor_category(Scan *s, const Atom *v) {
    switch (v->kind) {
    case ATOM_VAR: return VARIABLE;
    case ATOM_SYMBOL: return FUNCTOR;
    case ATOM_EXPR: return cetta_term_is_nil(v, s->constructors) ? PL_NIL : PL_NULLARY;
    case ATOM_GROUNDED:
        if (v->ground.gkind == GV_INT)
            return INTEGER;
        if (v->ground.gkind == GV_FLOAT)
            return REAL;
        if (v->ground.gkind == GV_BIGINT)
            return PL_BIGINT;
        if (v->ground.gkind == GV_RATIONAL)
            return PL_FRACTION;
        if (v->ground.gkind == GV_STRING)
            return PL_TEXT_STRING;
        if (v->ground.gkind == GV_FOREIGN || pl_is_reference(v))
            return PL_OPAQUE;
        if (nullary(s, v))
            return PL_NULLARY;
        pl_exhausted();
    default: pl_exhausted();
    }
}
/* Whether X is a list that ends. Its elements do not matter. */
static bool complete_list(Pl *p, Atom *x) {
    Scan *s = p->run.scan;
    Atom *before = NULL;
    for (size_t n = 1;; ++n) {
        x = pl_scan_resolve(p, x);
        /* The rests of a cyclic list repeat. */
        if (x == before || (before && atom_is_rational_value(x) && atom_eq(x, before)))
            return false;
        if (!(n & (n - 1)))
            before = x;
        x = pl_open_term(s, x);
        if (x->kind != ATOM_EXPR || x->expr.len != 3 || x->expr.elems[0]->kind != ATOM_SYMBOL ||
            x->expr.elems[0]->sym_id != s->constructors.cell)
            return cetta_term_is_nil(x, s->constructors);
        x = x->expr.elems[2];
    }
}
static bool unary_test(Pl *p, Name name, Atom *x) {
    if (!strcmp(name, "is_list"))
        return complete_list(p, x);
    if (!strcmp(name, "ground"))
        return !atom_has_vars(pl_ordered_image(p, x));
    if (!strcmp(name, "acyclic_term") || !strcmp(name, "cyclic_term")) {
        bool positive = *name == 'c';
        Atom *term = pl_ordered_image(p, x);
        if (!atom_structural_has_rational(term))
            return !positive;
        bool complete = false;
        bool found = atom_graph_any_checked(term, cycle, NULL, NULL, SIZE_MAX, &complete);
        if (!complete)
            pl_exhausted();
        return found == positive;
    }
    Atom *v = pl_open_term(p->run.scan, pl_scan_resolve(p, x));
    Tag tag = pl_constructor_category(p->run.scan, v);
    if (!strcmp(name, "string"))
        return tag == PL_TEXT_STRING;
    return pl_type_test(name, tag, tag == PL_NULLARY) > 0;
}
static const Atom *identity_input(void *ctx, const Atom *variable) {
    return pl_scan_resolve(ctx, variable);
}
static bool comparison(Pl *p, Atom *a, Atom *b, bool subsumes) {
    Scan *s = p->run.scan;
    CettaTermMatchStatus status;
    if (subsumes) {
        CettaTermMatchPair pair = {pl_ordered_image(p, a), pl_ordered_image(p, b)};
        CettaTermMatch images;
        status = term_graph_match_compounds(&s->terms, &pair, 1, CETTA_TERM_MATCH_FORWARD,
                                            s->constructors, s->equal, &images);
    } else if (atom_has_vars(a) || atom_has_vars(b))
        status = term_graph_equal_under(a, b, s->constructors, s->equal, identity_input, p);
    else
        status = term_graph_equal_compounds(a, b, s->constructors, s->equal);
    if (status == CETTA_TERM_MATCH_OK)
        return true;
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return false;
    pl_exhausted();
}

/* Record age in logical first-occurrence order. A copy opens all
 * variables and its root in one frame, including graph parameters. */
PlFrame *pl_variable_frame(Scan *s, Atom *value) {
    /* An expression whose only variable is an immediate child
     * already carries that variable's identity. */
    Atom *only = value->kind == ATOM_VAR ? value : NULL;
    if (value->kind == ATOM_EXPR && !atom_structural_has_rational(value) &&
        !var_id_is_none(atom_single_variable_id(value))) {
        for (size_t i = 1; i < value->expr.len; ++i) {
            Atom *child = value->expr.elems[i];
            if (atom_has_vars(child)) {
                if (child->kind == ATOM_VAR)
                    only = child;
                break;
            }
        }
    }
    if (only) {
        PlFrame *f = pl_raw(&s->terms, sizeof(*f) + 2 * sizeof(Atom *));
        *f = (PlFrame){.count = 1};
        f->slots[0] = only;
        return f;
    }
    CettaVarMap vars;
    if (term_graph_compound_variables(value, s->constructors, &vars) != CETTA_TERM_MATCH_OK)
        pl_exhausted();
    size_t bytes = sizeof(PlFrame) + ((size_t)vars.len + 1) * sizeof(Atom *);
    if (!arena_try_reserve(&s->terms, bytes)) {
        cetta_var_map_free(&vars);
        pl_exhausted();
    }
    PlFrame *f = arena_alloc(&s->terms, bytes);
    *f = (PlFrame){.count = vars.len};
    for (uint32_t i = 0; i < vars.len; i++)
        f->slots[i] = vars.items[i].mapped_var;
    cetta_var_map_free(&vars);
    return f;
}
/* A copy with variables of its own, and with places in a program that assigns
 * arguments. A variable of the copy is the argument in which the walk first
 * meets it. In a term that is BUILT, an argument of an enclosing term takes it
 * over. If something waits for the variable, it is no argument: it is made
 * where the walk meets it, and the arguments refer to it. */
typedef struct {
    Pl *p;
    Arena *pool;
    PlMap seen; /* the copies of compounds, pending until they are finished */
    CettaVarMap vars;
    CettaVarMap waited; /* something waits for these, */
    Atom *const *lists; /* by these lists, which are copied, too */
    size_t listed;
    PlMade made;
    Atom *shared;   /* this part is taken over as it is, */
    Atom *taken;    /* where it lasts, */
    Atom *link;     /* through a variable that refers to it */
    PlMap *closed;  /* so are these */
    bool built;
    bool anew;    /* no part is shared with the original */
    bool live;    /* its variables have values */
    bool foreign; /* it lies elsewhere than what is copied from it */
    bool lasting; /* it survives a retry */
    bool cycles;  /* it can contain itself */
} Copier;
typedef struct {
    Atom *source, *draft;
    const void *key;
    ArenaMark start;
    CettaExprLen next;
    bool places, changed;
} CopyLayer;
static Atom *copied_leaf(Copier *c, Atom *x) {
    if (!c->foreign || (x->kind == ATOM_SYMBOL && x->arena_id == c->pool->identity))
        return x;
    Atom *out = x->kind == ATOM_SYMBOL ? atom_symbol_canonical(x->sym_id) : atom_deep_copy(c->pool, x);
    if (!out)
        pl_exhausted();
    return out;
}
/* A slot of a frame does not survive a retry. */
static Atom *new_variable(Copier *c) {
    Scan *s = c->p->run.scan;
    return c->lasting ? pl_field(s, c->pool, pl_new_fields(s, 1))
                      : pl_new_variable(c->p, c->pool, &c->made);
}
static Atom *copied_variable(Copier *c, const Atom *v) {
    Atom *known = cetta_var_map_lookup(&c->vars, v->var_id);
    if (!known) {
        known = new_variable(c);
        if (!cetta_var_map_add(&c->vars, v->var_id, known))
            pl_exhausted();
    }
    return known;
}
static bool waited_in(const Copier *c, const Atom *v) {
    return c->waited.len && cetta_var_map_position(&c->waited, v->var_id) != SIZE_MAX;
}
/* The copy of X, pending if X contains itself and its copy is being made. NULL
 * for a variable that is new and for a compound that is still to be walked. X
 * becomes what is to be walked then, a part of a closed graph opened. KEY
 * stands for that part each time it is met. */
static Atom *copied_part(Copier *c, Atom **from, const void **key) {
    Scan *s = c->p->run.scan;
    for (;;) {
        Atom *x = c->live ? pl_scan_resolve(c->p, *from) : *from;
        *key = *from = x;
        if (x->kind == ATOM_VAR)
            return cetta_var_map_lookup(&c->vars, x->var_id);
        if (x == c->shared) {
            /* An open one stays where it is, linked. */
            if (!c->taken)
                c->taken = atom_has_vars(x) ? x : pl_lasting_term(c->p, x);
            return c->taken;
        }
        bool graph = atom_is_rational_value(x);
        if (!graph && c->closed && (!atom_has_vars(x) || pl_lookup(c->closed, x) == x))
            return x;
        if (graph && !(*key = term_graph_assumption_key(&s->keys, x, 0)))
            pl_exhausted();
        if (!graph && (x->kind != ATOM_EXPR || x->expr.len < 2))
            return copied_leaf(c, x);
        Atom *known = pl_lookup(&c->seen, *key);
        if (known)
            return known;
        if (!graph)
            return NULL;
        c->cycles = true;
        *from = pl_open_term(s, x);
        if ((*from)->kind != ATOM_VAR)
            return (*from)->kind == ATOM_EXPR && (*from)->expr.len > 1 ? NULL
                                                                       : copied_leaf(c, *from);
    }
}
static CopyLayer copied_layer(Copier *c, Atom *x, const void *key) {
    Pl *p = c->p;
    CettaExprLen n = x->expr.len;
    CopyLayer l = {.source = x, .key = key, .start = arena_mark(c->pool), .next = 1,
                   .places = pl_assigned(p, pl_symbol_spelling(p, x->expr.elems[0]->sym_id), n - 1),
                   .changed = c->anew || (c->foreign && x->arena_id != c->pool->identity)};
    if (!(l.draft = atom_expr_builder_begin(c->pool, n)))
        pl_exhausted();
    if (c->cycles)
        pl_remember(p, &c->seen, key, pl_pend(l.draft));
    l.draft->expr.elems[0] = copied_leaf(c, x->expr.elems[0]);
    l.changed |= l.places;
    Scan *s = p->run.scan;
    uint32_t first = l.places ? pl_new_fields(s, n - 1) : 0;
    bool part_before = false;
    for (CettaExprLen i = 1; i < n; ++i) {
        Atom **at = &l.draft->expr.elems[i], *a = x->expr.elems[i];
        *at = first ? pl_field(s, c->pool, first + i - 1) : NULL;
        if (first)
            continue;
        if (c->live)
            a = pl_scan_resolve(p, a);
        if (a->kind != ATOM_VAR) {
            part_before |= atom_is_rational_value(a) || (a->kind == ATOM_EXPR && a->expr.len > 1);
            continue;
        }
        l.changed = true;
        if (waited_in(c, a))
            continue;
        if (part_before && !cetta_var_map_lookup(&c->vars, a->var_id))
            *at = pl_pend(new_variable(c));
        else
            *at = copied_variable(c, a);
    }
    return l;
}
static Atom *copied(Copier *c, Atom *root) {
    Pl *p = c->p;
    Scan *s = p->run.scan;
    CopyLayer local[16], *layers = local;
    size_t n = 0, cap = 16;
    const void *key;
    Atom *x = root, *value = copied_part(c, &x, &key);
    if (!value && x->kind == ATOM_VAR)
        value = copied_variable(c, x);
    if (value)
        return value;
    layers[n++] = copied_layer(c, x, key);
    for (;;) {
        bool own = false;
        CopyLayer *l = &layers[n - 1];
        if (l->next < l->source->expr.len) {
            Atom **at = &l->draft->expr.elems[l->next];
            bool reserved = pl_pending(*at);
            if (!l->places && *at && !reserved) {
                ++l->next;
                continue;
            }
            if (reserved)
                *at = pl_pend(*at);
            x = l->source->expr.elems[l->next];
            if (!(value = copied_part(c, &x, &key))) {
                if (x->kind != ATOM_VAR) {
                    if (n == cap)
                        layers = pl_spill(layers, local, &cap, sizeof(*layers));
                    layers[n++] = copied_layer(c, x, key);
                    continue;
                }
                /* A new variable in such an argument is the argument. */
                if (*at && !waited_in(c, x)) {
                    if (!cetta_var_map_add(&c->vars, x->var_id, *at))
                        pl_exhausted();
                    ++l->next;
                    continue;
                }
                value = copied_variable(c, x);
            }
            own = x->kind == ATOM_VAR && waited_in(c, x);
            if (reserved) {
                *at = c->built && !own ? pl_claim(p, *at, value) : value;
                ++l->next;
                continue;
            }
        } else {
            if (l->changed) {
                if (!(value = atom_expr_builder_finish(c->pool, l->draft)))
                    pl_exhausted();
            } else {
                arena_reset(c->pool, l->start);
                value = l->source;
            }
            pl_remember(p, &c->seen, l->key, value);
            if (!--n)
                break;
            l = &layers[n - 1];
        }
        Atom **at = &l->draft->expr.elems[l->next];
        bool closes = pl_pending(value), links = !closes && value == c->taken && atom_has_vars(value);
        if (closes)
            value = pl_mark(p, c->pool, pl_pend(value));
        if (!l->places && !closes && !links) {
            *at = value;
            l->changed |= value != l->source->expr.elems[l->next];
        } else if (!l->places && links && c->link)
            *at = c->link;
        else {
            if (!l->places)
                *at = new_variable(c);
            if (links && !l->places)
                c->link = *at;
            /* Without a mark and without a change that can be undone, no
             * cycle leads through the old value, now or after a retry. */
            if (links && (s->marked || s->replaced))
                pl_link(p, *at, value);
            else if (own || (!c->built && value->kind == ATOM_VAR))
                pl_refer(p, *at, value, c->lasting);
            else if (c->lasting)
                pl_hold(p, *at, value);
            else
                pl_into_place(p, *at, value);
        }
        l->changed |= closes || links;
        ++l->next;
    }
    if (layers != local)
        pl_drop(layers);
    return value;
}
static void copy_all(Copier *c, Atom **items, size_t n) {
    ArenaMark before = arena_mark(&c->p->scratch);
    cetta_var_map_init(&c->vars);
    cetta_var_map_init(&c->waited);
    c->cycles = c->live && c->p->run.scan->marked;
    for (size_t i = 0; i < c->listed; ++i)
        if (c->lists[i])
            pl_waited_variables(c->p, c->lists[i], c->live, &c->waited);
    for (size_t i = 0; i < n; ++i)
        if (items[i])
            items[i] = copied(c, items[i]);
    cetta_var_map_free(&c->waited);
    cetta_var_map_free(&c->vars);
    if (c->cycles)
        term_graph_assumptions_free(&c->p->run.scan->keys);
    arena_reset(&c->p->scratch, before);
}
/* The images ITEMS, which can share variables, become terms of the program.
 * The last LISTED of them tell what waits for the variables. */
void pl_build_images(Pl *p, Atom **items, size_t n, size_t listed) {
    copy_all(&(Copier){.p = p, .pool = &p->run.scan->terms, .built = true,
                       .lists = items + n - listed, .listed = listed}, items, n);
}
/* The parts of a term without any variable that do not contain themselves. */
static void find_closed(Pl *p, PlMap *closed, Atom *root) {
    typedef struct {
        Atom *term;
        CettaExprLen next;
        bool closed;
    } Open;
    Open local[16], *stack = local;
    size_t n = 0, cap = 16;
    Atom *x = pl_scan_resolve(p, root);
    for (;;) {
        Atom *known = x->kind == ATOM_VAR || !atom_has_vars(x) ? NULL : pl_lookup(closed, x);
        bool graph = atom_is_rational_value(x), is = known ? known == x : !graph && !atom_has_vars(x);
        if (!known && !is && !graph && x->kind == ATOM_EXPR) {
            if (n == cap)
                stack = pl_spill(stack, local, &cap, sizeof(*stack));
            stack[n++] = (Open){x, 1, true};
            /* It is not closed if it is met again before it is done. */
            pl_remember(p, closed, x, x->expr.elems[0]);
        } else if (n)
            stack[n - 1].closed &= is;
        while (n && stack[n - 1].next == stack[n - 1].term->expr.len) {
            Open done = stack[--n];
            if (done.closed)
                pl_remember(p, closed, done.term, done.term);
            if (n)
                stack[n - 1].closed &= done.closed;
        }
        if (!n)
            break;
        x = pl_scan_resolve(p, stack[n - 1].term->expr.elems[stack[n - 1].next++]);
    }
    if (stack != local)
        pl_drop(stack);
}
/* copy_term/2 shares the parts without variables, duplicate_term/2 does not.
 * If TERM WAITS, it is a pair from pl_with_waiting. */
Atom *pl_copied_term(Pl *p, Atom *term, bool duplicate, bool waits) {
    ArenaMark before = arena_mark(&p->scratch);
    PlMap closed = {0};
    if (!duplicate)
        find_closed(p, &closed, term);
    copy_all(&(Copier){.p = p, .pool = &p->run.scan->terms, .live = true, .anew = duplicate,
                       .lists = waits ? &term->expr.elems[2] : NULL, .listed = waits,
                       .closed = duplicate ? NULL : &closed}, &term, 1);
    arena_reset(&p->scratch, before);
    return term;
}
/* A copy that survives a retry and shares no compound with the original, as
 * somebody can assign its arguments later. OLD is what it replaces: a value
 * that is built from the old one takes that part over, and OLD is NULL
 * afterwards unless that part has to be linked. An IMAGE has no values for its
 * variables in the store. If VALUE WAITS, it is a pair from pl_with_waiting. */
Atom *pl_lasting_copy(Pl *p, Atom *value, Atom **old, bool image, bool waits) {
    Arena *pool = pl_kept(p->run.scan);
    Copier c = {.p = p, .pool = pool, .live = !image, .lasting = true, .foreign = true, .anew = true,
                .lists = waits ? &value->expr.elems[2] : NULL, .listed = waits,
                .shared = old && (*old)->kind == ATOM_EXPR ? *old : NULL};
    copy_all(&c, &value, 1);
    if (old && (!c.taken || c.taken->arena_id == pool->identity))
        *old = NULL;
    if (atom_has_vars(value))
        p->run.scan->held = p->run.scan->placed;
    return value;
}
/* The term itself, with its variables and places, where a retry leaves it. */
Atom *pl_lasting_term(Pl *p, Atom *value) {
    Scan *s = p->run.scan;
    AtomDeepCopySession *copy = atom_deep_copy_session_new(pl_kept(s));
    Atom *out = copy ? atom_deep_copy_session_copy(copy, value) : NULL;
    atom_deep_copy_session_free(copy);
    if (!out)
        pl_exhausted();
    if (atom_has_vars(out))
        s->held = s->placed;
    return out;
}
/* The term of a record kept outside the store, with variables of its own. */
Atom *pl_fresh_image(Pl *p, Atom *value) {
    if (pl_assigns(p) || atom_has_vars(value))
        copy_all(&(Copier){.p = p, .pool = &p->run.scan->terms, .foreign = true}, &value, 1);
    return value;
}
/* The same for a pair from pl_with_waiting. */
Atom *pl_fresh_pair(Pl *p, Atom *pair) {
    copy_all(&(Copier){.p = p, .pool = &p->run.scan->terms, .foreign = true,
                       .lists = &pair->expr.elems[2], .listed = 1}, &pair, 1);
    return pair;
}
Atom *pl_atom_list(Pl *p, Atom *const *items, size_t count, Atom *rest) {
    Scan *s = p->run.scan;
    if (!rest)
        rest = cetta_term_nil(&s->terms, s->constructors);
    Atom *dot = atom_symbol_id(&s->terms, s->constructors.cell);
    if (!pl_assigns(p)) {
        while (count)
            rest = atom_expr3(&s->terms, dot, items[--count], rest);
        return rest;
    }
    bool places = pl_assigned(p, p->list_cons, 2);
    if (!places || !count)
        rest = pl_settle(p, rest);
    if (count > INT32_MAX / 2)
        pl_exhausted();
    uint32_t first = places && count ? pl_new_fields(s, 2 * (uint32_t)count) : 0;
    ArenaMark before = arena_mark(&p->scratch);
    Atom **heads = pl_raw(&p->scratch, count * sizeof(*heads));
    for (size_t i = 0; i < count; ++i) {
        heads[i] = places ? pl_field(s, &s->terms, first + 2 * i) : pl_settle(p, items[i]);
        if (places)
            pl_into_place(p, heads[i], items[i]);
    }
    while (count) {
        Atom *tail = rest;
        if (places) {
            tail = pl_field(s, &s->terms, first + 2 * --count + 1);
            pl_into_place(p, tail, rest);
        } else
            --count;
        rest = atom_expr3(&s->terms, dot, heads[count], tail);
    }
    arena_reset(&p->scratch, before);
    return rest;
}
static Atom *list(Pl *p, Atom *const *items, size_t count) {
    return pl_atom_list(p, items, count, NULL);
}
static Term *pl_fault_culprit(Pl *p, Atom *term) {
    return pl_observe_term(p, p->run.scan->projection, term);
}
static bool type_error(Pl *p, Name type, Atom *value) {
    return pl_type(p, type, pl_fault_culprit(p, value));
}
/* The shared symbol already has its exact byte span. A zero byte is
 * an ordinary Unicode scalar here, even in the middle of an atom. */
static bool atom_length(Pl *p, Atom *x, Atom *y) {
    Atom *a = pl_open_term(p->run.scan, pl_scan_resolve(p, x));
    if (a->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (a->kind != ATOM_SYMBOL)
        return type_error(p, "atom", x);
    Atom *length = pl_scan_resolve(p, y);
    if (length->kind != ATOM_VAR) {
        if (length->kind != ATOM_GROUNDED || length->ground.gkind != GV_INT)
            return type_error(p, "integer", y);
        if (length->ground.ival < 0)
            return pl_domain(p, "not_less_than_zero", pl_fault_culprit(p, y));
    }
    SymbolSpelling text = symbol_spelling(p->symbols, a->sym_id);
    size_t n;
    if (!cetta_utf8_count(text.bytes, text.len, &n, NULL))
        pl_exhausted();
    if (length->kind != ATOM_VAR)
        return (uint64_t)length->ground.ival == n;
    Scan *s = p->run.scan;
    Atom *value = atom_int(&s->terms, (int64_t)n);
    if (!value)
        pl_exhausted();
    return supply(p, y, value, CETTA_CYCLE_CLOSE);
}

static bool extent(Pl *p, Atom *orig, Atom *xs, size_t *n, bool *open) {
    CettaTermMatchStatus status = term_graph_compound_list(xs, p->run.scan->constructors, n, open);
    if (status == CETTA_TERM_MATCH_OK)
        return true;
    if (status == CETTA_TERM_MATCH_MISMATCH)
        return type_error(p, "list", orig);
    pl_exhausted();
}
/* ISO rejects a result that no list can match. SWI-Prolog lets it fail. */
bool pl_list_output(Pl *p, Atom *value) {
    size_t n;
    bool partial;
    return pl_swi(p) || extent(p, value, pl_ordered_image(p, value), &n, &partial);
}
static bool sortable_pair(Pl *p, Atom *item, bool open) {
    if (item->kind == ATOM_VAR)
        return open || pl_instantiation(p);
    return (item->kind == ATOM_EXPR && item->expr.len == 3 &&
            atom_is_symbol(item->expr.elems[0], "-")) || type_error(p, "pair", item);
}
static bool sorted(Pl *p, Atom *x, Atom *y, bool keys, bool unique) {
    Scan *s = p->run.scan;
    Atom *xs = pl_ordered_image(p, x), *ys;
    size_t n, outputs;
    bool partial;
    if (!extent(p, x, xs, &n, &partial))
        return false;
    if (partial)
        return pl_instantiation(p);
    ys = pl_ordered_image(p, y);
    if (pl_swi(p))
        outputs = 0;
    else if (!extent(p, y, ys, &outputs, &partial))
        return false;
    if (n > SIZE_MAX / sizeof(Atom *))
        pl_exhausted();
    ArenaMark mark = arena_mark(&p->scratch);
    /* Order decides on the images. The result has the elements themselves
     * where they can be told apart from their images. */
    typedef struct { Atom *image, *element; } Item;
    bool live = pl_assigns(p);
    size_t width = live ? sizeof(Item) : sizeof(Atom *);
    char *items = n ? pl_raw(&p->scratch, n * width) : NULL;
    for (size_t i = 0; i < n; ++i) {
        Atom *node = pl_open_term(s, xs);
        Atom *item = node->expr.elems[1];
        if (keys)
            item = pl_open_term(s, item);
        *(Atom **)(items + i * width) = item;
        if (live) {
            Atom *cell = pl_open_term(s, pl_scan_resolve(p, x));
            ((Item *)items)[i].element = cell->expr.elems[1];
            x = cell->expr.elems[2];
        }
        if (keys && !sortable_pair(p, item, false))
            goto invalid;
        xs = node->expr.elems[2];
    }
    for (size_t i = 0; keys && i < outputs; ++i) {
        Atom *node = pl_open_term(s, ys);
        if (!sortable_pair(p, pl_open_term(s, node->expr.elems[1]), true))
            goto invalid;
        ys = node->expr.elems[2];
    }
    n = pl_sort_active(p, (Atom **)items, n, width, keys, unique);
    for (size_t i = 0; live && i < n; ++i)
        ((Atom **)items)[i] = ((Item *)items)[i].element;
    Atom *result = list(p, (Atom **)items, n);
    arena_reset(&p->scratch, mark);
    if (!result)
        pl_exhausted();
    return meet(s, y, result, CETTA_CYCLE_CLOSE);
invalid:
    arena_reset(&p->scratch, mark);
    return false;
}
/* The term domain stores ordinary UTF-8 byte spans, including U+0000.
 * Only the reader and the images of calls need escaped spellings. */
static Atom *text_symbol(Pl *p, const uint8_t *bytes, size_t size) {
    SymbolId id = symbol_try_intern_bytes(p->symbols, bytes, size);
    Atom *a = id ? atom_symbol_id(&p->run.scan->terms, id) : NULL;
    if (!a)
        pl_exhausted();
    return a;
}
static bool character(Pl *p, Atom *raw, Atom *value, bool codes, uint32_t *scalar) {
    if (value->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (codes) {
        if (value->kind != ATOM_GROUNDED || value->ground.gkind != GV_INT)
            return type_error(p, "integer", raw);
        uint64_t n = value->ground.ival;
        if (n > 0x10ffff || !cetta_utf8_scalar_valid((uint32_t)n))
            return pl_error(p, "representation_error", "character_code", NULL);
        *scalar = n;
        return true;
    }
    if (value->kind == ATOM_SYMBOL) {
        SymbolSpelling t = symbol_spelling(p->symbols, value->sym_id);
        uint32_t width;
        if (cetta_utf8_decode_one((const uint8_t *)t.bytes, t.len, 0, scalar, &width) &&
            width == t.len)
            return true;
    }
    return type_error(p, "character", raw);
}
/* The text of an atom, and in the SWI profile of a string or a number. */
static bool atomic_text(Pl *p, Atom *v, SymbolSpelling *text) {
    if (v->kind == ATOM_SYMBOL) {
        *text = symbol_spelling(p->symbols, v->sym_id);
        return true;
    }
    Tag tag = pl_constructor_category(p->run.scan, v);
    if (!pl_swi(p) || (tag != PL_TEXT_STRING && !pl_number(tag)))
        return false;
    if (tag == PL_TEXT_STRING)
        *text = (SymbolSpelling){v->ground.sval, (uint32_t)atom_string_len(v)};
    else {
        Name number = pl_atomic_text(p, pl_observe_term(p, NULL, v));
        *text = (SymbolSpelling){number, (uint32_t)strlen(number)};
    }
    return true;
}
static Atom *text_value(Pl *p, bool string, const uint8_t *bytes, size_t n) {
    if (!string)
        return text_symbol(p, bytes, n);
    Atom *a = atom_string_n(&p->run.scan->terms, (const char *)bytes, n);
    if (!a)
        pl_exhausted();
    return a;
}

/* Split points are byte offsets in the interned atom. Only complete
 * scalar boundaries produce choices, including the two empty ends. */
bool pl_next_split(Pl *p, Goal *g) {
    PlSplit *s = g->retry.data;
    const uint8_t *bytes = (const uint8_t *)s->text.bytes;
    size_t i = g->retry.pos, n = s->text.len;
    if (i < n) {
        g->retry.pos = cetta_utf8_advance(s->text.bytes, n, i, 1);
        pl_choice(p, g);
    }
    return meet(p->run.scan, s->left, text_value(p, s->string, bytes, i), CETTA_CYCLE_CLOSE) &&
           meet(p->run.scan, s->right, text_value(p, s->string, bytes + i, n - i),
                CETTA_CYCLE_CLOSE);
}

Goal *pl_concat_goal(Pl *p, Goal *g, Atom *const *args, bool string) {
    p->context = string ? "string_concat" : "atom_concat";
    p->context_arity = 3;
    Scan *s = p->run.scan;
    Goal *ready = pl_goal(p, FAIL, g->next, g->handler, g->cut);
    SymbolSpelling spans[3] = {0};
    for (unsigned i = 0; i < 3; i++) {
        Atom *v = pl_open_term(s, pl_scan_resolve(p, args[i]));
        if (v->kind == ATOM_VAR)
            continue;
        if (!atomic_text(p, v, &spans[i])) {
            type_error(p, pl_swi(p) ? "string" : "atom", args[i]);
            return ready;
        }
    }
    SymbolSpelling a = spans[0], b = spans[1], whole = spans[2];
    bool ok;
    if (a.bytes && b.bytes) {
        size_t len = (size_t)a.len + b.len;
        if (whole.bytes) {
            ok = len == whole.len && !memcmp(whole.bytes, a.bytes, a.len) &&
                 !memcmp(whole.bytes + a.len, b.bytes, b.len);
        } else {
            if (len < a.len)
                pl_exhausted();
            uint8_t *bytes = pl_raw(&s->terms, len ? len : 1);
            memcpy(bytes, a.bytes, a.len);
            memcpy(bytes + a.len, b.bytes, b.len);
            ok = meet(s, args[2], text_value(p, string, bytes, len), CETTA_CYCLE_CLOSE);
        }
    } else if (!whole.bytes) {
        pl_instantiation(p);
        return ready;
    } else if (!a.bytes && !b.bytes) {
        PlSplit *split = pl_raw(&s->terms, sizeof(*split));
        *split = (PlSplit){args[0], args[1], whole, string};
        ready->op = NEXT_SPLIT;
        ready->retry.data = split;
        ready->retry.pos = 0;
        return ready;
    } else {
        SymbolSpelling known = a.bytes ? a : b;
        if (known.len > whole.len)
            return ready;
        size_t remaining = whole.len - known.len;
        if (memcmp(known.bytes, whole.bytes + (a.bytes ? 0 : remaining), known.len))
            return ready;
        const uint8_t *start = (const uint8_t *)whole.bytes + (a.bytes ? a.len : 0);
        ok = meet(s, args[a.bytes ? 1 : 0], text_value(p, string, start, remaining),
                  CETTA_CYCLE_CLOSE);
    }
    if (ok)
        ready->op = SUCCEED;
    return ready;
}

static bool char_code(Pl *p, Atom *x, Atom *a, Atom *y) {
    Scan *s = p->run.scan;
    Atom *b = pl_open_term(s, pl_scan_resolve(p, y));
    uint32_t ch;
    if (a->kind == ATOM_VAR) {
        if (!character(p, y, b, true, &ch))
            return false;
        uint8_t bytes[4];
        size_t n = cetta_utf8_encode(ch, bytes);
        return meet(s, x, text_symbol(p, bytes, n), CETTA_CYCLE_CLOSE);
    }
    if (!character(p, x, a, false, &ch))
        return false;
    if (b->kind == ATOM_VAR)
        return meet(s, y, atom_int(&s->terms, ch), CETTA_CYCLE_CLOSE);
    uint32_t other;
    return character(p, y, b, true, &other) && other == ch;
}
static bool characters(Pl *p, Atom *x, Atom *a, Atom *y, bool codes) {
    Scan *s = p->run.scan;
    if (a->kind != ATOM_VAR && a->kind != ATOM_SYMBOL)
        return type_error(p, "atom", x);
    size_t n;
    bool partial;
    if (!extent(p, y, pl_ordered_image(p, y), &n, &partial))
        return false;
    if (partial && a->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (n > (SIZE_MAX - 1) / 4)
        pl_exhausted();
    uint8_t *bytes = pl_raw(&s->terms, n * 4 + 1);
    size_t len = 0;
    Atom *cursor = y;
    for (size_t i = 0; i < n; ++i) {
        Atom *cell = pl_open_term(s, pl_scan_resolve(p, cursor));
        Atom *raw = cell->expr.elems[1], *item = pl_open_term(s, pl_scan_resolve(p, raw));
        cursor = cell->expr.elems[2];
        if (item->kind == ATOM_VAR) {
            partial = true;
            continue;
        }
        uint32_t ch;
        bool code = pl_swi(p) ? item->kind != ATOM_SYMBOL : codes;
        if (!character(p, raw, item, code, &ch))
            return false;
        len += cetta_utf8_encode(ch, bytes + len);
    }
    if (a->kind == ATOM_VAR) {
        if (partial)
            return pl_instantiation(p);
        return meet(s, x, text_symbol(p, bytes, len), CETTA_CYCLE_CLOSE);
    }
    SymbolSpelling text = symbol_spelling(p->symbols, a->sym_id);
    if (!partial)
        return text.len == len && !memcmp(text.bytes, bytes, len);
    /* All supplied elements have passed validation, including those
     * after an unbound element. Unify the whole list in one trial. */
    const uint8_t *input = (const uint8_t *)text.bytes;
    Atom *nil = s->constructors.nil_is_term ? cetta_term_nil(&s->terms, s->constructors)
                                            : atom_symbol_canonical(s->constructors.nil);
    Atom *dot = atom_symbol_canonical(s->constructors.cell);
    if (!nil || !dot)
        pl_exhausted();
    AtomExprHead head;
    atom_expr_head_init(&head, dot);
    Atom *xs = nil;
    for (size_t end = text.len; end;) {
        size_t start = end - 1;
        while (start && (input[start] & 0xc0) == 0x80)
            --start;
        uint32_t ch, width;
        if (!cetta_utf8_decode_one(input, end, start, &ch, &width))
            pl_exhausted();
        Atom *item = codes ? atom_int(&s->terms, ch) : text_symbol(p, input + start, width);
        if (!item || !(xs = atom_expr_headed3(&s->terms, &head, dot, item, xs)))
            pl_exhausted();
        end = start;
    }
    return meet(s, y, xs, CETTA_CYCLE_CLOSE);
}

/* Whether a list has only codes, or only characters. */
static bool plain_list(Pl *p, Atom *list) {
    Scan *s = p->run.scan;
    bool chars = false, open;
    size_t n;
    if (term_graph_compound_list(list, s->constructors, &n, &open) != CETTA_TERM_MATCH_OK || open)
        return false;
    for (size_t i = 0; i < n; i++) {
        Atom *cell = pl_open_term(s, list), *x = pl_open_term(s, cell->expr.elems[1]);
        uint32_t c, width;
        if (!i)
            chars = x->kind == ATOM_SYMBOL;
        if (chars) {
            if (x->kind != ATOM_SYMBOL)
                return false;
            SymbolSpelling t = symbol_spelling(p->symbols, x->sym_id);
            if (!cetta_utf8_decode_one((const uint8_t *)t.bytes, t.len, 0, &c, &width) ||
                width != t.len)
                return false;
        } else if (x->kind != ATOM_GROUNDED || x->ground.gkind != GV_INT ||
                   (uint64_t)x->ground.ival > 0x10ffff ||
                   !cetta_utf8_scalar_valid((uint32_t)x->ground.ival))
            return false;
        list = cell->expr.elems[2];
    }
    return true;
}
/* The operations of text on an atom, or on a list that gives one. SWI's
 * accept more, and report other errors: see pl_text. */
static bool plain_text(Pl *p, Name name, Atom *x, Atom *y) {
    Atom *a = pl_scan_resolve(p, x), *b = pl_scan_resolve(p, y);
    if (a->kind == ATOM_SYMBOL)
        return b->kind == ATOM_VAR && strcmp(name, "char_code");
    return a->kind == ATOM_VAR && !strncmp(name, "atom_c", 6) && plain_list(p, pl_ordered_image(p, y));
}
static bool text_operation(Name name, unsigned arity) {
    return arity == 2 && (!strcmp(name, "atom_length") || !strcmp(name, "atom_chars") ||
                          !strcmp(name, "atom_codes") || !strcmp(name, "char_code"));
}
/* A term of the program with these arguments. */
static Atom *compose(Pl *p, Atom *name, Atom *const *args, uint32_t n) {
    Scan *s = p->run.scan;
    Atom *term = atom_expr_builder_begin(&s->terms, n + 1);
    if (!term)
        pl_exhausted();
    term->expr.elems[0] = name;
    uint32_t first =
        pl_assigned(p, pl_symbol_spelling(p, name->sym_id), n) ? pl_new_fields(s, n) : 0;
    for (uint32_t i = 0; i < n; ++i) {
        term->expr.elems[i + 1] = first ? pl_field(s, &s->terms, first + i) : pl_settle(p, args[i]);
        if (first)
            pl_into_place(p, term->expr.elems[i + 1], args[i]);
    }
    if (!(term = atom_expr_builder_finish(&s->terms, term)))
        pl_exhausted();
    return term;
}
static bool construct(Pl *p, Atom *x, Atom *name, uint64_t n, Atom *items) {
    Scan *s = p->run.scan;
    if (name->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (compound(s, name))
        return type_error(p, n ? "atom" : "atomic", name);
    if (!n)
        return meet(s, x, name, CETTA_CYCLE_CLOSE);
    if (name->kind != ATOM_SYMBOL)
        return type_error(p, "atom", name);
    if (n > PL_MAX_ARITY)
        return pl_error(p, "representation_error", "max_arity", NULL);
    Atom *term = atom_expr_builder_begin(&s->terms, n + 1);
    if (!term)
        pl_exhausted();
    term->expr.elems[0] = name;
    bool numbered = pl_assigns(p), places = !items && numbered;
    if (numbered && !places)
        places = pl_assigned(p, pl_symbol_spelling(p, name->sym_id), n);
    uint32_t first = places ? pl_new_fields(s, (uint32_t)n) : 0;
    for (size_t i = 1; places && i <= n; i++)
        term->expr.elems[i] = pl_field(s, &s->terms, first + i - 1);
    if (items) {
        for (size_t i = 1; i <= n; i++) {
            Atom *cons = pl_open_term(s, pl_scan_resolve(p, items));
            if (places)
                pl_into_place(p, term->expr.elems[i], cons->expr.elems[1]);
            else
                term->expr.elems[i] = pl_settle(p, cons->expr.elems[1]);
            items = cons->expr.elems[2];
        }
    } else if (!places) {
        PlFrame *f = pl_raw(&s->terms, sizeof(*f) + n * sizeof(Atom *));
        *f = (PlFrame){.count = n, .parent = s->frames};
        pl_fresh_slots(s, f, 0);
        s->frames = f;
        memcpy(term->expr.elems + 1, f->slots, n * sizeof(Atom *));
    }
    return meet(s, x, atom_expr_builder_finish(&s->terms, term), CETTA_CYCLE_CLOSE);
}
static bool list_cell(const Scan *s, const Atom *x) {
    return x->kind == ATOM_EXPR && x->expr.len == 3 && x->expr.elems[0]->kind == ATOM_SYMBOL &&
           x->expr.elems[0]->sym_id == s->constructors.cell;
}
/* What follows the N cells of the list X, or NULL if they lead back to
 * themselves or into a closed graph. No element is looked at. */
static Atom *list_end(Pl *p, Atom *x, size_t *n) {
    PlRound round = {0};
    for (*n = 0;; ++*n) {
        x = (Atom *)pl_scan_resolve(p, x);
        if (!list_cell(p->run.scan, x))
            return atom_is_rational_value(x) ? NULL : x;
        if (pl_comes_back(&round, x))
            return NULL;
        x = x->expr.elems[2];
    }
}
/* SWI-Prolog unifies the N parts of a term with the list Y one by one and
 * names the first rest of Y that is none. */
static bool parts(Pl *p, Atom *const *items, size_t n, Atom *y) {
    Scan *s = p->run.scan;
    for (size_t i = 0; i <= n; ++i) {
        Atom *rest = pl_open_term(s, pl_scan_resolve(p, y));
        if (rest->kind == ATOM_VAR)
            return meet(s, rest, list(p, items + i, n - i), CETTA_CYCLE_CLOSE);
        if (cetta_term_is_nil(rest, s->constructors))
            return i == n;
        if (!list_cell(s, rest))
            return type_error(p, "list", rest);
        if (i == n || !meet(s, rest->expr.elems[1], items[i], CETTA_CYCLE_CLOSE))
            return false;
        y = rest->expr.elems[2];
    }
    return true;
}
static bool univ(Pl *p, Atom *x, Atom *y) {
    Scan *s = p->run.scan;
    size_t n;
    if (pl_swi(p)) {
        if (x->kind == ATOM_EXPR && x->expr.len > 1)
            return parts(p, x->expr.elems, x->expr.len, y);
        if (x->kind != ATOM_VAR)
            return parts(p, &x, 1, y);
        /* The name is judged before the rest of the list. */
        Atom *cell = pl_open_term(s, pl_scan_resolve(p, y));
        if (list_cell(s, cell) &&
            !cetta_term_is_nil(pl_scan_resolve(p, cell->expr.elems[2]), s->constructors)) {
            Atom *name = pl_open_term(s, pl_scan_resolve(p, cell->expr.elems[1]));
            if (name->kind == ATOM_VAR)
                return pl_instantiation(p);
            if (name->kind != ATOM_SYMBOL)
                return type_error(p, "atom", name);
        }
    }
    Atom *end = list_end(p, y, &n);
    bool partial = end && end->kind == ATOM_VAR;
    if (!partial && !(end && cetta_term_is_nil(end, s->constructors)) &&
        !extent(p, y, pl_ordered_image(p, y), &n, &partial))
        return false;
    /* Traverse the original spine for construction. Applying the
     * substitution to the elements here would lose shared roots. */
    Atom *cell = n ? pl_open_term(s, pl_scan_resolve(p, y)) : NULL;
    Atom *first = n ? pl_open_term(s, pl_scan_resolve(p, cell->expr.elems[1])) : NULL;
    if (x->kind == ATOM_VAR) {
        if (partial)
            return pl_instantiation(p);
        if (!n)
            return pl_domain(p, "non_empty_list", pl_fault_culprit(p, y));
        return construct(p, x, first, n - 1, cell->expr.elems[2]);
    }
    if (n && !partial) {
        if (n == 1 && compound(s, first))
            return type_error(p, "atomic", first);
        if (n > 1 && first->kind != ATOM_VAR && first->kind != ATOM_SYMBOL)
            return type_error(p, "atom", first);
    }
    Atom *values = (x->kind == ATOM_EXPR && x->expr.len > 1) ? list(p, x->expr.elems, x->expr.len)
                                                             : list(p, &x, 1);
    return meet(s, y, values, CETTA_CYCLE_CLOSE);
}
bool pl_shallow_name(Name name, unsigned arity) {
    return arity == 2 ? !strcmp(name, "length")
                      : arity == 3 && (!strcmp(name, "compound_name_arity") ||
                                       !strcmp(name, "compound_name_arguments"));
}
/* These read the top of a term or the cells of a list, however big the parts
 * are. PL_VALUE_IMAGE leaves errors, open lists and what is small anyway to an
 * image of the call. */
PlValueUse pl_shallow_operation(Pl *p, Name name, Atom *const *args) {
    Scan *s = p->run.scan;
    size_t n;
    if (*name == 'l') {
        Atom *end = list_end(p, args[0], &n), *length = pl_scan_resolve(p, args[1]);
        if (!end || !cetta_term_is_nil(end, s->constructors))
            return PL_VALUE_IMAGE;
        if (length->kind == ATOM_GROUNDED && length->ground.gkind == GV_INT &&
            length->ground.ival >= 0)
            return (uint64_t)length->ground.ival == n ? PL_VALUE_HOLDS : PL_VALUE_FAILS;
        if (length->kind != ATOM_VAR)
            return PL_VALUE_IMAGE;
        Atom *count = atom_int(&s->terms, (int64_t)n);
        if (!count)
            pl_exhausted();
        return meet(s, args[1], count, CETTA_CYCLE_CLOSE) ? PL_VALUE_HOLDS : PL_VALUE_FAILS;
    }
    bool all = !strcmp(name, "compound_name_arguments"), holds;
    Atom *x = pl_open_term(s, pl_scan_resolve(p, args[0]));
    if (x->kind == ATOM_VAR) {
        Atom *functor = pl_scan_resolve(p, args[1]), *end = all ? list_end(p, args[2], &n) : NULL;
        if (!end || !cetta_term_is_nil(end, s->constructors) || !n || functor->kind != ATOM_SYMBOL)
            return PL_VALUE_IMAGE;
        holds = construct(p, x, functor, n, args[2]);
    } else if (x->kind != ATOM_EXPR || !compound(s, x))
        return PL_VALUE_IMAGE;
    else {
        p->context = name;
        p->context_arity = 3;
        n = x->expr.len - 1;
        Atom *arity = all ? NULL : atom_int(&s->terms, (int64_t)n);
        if (!all && !arity)
            pl_exhausted();
        holds = meet(s, args[1], x->expr.elems[0], CETTA_CYCLE_CLOSE) &&
                (all ? parts(p, x->expr.elems + 1, n, args[2])
                     : meet(s, args[2], arity, CETTA_CYCLE_CLOSE));
    }
    return holds ? PL_VALUE_HOLDS : PL_VALUE_FAILS;
}
static bool functor_op(Pl *p, Atom *x, Atom *y, Atom *z) {
    Scan *s = p->run.scan;
    if (x->kind != ATOM_VAR) {
        bool compound = (x->kind == ATOM_EXPR && x->expr.len > 1);
        Atom *name = compound ? x->expr.elems[0] : x;
        return meet(s, y, name, CETTA_CYCLE_CLOSE) &&
               meet(s, z, atom_int(&s->terms, compound ? x->expr.len - 1 : 0), CETTA_CYCLE_CLOSE);
    }
    if (y->kind == ATOM_VAR || z->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (z->kind != ATOM_GROUNDED || z->ground.gkind != GV_INT)
        return type_error(p, "integer", z);
    if (z->ground.ival < 0)
        return pl_domain(p, "not_less_than_zero", pl_fault_culprit(p, z));
    if (compound(s, y))
        return type_error(p, "atomic", y);
    return construct(p, x, y, z->ground.ival, NULL);
}
static bool argument(Pl *p, Atom *x, Atom *y, Atom **out) {
    bool swi = pl_swi(p);
    if (y->kind == ATOM_VAR || (x->kind == ATOM_VAR && !swi))
        return pl_instantiation(p);
    if (swi && !compound(p->run.scan, y))
        return type_error(p, "compound", y);
    if (x->kind == ATOM_VAR) {
        /* SWI-Prolog tries every position. */
        p->run.scan->open_position = true;
        return false;
    }
    bool big = swi && x->kind == ATOM_GROUNDED && x->ground.gkind == GV_BIGINT;
    if (!big && (x->kind != ATOM_GROUNDED || x->ground.gkind != GV_INT))
        return type_error(p, "integer", x);
    if (!compound(p->run.scan, y))
        return type_error(p, "compound", y);
    int64_t i = big ? (*atom_bigint_cstr(x) == '-' ? -1 : 1) : x->ground.ival;
    if (i < 0)
        return pl_domain(p, "not_less_than_zero", pl_fault_culprit(p, x));
    if (big || i == 0 || y->kind != ATOM_EXPR || (uint64_t)i >= y->expr.len)
        return false;
    *out = pl_settle(p, y->expr.elems[i]);
    return true;
}

static Atom *pl_order_symbol(Pl *p, Atom *a, Atom *b) {
    int cmp = pl_compare_active(p, a, b);
    Atom *symbol = atom_symbol(&p->run.scan->terms, cmp < 0 ? "<" : cmp > 0 ? ">" : "=");
    if (!symbol)
        pl_exhausted();
    return symbol;
}

/* A fresh local with a single definition can borrow its input directly.
 * The ordinary operation still handles aliases, tests and retries. */
static bool supply_locals(Pl *p, const Code *code, PlFrame *f) {
    Scan *s = p->run.scan;
    Atom **out = f->slots + code->supply.first;
    p->context = pl_name(code->term);
    p->context_arity = pl_arity(code->term);
    switch (code->supply.kind) {
    case PL_SUPPLY_LEFT:
    case PL_SUPPLY_RIGHT:
        *out = pl_input(p, code, f, code->supply.kind == PL_SUPPLY_LEFT);
        return true;
    case PL_SUPPLY_ORDER:
        *out = pl_order_symbol(p, pl_input(p, code, f, 1), pl_input(p, code, f, 2));
        return true;
    case PL_SUPPLY_FIELD: {
        Atom *i = pl_open_term(s, pl_scan_resolve(p, pl_input(p, code, f, 0)));
        Atom *x = pl_open_term(s, pl_scan_resolve(p, pl_input(p, code, f, 1)));
        return argument(p, i, x, out);
    }
    case PL_SUPPLY_FUNCTOR:
    case PL_SUPPLY_PARTS: {
        Atom *x = pl_open_term(s, pl_scan_resolve(p, pl_input(p, code, f, 0)));
        if (x->kind == ATOM_VAR)
            return pl_instantiation(p);
        if (nullary(s, x))
            return pl_domain(p, "compound_non_zero_arity", pl_fault_culprit(p, x));
        unsigned n = x->kind == ATOM_EXPR && x->expr.len > 1 ? x->expr.len - 1 : 0;
        out[0] = n ? x->expr.elems[0] : x;
        out[1] = code->supply.kind == PL_SUPPLY_FUNCTOR
                     ? atom_int(&s->terms, n)
                     : list(p, n ? x->expr.elems + 1 : NULL, n);
        if (!out[1])
            pl_exhausted();
        return true;
    }
    default: pl_exhausted();
    }
}

/* Comparing two leaves needs no pair inventory. The graph operation handles
 * constructors, rational roots and variables in their children. */
static bool identical(Pl *p, Atom *x, Atom *y) {
    Atom *a = x->kind == ATOM_VAR ? (Atom *)pl_scan_resolve(p, x) : x;
    Atom *b = y->kind == ATOM_VAR ? (Atom *)pl_scan_resolve(p, y) : y;
    if (a->kind != ATOM_EXPR && b->kind != ATOM_EXPR &&
        !atom_is_rational_value(a) && !atom_is_rational_value(b))
        return a == b || p->run.scan->equal(a, b);
    return comparison(p, a, b, false);
}

bool pl_run_primitive(Pl *p, const Code *code, PlFrame *f) {
    Term *t = code->term;
    if (code->op == IDENTICAL || code->op == DISTINCT) {
        p->context = pl_name(t);
        p->context_arity = 2;
        Atom *x = pl_input(p, code, f, 0), *y = pl_input(p, code, f, 1);
        return identical(p, x, y) == (code->op == IDENTICAL);
    }
    if (code->supply.kind == PL_SUPPLY_TEST) {
        Scan *s = p->run.scan;
        Atom *v = pl_open_term(s, pl_scan_resolve(p, pl_input(p, code, f, 0)));
        return (code->supply.accepted & (1u << pl_constructor_category(s, v))) != 0;
    }
    if (code->supply.kind > PL_SUPPLY_STANDARD && !f->slots[code->supply.first])
        return supply_locals(p, code, f);
    Atom *args[3];
    for (unsigned i = 0; i < pl_arity(t); ++i)
        args[i] = pl_input(p, code, f, i);
    return pl_apply_term(p, pl_name(t), pl_arity(t), code->op, args);
}
/* A place belongs to one term. */
static bool same_places(Pl *p, const Atom *a, const Atom *b) {
    if (a->expr.len < 2 || a->expr.len != b->expr.len)
        return false;
    const Atom *v = a->expr.elems[1], *w = b->expr.elems[1];
    return pl_is_field(p->run.scan, v) && pl_is_field(p->run.scan, w) &&
           var_id_eq(v->var_id, w->var_id) &&
           atom_eq(a->expr.elems[0], b->expr.elems[0]) &&
           pl_assigned(p, pl_symbol_spelling(p, a->expr.elems[0]->sym_id), a->expr.len - 1);
}

typedef struct {
    Pl *p;
    PlEquation *items;
    size_t count, room;
} Unifier;
static bool note_equation(void *context, VarId v) {
    Unifier *u = context;
    PlEquation e = {.var = v, .value = pl_scan_image(u->p, v)};
    const Atom *end = pl_scan_resolve(u->p, e.value);
    if ((e.open = end->kind == ATOM_VAR))
        e.end = end->var_id;
    PUSH_TEMP(u->items, u->count, u->room, e);
    return true;
}
bool pl_unifier(Pl *p, Atom *x, Atom *y, PlEquation **equations, size_t *count) {
    Scan *s = p->run.scan;
    BindingsBuilder *bb = search_context_builder(&s->search);
    ChoicePoint before = search_context_save(&s->search);
    BindingsBuilderWriteMark since = bindings_builder_write_mark(bb);
    Unifier u = {.p = p};
    /* From left to right, and of two free variables the younger is bound. */
    CettaUnifyPolicy policy = {s->constructors, CETTA_CYCLE_CLOSE, s->equal, &s->marked,
                               PL_ORDER_PREFIX, pl_assigns(p) ? s->fields : s->locals};
    CettaUnifyStatus status = cetta_unify_compounds(&s->search, x, y, &policy);
    bool ok = status == CETTA_UNIFY_OK;
    if ((!ok && status != CETTA_UNIFY_MISMATCH) ||
        (ok && !bindings_builder_visit_bound_since(bb, since, note_equation, &u)))
        pl_exhausted();
    /* The values can lie in what the unification built. */
    bindings_builder_rollback(bb, before.bindings_mark);
    for (size_t i = 0, j = u.count; i + 1 < j; ++i) {
        PlEquation e = u.items[i];
        u.items[i] = u.items[--j];
        u.items[j] = e;
    }
    /* A variable that waits is not the one to be bound to a plain one. */
    for (size_t i = 0; p->run.delays.service && i < u.count; ++i) {
        PlEquation *e = &u.items[i];
        if (!e->open || pl_waits_for(p, pl_scan_resolve(p, e->value)))
            continue;
        Atom *v = atom_var_with_literal(&s->terms, "_", e->var);
        if (!v)
            pl_exhausted();
        if (pl_waits_for(p, v))
            *e = (PlEquation){.var = e->end, .end = e->var, .open = true, .value = v};
    }
    *equations = u.items;
    *count = u.count;
    return ok;
}
/* The equations that make X and Y one, the latest first. Of two variables that
 * are given as such the first is the one that has a value. */
static bool unifiable(Pl *p, Atom *x, Atom *y, Atom *out) {
    Scan *s = p->run.scan;
    const Atom *a = pl_scan_resolve(p, x), *b = pl_scan_resolve(p, y);
    PlEquation *equations = NULL;
    size_t n = 0;
    bool plain = a->kind == ATOM_VAR || b->kind == ATOM_VAR;
    if (plain)
        n = a->kind != b->kind || !var_id_eq(a->var_id, b->var_id);
    else if (!pl_unifier(p, x, y, &equations, &n))
        return false;
    Atom **items = pl_raw(&p->scratch, (n + 1) * sizeof(*items));
    Atom *equal = atom_symbol(&s->terms, "=");
    if (!equal)
        pl_exhausted();
    for (size_t i = 0; i < n; ++i) {
        Atom *sides[2] = {(Atom *)(a->kind == ATOM_VAR ? a : b), (Atom *)(a->kind == ATOM_VAR ? b : a)};
        if (!plain) {
            sides[0] = atom_var_with_literal(&s->terms, "_", equations[i].var);
            sides[1] = equations[i].value;
        }
        if (!sides[0])
            pl_exhausted();
        items[i] = compose(p, equal, sides, 2);
    }
    return meet(s, out, list(p, items, n), CETTA_CYCLE_CLOSE);
}
bool pl_apply_term(Pl *p, Name name, unsigned arity, Op op, Atom *const *args) {
    Scan *s = p->run.scan;
    p->context = name;
    p->context_arity = arity;
    Atom *x = args[0];
    if (arity == 1)
        return unary_test(p, name, x);
    if (op == ARITHMETIC)
        return pl_atom_arithmetic(p, name, args);
    Atom *y = args[1];
    if (op == UNIFY || op == CHECK_UNIFY)
        return supply(p, x, y, op == CHECK_UNIFY ? CETTA_CYCLE_FAIL : CETTA_CYCLE_CLOSE);
    if (op == REFUTE_UNIFY) {
        ChoicePoint before = search_context_save(&s->search);
        bool ok = meet(s, x, y, CETTA_CYCLE_CLOSE);
        search_context_rollback(&s->search, before);
        return !ok;
    }
    if (op == COPY_TERM || (*name == 'd' && !strcmp(name, "duplicate_term")))
        return pl_copy_waiting(p, x, y, op != COPY_TERM);
    if (op == IDENTICAL || op == DISTINCT)
        return identical(p, x, y) == (op == IDENTICAL);
    if (*name == '@') {
        int cmp = pl_compare_active(p, x, y);
        if (name[1] == '<')
            return cmp < 0;
        if (name[1] == '=')
            return cmp <= 0;
        return name[2] == '=' ? cmp >= 0 : cmp > 0;
    }
    if (arity == 3 && !strcmp(name, "unifiable"))
        return unifiable(p, x, y, args[2]);
    if (arity == 3 && !strcmp(name, "compare")) {
        Atom *test = pl_scan_resolve(p, x);
        if (test->kind != ATOM_VAR) {
            if (test->kind != ATOM_SYMBOL)
                return type_error(p, "atom", test);
            if (!atom_is_symbol(test, "<") && !atom_is_symbol(test, "=") &&
                !atom_is_symbol(test, ">"))
                return pl_domain(p, "order", pl_fault_culprit(p, test));
        }
        return meet(s, x, pl_order_symbol(p, y, args[2]), CETTA_CYCLE_CLOSE);
    }
    if (arity == 2 && (!strcmp(name, "sort") || !strcmp(name, "keysort") || !strcmp(name, "msort")))
        return sorted(p, x, y, *name == 'k', *name == 's');
    if (op == CALL && (!strcmp(name, "=@=") || !strcmp(name, "\\=@=")))
        return pl_variant(p, pl_ordered_image(p, x), pl_ordered_image(p, y)) == (*name == '=');
    if (op == CALL && !strcmp(name, "variant_hash")) {
        uint32_t hash = term_graph_variant_hash(pl_ordered_image(p, x), s->constructors, atom_hash);
        return meet(s, y, atom_int(&s->terms, hash), CETTA_CYCLE_CLOSE);
    }
    if (!strcmp(name, "subsumes_term"))
        return comparison(p, x, y, true);
    if (!strcmp(name, "same_term")) {
        Atom *a = pl_scan_resolve(p, x), *b = pl_scan_resolve(p, y);
        return a == b || (a->kind == ATOM_EXPR && b->kind == ATOM_EXPR ? same_places(p, a, b) :
                          a->kind != ATOM_EXPR && b->kind != ATOM_EXPR && identical(p, a, b));
    }
    if (!strcmp(name, "term_variables")) {
        if (!pl_list_output(p, y))
            return false;
        PlFrame *vars = pl_variable_frame(s, pl_ordered_image(p, x));
        return meet(s, y, list(p, vars->slots, vars->count), CETTA_CYCLE_CLOSE);
    }
    if (pl_swi(p) && text_operation(name, arity) && !plain_text(p, name, x, y)) {
        Atom *call = atom_expr3(&s->terms, atom_symbol_id(&s->terms, pl_name_symbol(p, name)), x, y);
        if (!call)
            pl_exhausted();
        return pl_run_command(p, call);
    }
    if (arity == 2 && !strcmp(name, "atom_length"))
        return atom_length(p, x, y);
    Atom *a = pl_open_term(s, pl_scan_resolve(p, x));
    if ((!strcmp(name, "functor") || !strcmp(name, "=..")) && nullary(s, a))
        return pl_domain(p, "compound_non_zero_arity", pl_fault_culprit(p, a));
    if (arity == 2) {
        if (!strcmp(name, "char_code"))
            return char_code(p, x, a, y);
        if (!strcmp(name, "atom_chars") || !strcmp(name, "atom_codes"))
            return characters(p, x, a, y, !strcmp(name, "atom_codes"));
        return univ(p, a, y);
    }
    Atom *b = pl_open_term(s, pl_scan_resolve(p, y));
    if (!strcmp(name, "arg")) {
        Atom *field;
        return argument(p, a, b, &field) && meet(s, args[2], field, CETTA_CYCLE_CLOSE);
    }
    return functor_op(p, a, b, pl_open_term(s, pl_scan_resolve(p, args[2])));
}
