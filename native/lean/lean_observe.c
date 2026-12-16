/* Checking a ground observation by computation.
 *
 * The claim is that one expression, in a specified local context, computes
 * to a particular Boolean constructor or numeral. Only that claim escapes.
 * While checking it, keep delayed arguments in their lexical environment.
 * A constructor exposes its fields without computing them. A recursor can
 * demand one field, discard another and share a third with a recursive call.
 * No expression is turned back into source text along this path.
 *
 * This reduction uses only the computational fragment. Open variables,
 * axioms and opaque constants can be passed around but forcing one gets
 * stuck. There is no decision here about general definitional equality.
 */
#include "lean_arithmetic.h"

typedef struct Cell Cell;
typedef enum { PAIR, DELAYED, BUSY, READY, FUNCTION, HEAD, NUMBER, UNKNOWN } Kind;
struct Cell {
    unsigned refs;
    Kind kind;
    union { LeanTerm term; uint32_t length; Cell *link; };
    union { struct { Cell *arg, *rest; }; CettaBigInteger number; };
};

typedef struct {
    LeanKernel *k;
    Arena heap;
    Cell *available;
    Cell **definitions;
    Cell *zero;
    bool naturals;
    uint64_t reductions;
} Observation;

static Cell *keep(Cell *v) {
    if (v) ++v->refs;
    return v;
}

/* The heap is acyclic. Use the cells being released as the traversal
 * stack so discarding a long input never recurses on the C stack. */
static void release(Observation *o, Cell *v) {
    if (!v || --v->refs) return;
    v->link = NULL;
    while (v) {
        Cell *next = v->link;
        if (v->kind == NUMBER) cetta_big_free(&v->number);
        else {
            if (v->arg && !--v->arg->refs) {
                v->arg->link = next;
                next = v->arg;
            }
            if (v->rest && !--v->rest->refs) {
                v->rest->link = next;
                next = v->rest;
            }
        }
        v->link = o->available;
        o->available = v;
        v = next;
    }
}

static Cell *cell(Observation *o, Kind kind, LeanTerm term, Cell *arg, Cell *rest) {
    Cell *v = o->available;
    if (v) o->available = v->link;
    /* Charge growth, not reuse. A suspended recursion can have many
     * live arguments before its first observable constructor. */
    else if (lean_tick(o->k) && arena_try_reserve(&o->heap, sizeof(*v)))
        v = arena_alloc(&o->heap, sizeof(*v));
    if (!v) {
        lean_fail(o->k, LEAN_RESOURCE, "closure");
        release(o, arg);
        release(o, rest);
        return NULL;
    }
    *v = (Cell){.refs=1, .kind=kind, .term=term, .arg=arg, .rest=rest};
    return v;
}

static Cell *number(Observation *o) {
    Cell *v = cell(o, NUMBER, 0, NULL, NULL);
    if (v) cetta_big_init(&v->number);
    return v;
}

static uint32_t length(Cell *list) { return list ? list->length : 0; }

/* Environments and pending arguments have the same spine. Cons consumes
 * both references. The inner binder or first argument is at the front. */
static Cell *cons(Observation *o, Cell *v, Cell *list) {
    return cell(o, PAIR, 1 + length(list), v, list);
}

static Cell *skip(Cell *list, uint32_t n) {
    while (list && n--) list = list->rest;
    return list;
}

static Cell *get(Cell *list, uint32_t n) {
    Cell *p = skip(list, n);
    return p ? p->arg : NULL;
}

static Cell *prepend(Observation *o, Cell *xs, uint32_t n, Cell *ys) {
    Cell *local[16];
    Cell **items = n <= 16 ? local : malloc(n * sizeof(*items));
    if (!items) {
        lean_fail(o->k, LEAN_RESOURCE, "argument spine");
        release(o, ys);
        return NULL;
    }
    for (uint32_t i = 0; i < n; ++i, xs = xs->rest) items[i] = xs->arg;
    while (n && !o->k->status) ys = cons(o, keep(items[--n]), ys);
    if (items != local) free(items);
    return ys;
}

static Cell *delay(Observation *o, LeanTerm code, Cell *env) {
    LeanKernel *k = o->k;
    switch (tag(k, code)) {
    case L_VAR: {
        Cell *v = get(env, index_of(k, first(k, code)));
        return v ? keep(v) : cell(o, UNKNOWN, 0, NULL, NULL);
    }
    case L_LAM: return cell(o, FUNCTION, code, keep(env), NULL);
    case L_CONST: case L_NAT: case L_STRING: env = NULL; break;
    default: break;
    }
    return cell(o, DELAYED, code, keep(env), NULL);
}

static Cell *evaluate(Observation *, LeanTerm, Cell *, Cell *);

/* Forcing borrows a suspension and returns one owned value. The update
 * forgets its old scope, including the branches it did not demand. */
static Cell *force(Observation *o, Cell *v) {
    if (!v || o->k->status || v->kind == UNKNOWN || v->kind == BUSY) return NULL;
    if (v->kind == READY) return keep(v->arg);
    if (v->kind != DELAYED) return keep(v);
    if (!lean_tick(o->k)) return NULL;
    v->kind = BUSY;
    Cell *scope = v->arg;
    v->arg = NULL;
    v->arg = evaluate(o, v->term, scope, NULL);
    v->kind = READY;
    return keep(v->arg);
}

static Cell *calculate(Observation *o, const LeanDecl *d, Cell *args) {
    LeanKernel *k = o->k;
    Cell *rhs = args->rest ? force(o, args->rest->arg) : keep(o->zero);
    Cell *lhs = rhs && rhs->kind == NUMBER ? force(o, args->arg) : NULL;
    Cell *result = NULL;
    if (lhs && lhs->kind == NUMBER) {
        result = number(o);
        LeanTerm b;
        if (result && !lean_compute_nat(k, d->arithmetic, d->radix, &lhs->number, &rhs->number,
                                         &result->number, &b)) {
            release(o, result);
            result = NULL;
        } else if (result && b) {
            release(o, result);
            result = cell(o, HEAD, mono(k, b), NULL, NULL);
        }
    }
    release(o, lhs);
    release(o, rhs);
    return result;
}

static bool cons_cell(const LeanKernel *k, LeanTerm x, LeanTerm ctor) {
    for (unsigned j = 0; j < 3; ++j) {
        if (tag(k, x) != L_APP) return false;
        x = first(k, x);
    }
    return tag(k, x) == L_CONST && first(k, x) == ctor;
}

/* A demand for position n indexes just the prefix through n. Root
 * identity fixes the constructor. An index stores syntax, so the same
 * spine can be interpreted in different lexical environments. */
static LeanTerm at_position(LeanKernel *k, LeanTerm root, LeanTerm ctor, uint32_t n) {
    if (!cons_cell(k, root, ctor)) return 0;
    LeanTerm node = root;
    if (n) {
        uint64_t frontier = lean_key(root, UINT32_MAX);
        uint32_t i = tc_memo_get(&k->positions, frontier);
        if (i) node = tc_memo_get(&k->positions, lean_key(root, i < n ? i : n));
        if (i < n) {
            while (i < n) {
                if (!lean_tick(k)) return 0;
                node = second(k, node);
                if (!cons_cell(k, node, ctor)) return 0;
                if (!lean_put(k, &k->positions, lean_key(root, ++i), node)) return 0;
            }
            if (!lean_put(k, &k->positions, frontier, i)) return 0;
        }
    }
    return second(k, first(k, node));
}

/* Each tail step instantiates the successor equation. At zero the head
 * equation selects a field. Other shapes use the original definition. */
static Cell *lookup(Observation *o, const LeanDecl *d, Cell *args) {
    Cell *root = get(args, d->lookup.arity-2);
    if (!root || root->kind != DELAYED || !cons_cell(o->k, root->term, d->lookup.constructor)) return NULL;
    Cell *index = force(o, get(args, d->lookup.arity-1));
    int64_t n = 0;
    bool known = index && index->kind == NUMBER && cetta_big_fits_i64(&index->number, &n);
    release(o, index);
    if (!known || n < 0 || n >= UINT32_MAX || root->kind != DELAYED) return NULL;
    LeanTerm item = at_position(o->k, root->term, d->lookup.constructor, (uint32_t)n);
    if (!item) return NULL;
    Cell *v = delay(o, item, root->arg);
    Cell *result = force(o, v);
    release(o, v);
    return result;
}

/* Replace the recursor redex with the selected admitted equation.
 * The old arguments stay live until all of their required fields have
 * been transferred to the new spine. */
static LeanTerm eliminate(Observation *o, const LeanDecl *d, Cell **pending) {
    LeanKernel *k = o->k;
    Cell *args = *pending;
    uint32_t fixed = d->num_params + d->motives + d->minors;
    uint32_t major = fixed + d->indices;
    Cell *v = force(o, get(args, major)), *fields = NULL;
    LeanTerm code = 0;
    const LeanEquation *eq;
    if (!v) return 0;
    if (v->kind == HEAD) {
        eq = lean_method(d, first(k, v->term));
        /* In a nested family the container can have a different
         * parameter count. Only the final fields enter the minor. */
        uint32_t n = length(v->arg);
        if (!eq || n < eq->fields) goto done;
        fields = keep(skip(v->arg, n - eq->fields));
    } else if (v->kind == NUMBER && d->family == k->nat) {
        LeanTerm ctor = k->nat_zero;
        if (cetta_big_sign(&v->number)) {
            ctor = k->nat_succ;
            Cell *prev = number(o);
            LeanTerm b;
            if (!prev || !lean_compute_nat(k, PRED, 0, &v->number, &o->zero->number, &prev->number, &b)) {
                release(o, prev);
                goto done;
            }
            fields = cons(o, prev, NULL);
        }
        eq = lean_method(d, ctor);
    } else goto done;
    if (eq && eq->fields == length(fields)) {
        Cell *tail = keep(skip(args, major+1));
        if (fields) tail = prepend(o, fields, eq->fields, tail);
        *pending = prepend(o, args, fixed, tail);
        release(o, args);
        code = eq->value;
    }
done:
    release(o, fields);
    release(o, v);
    return code;
}

/* An expression is inspected only at its head. All branches that
 * continue the loop own their scope and the pending argument spine. */
static Cell *evaluate(Observation *o, LeanTerm code, Cell *scope, Cell *args) {
    LeanKernel *k = o->k;
    Cell *v = NULL;
    while (code && !k->status) {
        if (!(++o->reductions & 63) && !lean_tick(k)) break;
        LeanTerm a = first(k, code);
        switch (tag(k, code)) {
        case L_APP:
            args = cons(o, delay(o, second(k, code), scope), args);
            code = a;
            continue;
        case L_LAM: {
            if (!args) {
                v = cell(o, FUNCTION, code, scope, NULL);
                scope = NULL;
                goto done;
            }
            /* The argument now becomes the innermost binding. Move the
             * spine cell itself when this call is its only owner. */
            Cell *rest = args->rest;
            if (args->refs == 1) {
                args->rest = scope;
                args->length = 1 + length(scope);
                scope = args;
            } else {
                scope = cons(o, keep(args->arg), scope);
                keep(rest);
                release(o, args);
            }
            args = rest;
            code = body_of(k, code);
            continue;
        }
        case L_LET:
            scope = cons(o, delay(o, second(k, code), scope), scope);
            code = body_of(k, code);
            continue;
        case L_VAR:
            v = force(o, get(scope, index_of(k, a)));
            break;
        case L_PROJ: {
            Cell *object = delay(o, third(k, code), scope);
            Cell *value = force(o, object);
            release(o, object);
            const LeanDecl *ctor = value && value->kind == HEAD
                ? lean_find(k, first(k, value->term)) : NULL;
            uint32_t i = index_of(k, second(k, code));
            if (ctor && ctor->kind == LD_CTOR && ctor->family == a && i < ctor->fields &&
                length(value->arg) == ctor->num_params + ctor->fields)
                v = force(o, get(value->arg, ctor->num_params+i));
            release(o, value);
            break;
        }
        case L_STRING:
            if (args) goto done;
            code = lean_natural_reduce(k, code, true);
            continue;
        case L_NAT:
            if (args || !o->naturals) goto done;
            v = number(o);
            if (v && !lean_decode_nat(k, code, &v->number)) {
                release(o, v);
                v = NULL;
            }
            goto done;
        case L_CONST: {
            const LeanDecl *d = lean_find(k, a);
            if (!d || width(k, d->params) != width(k, second(k, code))) goto done;
            release(o, scope);
            scope = NULL;
            uint32_t n = length(args);
            if (o->naturals && a == k->nat_zero && !args) {
                v = keep(o->zero);
                goto done;
            }
            if ((d->arithmetic || (a == k->nat_succ && o->naturals)) &&
                lean_natural_operation(k, d, n)) {
                v = calculate(o, d, args);
                goto done;
            }
            if (d->kind == LD_DEF) {
                /* A field or a higher-order parameter can return a
                 * partially applied operation. Retain its head and
                 * arguments until the call is saturated. */
                uint32_t arity = d->arithmetic ? (d->arithmetic == PRED ? 1u : 2u) : d->lookup.arity;
                if (n < arity) {
                    v = cell(o, HEAD, code, args, NULL);
                    args = NULL;
                    goto done;
                }
                if (d->lookup.constructor && n == d->lookup.arity) {
                    v = lookup(o, d, args);
                    if (v) goto done;
                }
                /* A constant whose body is a lambda takes its arguments
                 * directly. Share demanded global values within this
                 * observation, including the closed data behind aliases. */
                if (args || tag(k, d->value) == L_LAM) {
                    code = d->value;
                    continue;
                }
                Cell **slot = &o->definitions[d - k->decls];
                if (!*slot) *slot = delay(o, d->value, NULL);
                v = force(o, *slot);
                break;
            }
            if (d->kind == LD_REC && n > d->num_params+d->motives+d->minors+d->indices) {
                code = eliminate(o, d, &args);
                continue;
            }
            if (d->kind != LD_CTOR && d->kind != LD_REC) goto done;
            v = cell(o, HEAD, code, args, NULL);
            args = NULL;
            goto done;
        }
        default: goto done;
        }
        if (!v || !args) break;
        release(o, scope);
        scope = NULL;
        code = v->term;
        if (v->kind == FUNCTION) scope = keep(v->arg);
        else if (v->kind == HEAD) args = prepend(o, v->arg, length(v->arg), args);
        else code = 0;
        release(o, v);
        v = NULL;
    }
done:
    release(o, scope);
    release(o, args);
    return v;
}

static bool start(Observation *o, LeanKernel *k) {
    *o = (Observation){.k=k};
    o->definitions = calloc(k->count ? k->count : 1, sizeof(Cell *));
    if (!o->definitions) return lean_fail(k, LEAN_RESOURCE, "observation");
    arena_init(&o->heap);
    o->zero = number(o);
    o->naturals = lean_literal_type(k, LEAN_NODE(k, L_NAT, small(k, 0))) != 0;
    return true;
}

static void finish(Observation *o) {
    release(o, o->zero);
    for (size_t i = 0; i < o->k->count; ++i) release(o, o->definitions[i]);
    free(o->definitions);
    arena_free(&o->heap);
}

/* A differing field can stop a search before building both normal forms.
 * A proof-valued family cannot distinguish its constructors. An unknown
 * field contributes no evidence in either direction. */
static bool separates(Observation *o, Cell *x, Cell *y) {
    LeanKernel *k = o->k;
    if (!x || !y || x == y || !lean_tick(k)) return false;
    if (x->kind == NUMBER && y->kind == NUMBER)
        return cetta_big_cmp(&x->number, &y->number) != 0;
    if (x->kind != HEAD || y->kind != HEAD) return false;
    const LeanDecl *a = lean_find(k, first(k, x->term));
    const LeanDecl *b = lean_find(k, first(k, y->term));
    if (!a || !b || a->kind != LD_CTOR || b->kind != LD_CTOR || a->family != b->family ||
        length(x->arg) != a->num_params + a->fields ||
        length(y->arg) != b->num_params + b->fields ||
        !lean_data_family(k, lean_find(k, a->family))) return false;
    if (a != b) return true;
    Cell *p = skip(x->arg, a->num_params), *q = skip(y->arg, b->num_params);
    for (; p && q && !k->status; p = p->rest, q = q->rest) {
        if (p->arg == q->arg) continue;
        Cell *l = force(o, p->arg), *r = force(o, q->arg);
        bool different = separates(o, l, r);
        release(o, l);
        release(o, r);
        if (different) return true;
    }
    return false;
}

bool lean_separate(LeanKernel *k, const LeanDecl *a, const LeanDecl *b) {
    if (!a || !b || a == b || a->kind != LD_DEF || b->kind != LD_DEF ||
        a->params != k->nil || b->params != k->nil || a->type != b->type ||
        !lean_data_family(k, lean_root_decl(k, a->type))) return false;
    Observation o;
    if (!start(&o, k)) return false;
    Cell *x = evaluate(&o, a->value, NULL, NULL), *y = evaluate(&o, b->value, NULL, NULL);
    bool different = separates(&o, x, y);
    release(&o, x);
    release(&o, y);
    finish(&o);
    return different && !k->status;
}

bool lean_observe(LeanKernel *k, LeanTerm ctx, LeanTerm expr, LeanTerm expected) {
    bool literal = tag(k, expected) == L_NAT;
    if (!literal && expected != mono(k, k->yes) && expected != mono(k, k->no)) return false;
    Observation o;
    if (!start(&o, k)) return false;
    Cell *scope = NULL;
    /* Install local definitions in dependency order. A bound variable
     * has no value and may occur only in an undemanded position. */
    for (LeanTerm g = ctx; g && g != k->nil && !k->status; g = first(k, g)) {
        Cell *slot = third(k, g) ? cell(&o, DELAYED, third(k, g), NULL, NULL)
                                 : cell(&o, UNKNOWN, 0, NULL, NULL);
        scope = cons(&o, slot, scope);
    }
    Cell *ordered = NULL;
    while (scope && !k->status) {
        Cell *slot = scope->arg;
        if (slot->kind == DELAYED) slot->arg = keep(ordered);
        ordered = cons(&o, keep(slot), ordered);
        Cell *tail = keep(scope->rest);
        release(&o, scope);
        scope = tail;
    }
    release(&o, scope);
    Cell *v = evaluate(&o, expr, ordered, NULL);
    bool ok = false;
    if (v && literal && v->kind == NUMBER) {
        CettaBigInteger target;
        cetta_big_init(&target);
        ok = lean_decode_nat(k, expected, &target) && !cetta_big_cmp(&v->number, &target);
        cetta_big_free(&target);
    } else if (v && !literal && v->kind == HEAD && !v->arg) ok = v->term == expected;
    release(&o, v);
    finish(&o);
    return ok && !k->status;
}
