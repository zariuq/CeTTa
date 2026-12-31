/* Conversion of terms that have passed formation. Keep the two modes
 * distinct. Checking introduction forms needs a common type. Comparing
 * types and opaque eliminators compares matching heads and their spines.
 * There is no eta rewrite on arbitrary programs or on quoted syntax. */

static Atom *typed_operator(Typing *c, const Local *ctx, Atom *term) {
    Atom *name = arg(term, 0);
    Family *f = family(c, name);
    if (f) {
        f = instance_at(c, ctx, f, term);
        return f ? f->type : NULL;
    }
    for (f = c->families; f; f = f->older) {
        Constructor *k = constructor(f, name);
        if (k) {
            Family *at = instance_at(c, ctx, f, term);
            return at ? at->constructors[k - f->constructors].type : NULL;
        }
    }
    return NULL;
}

static Atom *j_at(Typing *c, Atom *motive, Atom *value, Atom *path) {
    return two(c, "App", two(c, "App", motive, value), path);
}

/* Read the type of a checked elimination without synthesizing types
 * again for its arguments. Bare lambdas in a normalized argument need
 * not carry an annotation; their domain is in the operator's type. */
static Atom *neutral_head_type(Typing *, const Local *, Atom *);

static Atom *neutral_type(Typing *c, const Local *ctx, Atom *input) {
    return neutral_head_type(c, ctx, weak_head(c, input));
}

static Atom *neutral_head_type(Typing *c, const Local *ctx, Atom *x) {
    if (!x || !spend(c)) return NULL;
    if (variable(x) || form(x, "quote", 1) || form(x, "Ref", 1)) return infer(c, ctx, x);
    if (form(x, "App", 2)) {
        Atom *pi = weak_head(c, neutral_type(c, ctx, arg(x, 1)));
        return form(pi, "Pi", 2) ? open_body(c, arg(pi, 2), arg(x, 2)) : NULL;
    }
    if (form(x, "Fst", 1) || form(x, "Snd", 1)) {
        Atom *s = weak_head(c, neutral_type(c, ctx, arg(x, 1)));
        if (!form(s, "Sigma", 2)) return NULL;
        return form(x, "Fst", 1) ? arg(s, 1)
            : open_body(c, arg(s, 2), one(c, "Fst", arg(x, 1)));
    }
    if (form(x, "J", 6))
        return j_at(c, arg(x, 3), arg(x, 5), arg(x, 6));
    if (form(x, "IndG", 6)) {
        Atom *indices = arg(x, 5), *motive = arg(x, 3);
        for (CettaExprIndex i = 1; i < indices->expr.len; ++i)
            motive = two(c, "App", motive, indices->expr.elems[i]);
        return two(c, "App", motive, arg(x, 6));
    }
    if (form(x, "Unquote", 1) || form(x, "CodeApp", 2)) {
        Atom *code = weak_head(c, neutral_type(c, ctx, arg(x, 1)));
        if (!form(code, "Code", 1)) return NULL;
        if (form(x, "Unquote", 1)) return arg(code, 1);
        Atom *pi = weak_head(c, arg(code, 1));
        return form(pi, "Pi", 2)
            ? one(c, "Code", open_body(c, arg(pi, 2), one(c, "Unquote", arg(x, 2)))) : NULL;
    }
    return NULL;
}

/* Application pairs are traversed in one caller context. A literal
 * equality here is only a way to locate their common prefix. */
static bool read_call(void *view, uint64_t key, CettaMamApplication *app) {
    (void)view;
    Atom *t = (Atom *)(uintptr_t)key;
    if (!form(t, "App", 2)) return false;
    *app = (CettaMamApplication){(uintptr_t)arg(t, 1), (uintptr_t)arg(t, 2)};
    return true;
}

static bool same_argument(uint64_t a, uint64_t b) {
    return atom_eq((Atom *)(uintptr_t)a, (Atom *)(uintptr_t)b);
}

typedef struct {
    Atom **right;
    unsigned common;
    uint64_t head_cost, cost;
} NeutralCall;

static bool compare_call(Typing *, const Local *, Atom *, Atom *, bool *);

static bool convert(Typing *, const Local *, Atom *, Atom *, Atom *);

static bool lambda(Atom *x) { return form(x, "Lam", 1) || form(x, "Lam", 2); }

static Atom *at_fresh(Typing *c, Atom *x) {
    Atom *f = weak_head(c, x);
    if (!f) return NULL;
    return lambda(f) ? arg(f, (unsigned)f->expr.len - 1) :
        two(c, "App", weaken(c, f, 1), local_index(c, 0));
}

static Atom *compare_spine(Typing *c, const Local *ctx, Atom *kind,
                           Atom *left, Atom *right, RelayCheckCursor *task) {
    if (!kind || !left->expr.len || left->expr.len != right->expr.len ||
        left->expr.len > UINT_MAX) return NULL;
    return declared_spine(c, ctx, kind, left, right, (unsigned)left->expr.len - 1, task);
}

/* A motive takes its indices in order, then the scrutinee (the path
 * for J). Compare the resulting types under that very telescope. */
static bool compare_motive(Typing *c, const Local *ctx, unsigned n, Atom *indices,
                           Atom *last, Atom *l, Atom *r) {
    if (!last || !l || !r || !spend(c)) return false;
    if (n && !form(indices, "Pi", 2)) return false;
    Local inner = {n ? arg(indices, 1) : last, ctx};
    Atom *a = at_fresh(c, l), *b = at_fresh(c, r);
    if (!n) return same(c, &inner, a, b);
    return compare_motive(c, &inner, n - 1, arg(indices, 2), last, a, b);
}

static bool compare_fold(Typing *c, const Local *ctx, Atom *x, Atom *y) {
    Family *f = family(c, arg(x, 1));
    if (!f || !atom_eq(arg(x, 1), arg(y, 1))) return false;
    Atom *params = arg(x, 2);
    f = instance_at(c, ctx, f, params);
    if (!f) return false;
    Atom *tail = compare_spine(c, ctx, f->type, params, arg(y, 2), NULL);
    unsigned n = f->arity - f->parameters;
    Atom *general = head_spine(c, f->name, params, n);
    if (!tail || !compare_motive(c, ctx, n, tail, general, arg(x, 3), arg(y, 3)))
        return false;
    for (unsigned i = 0; i < f->size; ++i) {
        Constructor *k = &f->constructors[i];
        Atom *a = method_at(arg(x, 4), k->name, NULL);
        Atom *b = method_at(arg(y, 4), k->name, NULL);
        Atom *type = method_type(c, f, k, params, arg(x, 3));
        if (!equal_at(c, ctx, type, a, b)) return false;
    }
    if (!compare_spine(c, ctx, tail, arg(x, 5), arg(y, 5), NULL)) return false;
    Atom *target = at_indices(c, general, n, arg(x, 5));
    return equal_at(c, ctx, target, arg(x, 6), arg(y, 6));
}

static bool compare_path(Typing *c, const Local *ctx, Atom *x, Atom *y) {
    Atom *a = arg(x, 1), *base = arg(x, 2), *motive = arg(x, 3);
    if (!same(c, ctx, a, arg(y, 1)) || !equal_at(c, ctx, a, base, arg(y, 2)))
        return false;
    Atom *id = three(c, "Id", weaken(c, a, 1), weaken(c, base, 1), local_index(c, 0));
    Atom *domain = two(c, "Pi", a, id);
    if (!compare_motive(c, ctx, 1, domain, id, motive, arg(y, 3))) return false;
    return equal_at(c, ctx, j_at(c, motive, base, one(c, "Refl", base)), arg(x, 4), arg(y, 4)) &&
        equal_at(c, ctx, a, arg(x, 5), arg(y, 5)) &&
        equal_at(c, ctx, three(c, "Id", a, base, arg(x, 5)), arg(x, 6), arg(y, 6));
}

static bool convert_body(Typing *c, const Local *ctx, Atom *type, Atom *a, Atom *b,
                         RelayCheckCursor *task) {
    Atom *x = weak_head(c, a);
    Atom *y = weak_head(c, b);
    if (!x || !y) return false;
    if (atom_eq(x, y)) return true;

    /* Only expand at the common checked Pi or Sigma, never at Code,
     * Id, or an uninterpreted family. Two neutrals need no expansion. */
    if (lambda(x) || lambda(y)) {
        Atom *pi = weak_head(c, type);
        if (!form(pi, "Pi", 2)) return false;
        Local inner = {arg(pi, 1), ctx};
        return equal_at(c, &inner, arg(pi, 2), at_fresh(c, x), at_fresh(c, y));
    }
    if (form(x, "Pair", 2) || form(y, "Pair", 2)) {
        Atom *s = weak_head(c, type);
        if (!form(s, "Sigma", 2)) return false;
        Atom *l = one(c, "Fst", x), *r = one(c, "Fst", y);
        return equal_at(c, ctx, arg(s, 1), l, r) &&
            equal_at(c, ctx, open_body(c, arg(s, 2), l), one(c, "Snd", x), one(c, "Snd", y));
    }
    if (x->kind != ATOM_EXPR || y->kind != ATOM_EXPR || !x->expr.len ||
        x->expr.len != y->expr.len || !atom_eq(arg(x, 0), arg(y, 0))) return false;
    if (form(x, "Pi", 2) || form(x, "Sigma", 2)) {
        Local inner = {arg(x, 1), ctx};
        return same(c, ctx, inner.domain, arg(y, 1)) &&
               same(c, &inner, arg(x, 2), arg(y, 2));
    }
    if (form(x, "App", 2)) {
        bool equal;
        if (form(arg(x, 1), "App", 2) && form(arg(y, 1), "App", 2) &&
            compare_call(c, ctx, x, y, &equal)) return equal;
        Atom *f = arg(x, 1);
        if (!convert(c, ctx, NULL, f, arg(y, 1))) return false;
        Atom *pi = weak_head(c, neutral_type(c, ctx, f));
        return form(pi, "Pi", 2) && equal_at(c, ctx, arg(pi, 1), arg(x, 2), arg(y, 2));
    }
    if (form(x, "Id", 3)) {
        Atom *t = arg(x, 1);
        return same(c, ctx, t, arg(y, 1)) &&
            equal_at(c, ctx, t, arg(x, 2), arg(y, 2)) &&
            equal_at(c, ctx, t, arg(x, 3), arg(y, 3));
    }
    if (form(x, "Refl", 1)) {
        Atom *id = weak_head(c, type);
        return form(id, "Id", 3) && equal_at(c, ctx, arg(id, 1), arg(x, 1), arg(y, 1));
    }
    if (form(x, "J", 6)) return compare_path(c, ctx, x, y);
    if (form(x, "IndG", 6)) return compare_fold(c, ctx, x, y);
    if (form(x, "+", 2) && available(c, arg(x, 0))) {
        Atom *number = sym(c, "Number");
        return equal_at(c, ctx, number, arg(x, 1), arg(y, 1)) &&
               equal_at(c, ctx, number, arg(x, 2), arg(y, 2));
    }
    if (form(x, "quote", 1)) return false; /* only literal equality above */
    if (form(x, "Code", 1)) return same(c, ctx, arg(x, 1), arg(y, 1));
    if (form(x, "CodeApp", 2))
        return convert(c, ctx, NULL, arg(x, 1), arg(y, 1)) &&
               convert(c, ctx, NULL, arg(x, 2), arg(y, 2));
    if (form(x, "Unquote", 1) || form(x, "Fst", 1) || form(x, "Snd", 1))
        return convert(c, ctx, NULL, arg(x, 1), arg(y, 1));
    return compare_spine(c, ctx, typed_operator(c, ctx, x), x, y, task) != NULL;
}

/* Symmetric conversion memo (CettaMamSymMemo) gated by ambient-purity
 * context strengthening (cetta_mam_hoist_admissible): a completed pure
 * conversion that never reads ctx or ambient requirements is valid across
 * all enclosing binders and in both directions (a,b) and (b,a), while
 * replaying its exact step debit. Asymmetric subsumes() stays outside. */
static bool convert_step(Typing *c, const Local *ctx, Atom *type, Atom *a, Atom *b,
                         RelayCheckCursor *task) {
    if (!a || !b || !spend(c)) return false;
    if (atom_eq(a, b)) return true;
    bool can_memo = c->memo && !c->probing && !c->retained && !c->obligations &&
        (a->kind == ATOM_EXPR || b->kind == ATOM_EXPR) &&
        atom_is_exact_data(a) && atom_is_exact_data(b) &&
        (!type || atom_is_exact_data(type));
    if (can_memo && c->memo->conv_sym.used) {
        uint32_t id_a = conv_intern_find(&c->memo->conv_atoms, a);
        uint32_t id_b = id_a ? conv_intern_find(&c->memo->conv_atoms, b) : 0u;
        uint32_t id_t = (id_b && type) ? conv_intern_find(&c->memo->conv_atoms, type) : 0u;
        if (id_a && id_b && (!type || id_t)) {
            CettaMamSymHit hit = cetta_mam_sym_get(&c->memo->conv_sym, id_t, id_a, id_b);
            if (hit.value && hit.value <= c->memo->conv_debit_len &&
                replay(c, c->memo->conv_debits[hit.value - 1u]))
                return true;
        }
    }
    CettaMamReadClock deps0 = can_memo ? c->memo->dependencies : (CettaMamReadClock){0};
    CettaMamReadClock names0 = can_memo ? c->memo->names : (CettaMamReadClock){0};
    uint64_t steps0 = c->result.steps;
    bool ok = convert_body(c, ctx, type, a, b, task);
    if (ok && can_memo && !c->result.reason &&
        c->episode->completion == CETTA_EVAL_COMPLETE) {
        uint64_t cost = c->result.steps == UINT64_MAX ? UINT64_MAX : c->result.steps - steps0;
        if (cost >= 4u && cost != UINT64_MAX &&
            cetta_mam_hoist_admissible(deps0, c->memo->dependencies,
                c->obligations != NULL || c->result.reason != NULL, false) &&
            cetta_mam_hoist_admissible(names0, c->memo->names, false, false))
            conv_sym_record(c->memo, type, a, b, cost);
    }
    return ok;
}

static bool convert(Typing *c, const Local *ctx, Atom *type, Atom *a, Atom *b) {
    return convert_step(c, ctx, type, a, b, NULL);
}

/* Each pair in a declared application compares at the instantiated
 * domain of its left operand. Only a completed mismatch can hand the
 * original two types to the directional inclusion rules. */
static bool continue_comparison(Typing *c, Atom *left, Atom *right, RelayCheckCursor *task) {
    IndexComparison *cmp = &task->comparison;
    if (cmp->different) return false;
    if (!cmp->left && !cmp->later) *cmp = (IndexComparison){.left = left, .right = right};
    while (cmp->left || cmp->later) {
        if (cmp->left) {
            CheckReturn *before = cmp->later;
            if (convert_step(c, NULL, cmp->type, cmp->left, cmp->right, task)) {
                cmp->left = NULL;
            } else if (c->result.reason || c->episode->completion != CETTA_EVAL_COMPLETE) {
                return false;
            } else if (cmp->later == before) {
                cmp->different = true;
                return false;
            }
            continue;
        }
        CheckReturn *f = cmp->later;
        if (!continue_spine(c, f, task)) {
            if (cmp->left) continue;
            return false;
        }
        cmp->later = f->outer;
    }
    return true;
}

static bool same(Typing *c, const Local *ctx, Atom *a, Atom *b) {
    return convert(c, ctx, NULL, a, b);
}

static bool equal_at(Typing *c, const Local *ctx, Atom *type, Atom *a, Atom *b) {
    return type && convert(c, ctx, type, a, b);
}
