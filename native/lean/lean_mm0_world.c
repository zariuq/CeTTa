/* A dependency is a prior declaration block. Traverse names and types
 * before rendering any proof. Only a checked definition contributes a
 * delta equation, never an opaque declaration or a theorem. */
#include "lean_mm0.h"

#include "lean_history.h"

static void need(LeanClaim *c, LeanReferences *refs, LeanTerm x) {
    if (receipt_tick(c) && !lean_collect(c->k, refs, x, false))
        resource(c, "MMB dependency graph");
}

/* The independent admission reader expands literals in inductive
 * telescopes and recursor equations, even with compact literals enabled
 * in ordinary definitions. Match its natLitUnaryBound here. */
static LeanTerm inductive_expr(LeanClaim *c, LeanTerm x) {
    LeanKernel *k = c->k;
    TcTermMemo *map = &c->history->inductive;
    LeanTerm old = tc_memo_get(map, x);
    if (old) return old;
    if (!receipt_tick(c)) return 0;
    LeanTerm a = first(k, x), b = second(k, x), t = x;
    switch (tag(k, x)) {
    case L_NAT: {
        if (tc_kind(k->terms, a) != TC_INTEGER || (uint64_t)tc_value(k->terms, a) > 64)
            return outside(c, "MMB inductive literal exceeds the admission bound");
        t = mono(k, k->nat_zero);
        LeanTerm s = mono(k, k->nat_succ);
        for (uint32_t n = index_of(k, a); n; --n) t = app(k, s, t);
        break;
    }
    case L_APP: t = app(k, inductive_expr(c, a), inductive_expr(c, b)); break;
    case L_LAM: case L_PI:
        t = LEAN_NODE(k, tag(k, x), inductive_expr(c, a), bind_term(k, inductive_expr(c, body_of(k, x))));
        break;
    case L_PROJ: t = projection(k, a, index_of(k, b), inductive_expr(c, third(k, x))); break;
    case L_STRING: return outside(c, "MMB inductive string");
    default: break;
    }
    return c->graph.writer->error.status ? 0 : cached(c, map, x, t);
}

static Form closed(LeanClaim *c, LeanTerm params, LeanTerm x, bool in_block) {
    LeanTerm t = receipt_zeta(c, c->k->nil, x);
    return receipt_expr(c, in_block ? inductive_expr(c, t) : t, params, c->empty, 0);
}

static bool fact(LeanClaim *c, Form f) {
    if (!f || !lean_reserve(c->k, (void **)&c->facts, &c->capacity, c->nfacts+1, sizeof(f))) return false;
    c->facts[c->nfacts++] = f;
    if (named(c, f, "has")) return lean_put(c->k, &c->declarations, operand(c, f, 1), f);
    return true;
}

static LeanTerm parameters(LeanKernel *k, LeanTerm xs) {
    uint32_t n = width(k, xs);
    LeanTerm *ls = n ? malloc(n*sizeof(LeanTerm)) : NULL;
    if (n && !ls) { lean_fail(k, LEAN_RESOURCE, "universe arguments"); return 0; }
    for (uint32_t i = 0; i < n; ++i) ls[i] = LEAN_NODE(k, L_PARAM, part(k, xs, i));
    LeanTerm out = lean_vector(k, ls, n);
    free(ls);
    return out;
}

static bool equation(LeanClaim *c, LeanTerm params, LeanTerm lhs, LeanTerm rhs, LeanTerm type,
                     bool in_block) {
    Form u = receipt_num(c, width(c->k, params));
    return fact(c, FORM(c, "equation", c->world, u, closed(c, params, lhs, in_block),
                        closed(c, params, rhs, in_block), closed(c, params, type, in_block)));
}

/* The right side has already been checked against the constructor and
 * the induction hypotheses. It supplies the common binder telescope. */
static LeanTerm telescope(LeanClaim *c, LeanTerm rhs, uint32_t n, LeanTerm term, bool product) {
    if (!n) return term;
    LeanKernel *k = c->k;
    if (!receipt_tick(c) || (tag(k, rhs) != L_LAM && tag(k, rhs) != L_PI))
        return outside(c, "MMB recursor telescope");
    LeanTerm b = telescope(c, body_of(k, rhs), n-1, term, product);
    return product ? pi(k, domain(k, rhs), b) : lam(k, domain(k, rhs), b);
}

static bool computation(LeanClaim *c, const LeanDecl *rec, const LeanEquation *eq) {
    if (!eq->lhs || !eq->type) return outside(c, "MMB computation equation");
    return equation(c, rec->params, eq->lhs, eq->value, eq->type, true);
}

static bool quotient(LeanClaim *c) {
    LeanKernel *k = c->k;
    const LeanDecl *d = lean_find(k, k->quot[2]);
    if (!d) return outside(c, "MMB quotient history");
    LeanTerm ls = parameters(k, d->params);
    LeanTerm lhs = constant(k, d->name, ls);
    for (uint32_t j = 5; j; --j) lhs = app(k, lhs, var(k, j));
    LeanTerm mk = constant(k, k->quot[1], LEAN_TUPLE(k, part(k, ls, 0)));
    LeanTerm obj = app3(k, mk, var(k, 5), var(k, 4), var(k, 0));
    LeanTerm arg = var(k, 4);
    lhs = telescope(c, d->type, 5, lam(k, arg, app(k, lhs, obj)), false);
    LeanTerm rhs = telescope(c, d->type, 5, lam(k, arg, app(k, var(k, 2), var(k, 0))), false);
    LeanTerm ty = telescope(c, d->type, 5, pi(k, arg, var(k, 3)), true);
    return equation(c, d->params, lhs, rhs, ty, false);
}

/* eta is expressed using the recursor in the library. Each projection
 * supplies the earlier projections to the next dependent field type. */
static bool structure_equation(LeanClaim *c, const LeanDecl *d, const LeanDecl *rec) {
    LeanKernel *k = c->k;
    if (d->recursive || d->indices || width(k, d->ctors) != 1 ||
        width(k, d->params) == width(k, rec->params)) return true;
    if (rec->motives != 1) return outside(c, "MMB mutual structure");
    const LeanDecl *ctor = lean_find(k, part(k, d->ctors, 0));
    if (!ctor || width(k, ctor->field_levels) != ctor->fields) return outside(c, "MMB field sorts");
    uint32_t n = d->num_params, count = width(k, d->params);
    LeanTerm params = parameters(k, d->params), self = var(k, 0);
    LeanTerm st = constant(k, d->name, params), mk = constant(k, ctor->name, params);
    LeanTerm fields = ctor->type;
    for (uint32_t j = n; j; --j) {
        st = app(k, st, var(k, j-1));
        mk = app(k, mk, var(k, j));
        if (tag(k, fields) != L_PI) return outside(c, "MMB structure telescope");
        fields = lean_open(k, fields, var(k, j));
    }
    LeanTerm arg_type = lift(k, st, 1), telescope_type = fields;
    LeanTerm *ls = malloc(((size_t)count+1)*sizeof(*ls));
    TcBinderImage *sigma = malloc(((size_t)n+1)*sizeof(*sigma));
    if (!ls || !sigma) { free(ls); free(sigma); return resource(c, "MMB structure telescope"); }
    for (uint32_t j = 0; j < count; ++j) ls[j+1] = part(k, params, j);
    sigma[0] = (TcBinderImage){0, self};
    for (uint32_t j = 1; j <= n; ++j) sigma[j] = (TcBinderImage){j, var(k, j+1)};
    for (uint32_t i = 0; i < ctor->fields; ++i) {
        LeanTerm result;
        if (!receipt_tick(c) || tag(k, fields) != L_PI ||
            tc_binder_substitute_scope(k->binder, domain(k, fields), sigma, n+1, &result)
                != TC_DECIDED_ADMITTED) {
            free(sigma); free(ls);
            return outside(c, "MMB projection motive");
        }
        ls[0] = part(k, ctor->field_levels, i);
        LeanTerm fn = constant(k, rec->name, lean_vector(k, ls, count+1));
        for (uint32_t j = n; j; --j) fn = app(k, fn, var(k, j));
        LeanTerm select = telescope(c, telescope_type, ctor->fields, var(k, ctor->fields-1-i), false);
        LeanTerm projection = app3(k, fn, lam(k, arg_type, result), select, self);
        fields = lean_open(k, fields, projection);
        mk = app(k, mk, projection);
    }
    free(sigma);
    free(ls);
    /* Local parameter domains strip elaborator annotations (for
     * example outParam). They are the recursor's checked prefix. */
    return equation(c, d->params, telescope(c, rec->type, n, lam(k, st, self), false),
                    telescope(c, rec->type, n, lam(k, st, mk), false),
                    telescope(c, rec->type, n, pi(k, st, arg_type), true), true);
}

static bool structures(LeanClaim *c, const LeanDecl *family) {
    LeanKernel *k = c->k;
    if (width(k, family->ctors) != 1) return true;
    const LeanDecl *ctor = lean_find(k, part(k, family->ctors, 0));
    if (!ctor) return outside(c, "MMB structure");
    Form tn = receipt_name(c, family->name), cn = receipt_name(c, ctor->name);
    Form u = receipt_num(c, width(k, ctor->params)), p = receipt_num(c, ctor->num_params);
    Form i = receipt_num(c, family->indices), n = receipt_num(c, ctor->fields);
    Form ty = closed(c, ctor->params, ctor->type, true);
    if (!fact(c, FORM(c, "structInfo", c->world, tn, cn, u, p, i, n, ty))) return false;
    return family->recursive || family->indices ||
           fact(c, FORM(c, "structEtaInfo", c->world, tn, cn, u, p, n));
}

static bool block(LeanClaim *c, size_t start, size_t end) {
    LeanKernel *k = c->k;
    const LeanDecl *first = k->decls + start;
    for (size_t j = start; j < end; ++j) {
        const LeanDecl *d = k->decls+j;
        Form ty = closed(c, d->params, d->type, first->kind == LD_FAMILY), name = receipt_name(c, d->name);
        Form u = receipt_num(c, width(k, d->params));
        if (!fact(c, FORM(c, "has", c->world, name, u, ty))) return false;
    }
    if (first->kind == LD_DEF) {
        LeanTerm lhs = constant(k, first->name, parameters(k, first->params));
        return equation(c, first->params, lhs, first->value, first->type, false);
    }
    if (first->kind == LD_QUOT) return quotient(c);
    if (first->kind != LD_FAMILY) return true;
    for (size_t j = start; j < end; ++j) {
        const LeanDecl *rec = k->decls+j;
        if (rec->kind != LD_REC) continue;
        for (uint32_t i = 0; i < rec->rule_count; ++i)
            if (!computation(c, rec, rec->rules+i)) return false;
    }
    for (size_t j = start; j < end && k->decls[j].kind == LD_FAMILY; ++j) {
        const LeanDecl *d = k->decls+j;
        const LeanDecl *rec = lean_find(k, lean_suffix(k, d->name, "rec"));
        if (!rec || rec->kind != LD_REC || rec->family != d->name)
            return outside(c, "MMB family recursor");
        if (!structure_equation(c, d, rec)) return false;
    }
    for (size_t j = start; j < end && k->decls[j].kind == LD_FAMILY; ++j)
        if (!structures(c, k->decls+j)) return false;
    if (first->name == k->nat && lean_literal_type(k, LEAN_NODE(k, L_NAT, small(k, 0))))
        return fact(c, FORM(c, "natInduct", c->world, receipt_name(c, k->nat),
                            receipt_name(c, k->nat_zero), receipt_name(c, k->nat_succ)));
    return true;
}

bool receipt_dependencies(LeanClaim *c, LeanTerm ctx, LeanTerm value, LeanTerm type, LeanTerm rhs) {
    LeanKernel *k = c->k;
    LeanReceipts *r = c->history;
    LeanReferences refs = {0};
    need(c, &refs, receipt_zeta(c, ctx, value));
    need(c, &refs, receipt_zeta(c, ctx, type));
    if (rhs && rhs != value) need(c, &refs, receipt_zeta(c, ctx, rhs));
    for (LeanTerm it = ctx; it != k->nil; it = first(k, it))
        if (!third(k, it)) need(c, &refs, receipt_zeta(c, first(k, it), second(k, it)));
    size_t *used = r->blocks ? malloc(r->blocks * sizeof(*used)) : NULL;
    if (r->blocks && !used) {
        lean_references_free(&refs);
        return resource(c, "MMB dependencies");
    }
    size_t count = 0;
    for (size_t i = r->blocks; i; --i) {
        size_t start = i > 1 ? r->ends[i-2] : 0, end = r->ends[i-1];
        bool hit = false;
        for (size_t j = start; j < end && !hit; ++j) hit = tc_memo_get(&refs.seen, k->decls[j].name) != 0;
        if (!hit) continue;
        used[count++] = i;
        for (size_t j = start; j < end; ++j) {
            const LeanDecl *d = k->decls+j;
            need(c, &refs, receipt_zeta(c, k->nil, d->type));
            if (d->kind == LD_DEF) need(c, &refs, receipt_zeta(c, k->nil, d->value));
            for (uint32_t a = 0; a < d->rule_count; ++a) need(c, &refs, d->rules[a].value);
        }
    }
    lean_references_free(&refs);
    bool ok = true;
    while (ok && count) {
        size_t i = used[--count];
        ok = block(c, i > 1 ? r->ends[i-2] : 0, r->ends[i-1]);
    }
    free(used);
    return ok;
}

Form receipt_bundle(LeanClaim *c, size_t start, size_t n) {
    if (n == 1) return c->facts[start];
    size_t m = n/2;
    return FORM(c, "wconj", receipt_bundle(c, start, m), receipt_bundle(c, start+m, n-m));
}

Proof receipt_world(LeanClaim *c, Form fact) {
    if (!fact || !receipt_tick(c)) return 0;
    Proof p = tc_memo_get(&c->witnesses, fact);
    if (p) return p;
    size_t i = 0;
    while (i < c->nfacts && c->facts[i] != fact) ++i;
    if (i == c->nfacts) return outside(c, "MMB unlicensed world fact");
    if (c->required) {
        /* Local lemmas quantify over exactly the facts they cite. A
         * caller is free to project those facts from its own bundle. */
        uint32_t n = c->graph.statement.nhyps;
        if (n >= 256) return resource(c, "MMB local hypothesis stack");
        c->required[n] = fact;
        c->graph.statement.nhyps = n+1;
        p = mmb_hypothesis(&c->graph, n);
    } else if (c->nfacts <= 200) p = mmb_hypothesis(&c->graph, (uint32_t)i);
    else {
        p = mmb_hypothesis(&c->graph, 0);
        for (size_t n = c->nfacts; n > 1;) {
            size_t m = n/2;
            if (i < m) { p = USE(c, "wfst", 0, p); n = m; }
            else { p = USE(c, "wsnd", 0, p); i -= m; n -= m; }
        }
    }
    return cached(c, &c->witnesses, fact, p);
}
