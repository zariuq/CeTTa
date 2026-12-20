/* Projection evidence follows the constructor type. First specialize
 * its parameters, then open the earlier fields at the corresponding
 * projections of the receiver. The Prop path records each dependency. */
#include "lean_mm0.h"

static Form field(LeanClaim *c, Proof p, uint32_t i) {
    return operand(c, claim_of(c, p), i);
}

static Proof spine(LeanClaim *c, Form t, uint32_t n) {
    if (!receipt_tick(c)) return 0;
    Proof p = AX(c, "appNil", FORM(c, "appList", c->zero, t, CONST(c, "enil"), t));
    while (n-- && p) {
        if (!named(c, field(c, p, 1), "app")) return outside(c, "MMB projection spine");
        p = USE(c, "appCons", 0, p);
    }
    return p;
}

static Proof index_lt(LeanClaim *c, uint32_t i, uint32_t n) {
    if (i >= n) return outside(c, "MMB projection index");
    Proof p = AX(c, "belowZero", FORM(c, "below", c->zero, receipt_num(c, n-i)));
    while (i-- && p) p = USE(c, "belowNext", 0, p);
    return p;
}

static Proof nonzero(LeanClaim *c, Form l) {
    if (!l || !receipt_tick(c)) return 0;
    Form goal = FORM(c, "neverZero", l);
    if (named(c, l, "succ")) return AX(c, "nzSucc", goal);
    if (named(c, l, "join")) {
        Proof a = nonzero(c, operand(c, l, 0));
        if (a) return USE(c, "nzJoinL", goal, a);
        Proof b = nonzero(c, operand(c, l, 1));
        if (b) return USE(c, "nzJoinR", goal, b);
    }
    if (named(c, l, "imax")) {
        Proof b = nonzero(c, operand(c, l, 1));
        if (b) return USE(c, "nzImp", goal, b);
    }
    return 0;
}

static Proof info(LeanClaim *c, Form name, bool eta) {
    for (size_t i = 0; i < c->nfacts; ++i) {
        Form f = c->facts[i];
        if (named(c, f, eta ? "structEtaInfo" : "structInfo") && operand(c, f, 1) == name)
            return receipt_world(c, f);
    }
    return outside(c, "MMB structure information");
}

static Proof sort_of(LeanClaim *c, Form g, Form expr) {
    LeanKernel *k = c->k;
    LeanTerm ctx = receipt_context(c, g), t = receipt_read(c, g, expr);
    Proof p = receipt_typing(c, g, lean_expose(k, lean_infer(k, ctx, t), L_SORT));
    return receipt_fit(c, p, equality(c, g, expr, expr, field(c, p, 5)));
}

/* The declaration supplies a literal product. Its binder must be
 * fresh for the original telescope and the incoming value. Renaming
 * is justified separately from typing. */
static Proof open_type(LeanClaim *c, Form r, uint64_t avoid) {
    if (!r || !named(c, r, "pi")) return outside(c, "MMB field telescope");
    Form pi = receipt_apart(c, r, avoid | receipt_names(c, r));
    return receipt_alpha(c, r, pi);
}

/* Selection specializes the parameters. Reduction also checks each
 * actual argument against the domain after the earlier substitutions. */
static Proof walk_list(LeanClaim *c, Form g, Form values, Form r, bool check, uint64_t bound) {
    if (!r || !values || !receipt_tick(c)) return 0;
    if (named(c, values, "enil")) {
        Form goal = check ? FORM(c, "walkArgs", c->world, c->n, g, values, r, r)
                          : FORM(c, "walkParams", c->world, c->n, g, c->zero, values, r, r);
        return AX(c, check ? "walkArgsNil" : "walkParamsNil", goal);
    }
    Proof h = open_type(c, r, bound | receipt_names(c, g) | receipt_names(c, values));
    if (!h) return 0;
    Form pi = field(c, h, 1), value = operand(c, values, 0);
    Proof typed = 0;
    if (check) {
        Form a = operand(c, pi, 1);
        LeanTerm x = receipt_read(c, g, value), t = receipt_read(c, g, a);
        LeanProof p = lean_check(c->k, receipt_context(c, g), x, t);
        typed = receipt_fit(c, receipt_typing(c, g, p), equality(c, g, value, value, a));
        if (!typed) return 0;
    }
    Proof sub = receipt_subst(c, operand(c, pi, 0), value, operand(c, pi, 2));
    Proof rest = walk_list(c, g, operand(c, values, 1), field(c, sub, 3), check,
                           bound | receipt_names(c, operand(c, pi, 0)));
    return check ? USE(c, "walkArgsCons", 0, h, typed, sub, rest)
                 : USE(c, "walkParamsCons", 0, h, sub, rest);
}

static Proof walk_fields(LeanClaim *c, Form g, Form tn, Form object, Form r, uint32_t j, uint32_t i,
                         bool guarded, uint64_t avoid) {
    if (!r || !receipt_tick(c)) return 0;
    Form pos = receipt_num(c, j);
    if (i == j) {
        Form goal = FORM(c, guarded ? "walkFieldsG" : "walkFields",
                         c->world, c->n, g, tn, object, pos, pos, r, r);
        return AX(c, guarded ? "walkFieldsGNil" : "walkFieldsNil", goal);
    }
    Proof h = open_type(c, r, avoid);
    if (!h) return 0;
    Form pi = field(c, h, 1), x = operand(c, pi, 0), a = operand(c, pi, 1), b = operand(c, pi, 2);
    Proof sub = receipt_subst(c, x, FORM(c, "proj", tn, pos, object), b);
    if (guarded) {
        if (receipt_names(c, b) & receipt_names(c, x)) {
            Proof dom = receipt_fit(c, sort_of(c, g, a), equality(c, g, a, a, FORM(c, "univ", c->base)));
            h = USE(c, "fstepProp", 0, h, dom);
        } else h = USE(c, "fstepFree", FORM(c, "fstep", c->world, c->n, g, r, pi), h);
    }
    Proof rest = walk_fields(c, g, tn, object, field(c, sub, 3), j+1, i, guarded,
                             avoid | receipt_names(c, x));
    return USE(c, guarded ? "walkFieldsGStep" : "walkFieldsStep", 0, h, sub, rest);
}

Proof receipt_projection(LeanClaim *c, Form g, LeanTerm expr, Proof obj) {
    LeanKernel *k = c->k;
    if (!obj || !receipt_tick(c)) return 0;
    LeanTerm name = first(k, expr);
    const LeanDecl *d = lean_find(k, name);
    if (!d || width(k, d->ctors) != 1) return outside(c, "MMB projection");
    uint32_t i = index_of(k, second(k, expr));
    Form tn = receipt_name(c, name), a = field(c, obj, 3), b = field(c, obj, 4);
    Form type = field(c, obj, 5);
    Proof indices = spine(c, type, d->indices);
    Proof params = spine(c, field(c, indices, 1), d->num_params);
    Form ls = operand(c, field(c, params, 1), 1), xs = field(c, params, 2);
    Proof record = info(c, tn, false);
    const LeanDecl *ctor = lean_find(k, part(k, d->ctors, 0));
    if (!record || !ctor || !params) return 0;
    Form domain = field(c, record, 7);
    Proof inst = receipt_instance(c, ls, domain);
    Form ctor_type = field(c, inst, 2);
    Proof level = receipt_instance(c, ls, field(c, record, 8));
    Form l = field(c, level, 2);
    Proof formation = receipt_fit(c, sort_of(c, g, type),
                                  equality(c, g, type, type, FORM(c, "univ", l)));
    Proof nz = nonzero(c, l);
    uint64_t context = receipt_names(c, g);
    Proof ps = walk_list(c, g, xs, ctor_type, false, 0);
    Form start = field(c, ps, 6);
    Proof fs = walk_fields(c, g, tn, a, start, 0, i, !nz, context | receipt_names(c, a));
    Form last = field(c, fs, 8);
    uint64_t used = context | receipt_names(c, domain) | receipt_names(c, ctor_type) |
                    receipt_names(c, type) | receipt_names(c, a) | receipt_names(c, b) |
                    receipt_names(c, start);
    Proof h = open_type(c, last, used);
    Form t = operand(c, field(c, h, 1), 1);
    Proof field_sort = sort_of(c, g, t);
    Proof guard = nz ? nz : receipt_universes(c, operand(c, field(c, field_sort, 5), 0), c->base);
    return USE(c, nz ? "projEq" : "projEqProp", 0, record, index_lt(c, i, ctor->fields),
               receipt_levels_eq(c, ls, ls), inst, level, params, indices, formation, obj,
               ps, fs, h, field_sort, guard);
}

static Proof nth(LeanClaim *c, Form xs, uint32_t i) {
    if (!xs || !receipt_tick(c)) return 0;
    if (!i) return AX(c, "nthHere", FORM(c, "nthExpr", c->zero, xs, operand(c, xs, 0)));
    Proof p = nth(c, operand(c, xs, 1), i-1);
    return USE(c, "nthNext", FORM(c, "nthExpr", receipt_num(c, i), xs, field(c, p, 2)), p);
}

Proof receipt_field(LeanClaim *c, Form g, LeanTerm expr, Proof obj) {
    if (!obj || !receipt_tick(c)) return 0;
    LeanKernel *k = c->k;
    LeanTerm name = first(k, expr), ctx = receipt_context(c, g);
    uint32_t index = index_of(k, second(k, expr));
    const LeanDecl *d = lean_find(k, name);
    if (!d) return outside(c, "MMB projection reduction");
    const LeanDecl *ctor = lean_find(k, part(k, d->ctors, 0));
    if (!ctor) return outside(c, "MMB missing constructor");
    Form v = field(c, obj, 4), tn = receipt_name(c, name);
    Proof fields = spine(c, v, ctor->fields), params = spine(c, field(c, fields, 1), d->num_params);
    Proof point = nth(c, field(c, fields, 2), index);
    LeanTerm proj = projection(k, name, index, receipt_read(c, g, v));
    LeanProof root = lean_infer(k, ctx, proj);
    Proof ty = receipt_typing(c, g, root);
    LeanTerm value = receipt_read(c, g, field(c, point, 2));
    Proof val = receipt_typing(c, g, lean_check(k, ctx, value, result(k, root)));
    Form projected = FORM(c, "proj", tn, receipt_num(c, index), v);
    Form term = field(c, point, 2), type = field(c, ty, 5);
    ty = receipt_fit(c, ty, equality(c, g, projected, projected, type));
    val = receipt_fit(c, val, equality(c, g, term, term, type));
    Proof record = info(c, tn, false);
    Form ls = operand(c, field(c, params, 1), 1);
    Proof inst = receipt_instance(c, ls, field(c, record, 7));
    Proof ps = walk_list(c, g, field(c, params, 2), field(c, inst, 2), true, 0);
    Proof fs = walk_list(c, g, field(c, fields, 2), field(c, ps, 5), true, 0);
    return USE(c, "projBeta", 0, record, receipt_levels_eq(c, ls, ls),
               index_lt(c, index, ctor->fields), params, fields, point, inst, ps, fs, ty, val);
}

Proof receipt_struct_eta(LeanClaim *c, Form g, const LeanStep *s) {
    LeanKernel *k = c->k;
    Proof obj = receipt_typing(c, g, s->premise[0]);
    LeanTerm type = result(k, s->premise[0]);
    uint32_t n;
    LeanTerm h = lean_spine(k, type, &n);
    const LeanDecl *d = lean_find(k, first(k, h));
    const LeanDecl *ctor = d ? lean_find(k, part(k, d->ctors, 0)) : NULL;
    if (!ctor || !receipt_tick(c)) return outside(c, "MMB eta constructor");
    Proof rhs = receipt_typing(c, g, lean_check(k, s->context, s->b, type));
    if (!obj || !rhs) return 0;
    /* The constructor application and the structure type must use the
     * very same parameter list. A lambda in this list can have received
     * a different fresh name on the constructor side. Reuse the spelling
     * from the object and justify the change by alpha conversion. */
    Form tn = receipt_name(c, d->name), e = field(c, obj, 3), t = field(c, obj, 5);
    Proof params = spine(c, t, n);
    if (!params) return 0;
    Form ls = operand(c, field(c, params, 1), 1);
    Form mk = FORM(c, "constant", receipt_name(c, ctor->name), ls);
    Form xs = field(c, params, 2);
    for (uint32_t j = 0; j < n; ++j) {
        mk = FORM(c, "app", mk, operand(c, xs, 0));
        xs = operand(c, xs, 1);
    }
    Proof ctor_params = spine(c, mk, n);
    Form fields = c->zero;
    for (uint32_t j = 0; j < ctor->fields; ++j) {
        mk = FORM(c, "app", mk, FORM(c, "proj", tn, fields, e));
        fields = FORM(c, "next", fields);
    }
    rhs = receipt_fit(c, rhs, equality(c, g, mk, mk, t));
    if (!rhs) return 0;
    Form goal = FORM(c, "appProjs", tn, e, fields, fields, mk, mk);
    Proof ps = AX(c, "appProjsNil", goal);
    for (uint32_t j = ctor->fields; j && ps; --j) ps = USE(c, "appProjsStep", 0, ps);
    return USE(c, "structEta", 0, info(c, tn, true), receipt_levels_eq(c, ls, ls),
               params, ctor_params, ps, obj, rhs);
}
