/* The history is extended only after checking the declaration's own
 * statement and, when present, its value. A theorem is opaque. The four
 * quotient constants are one extension, even in a sparse export. */
#include "lean_kernel.h"
#include <string.h>

bool lean_closed(LeanKernel *k, LeanTerm e) {
    if (!e || !lean_well_scoped(k, e)) return false;
    TcDecision d = tc_locally_closed(k->terms, e);
    if (d == TC_DECIDED_ADMITTED) return true;
    if (d == TC_DECIDED_NO_MEMORY) return lean_fail(k, LEAN_RESOURCE, "scope");
    return lean_fail(k, LEAN_REFUSE, "loose variable");
}

bool lean_formation(LeanKernel *k, LeanTerm e, LeanTerm *level, LeanProof *proof) {
    if (!lean_closed(k, e)) return false;
    LeanProof p = lean_expose(k, lean_infer(k, k->nil, e), L_SORT);
    if (!p || !lean_justify(k, p, k->nil, e, result(k, p))) return false;
    if (level) *level = first(k, result(k, p));
    if (proof) *proof = p;
    return k->status == LEAN_ACCEPT;
}

static LeanTerm at_level(LeanKernel *k, LeanTerm name, LeanTerm u) {
    return constant(k, name, LEAN_TUPLE(k, u));
}

static bool equality_installed(LeanKernel *k) {
    const LeanDecl *eq = lean_find(k, k->eq);
    if (!eq || eq->kind != LD_FAMILY || width(k, eq->params) != 1 ||
        width(k, eq->ctors) != 1 || eq->num_params != 2 || eq->indices != 1) return false;
    const LeanDecl *ctor = lean_find(k, part(k, eq->ctors, 0));
    if (!ctor || ctor->kind != LD_CTOR) return false;
    LeanTerm u = LEAN_NODE(k, L_PARAM, part(k, eq->params, 0));
    LeanTerm a = local_name(k, 0), x = local_name(k, 1);
    LeanTerm equal = at_level(k, k->eq, u);
    return eq->type == forall(k, a, sort(k, u), arrow(k, a, arrow(k, a, k->prop))) &&
           ctor->type == forall(k, a, sort(k, u), forall(k, x, a, app3(k, equal, a, x, x)));
}

static LeanTerm relation(LeanKernel *k, LeanTerm a) {
    return arrow(k, a, arrow(k, a, k->prop));
}

static LeanTerm quotient_type(LeanKernel *k, unsigned i, LeanTerm u, LeanTerm v) {
    LeanTerm a = local_name(k, 0), r = local_name(k, 1), b = local_name(k, 2);
    LeanTerm f = local_name(k, 3), x = local_name(k, 4), y = local_name(k, 5);
    LeanTerm quot = app2(k, at_level(k, k->quot[0], u), a, r);
    LeanTerm rest;
    switch (i) {
    case 0:
        rest = sort(k, u);
        break;
    case 1:
        rest = arrow(k, a, quot);
        break;
    case 2: {
        LeanTerm eq = app3(k, at_level(k, k->eq, v), b, app(k, f, x), app(k, f, y));
        LeanTerm respects = forall(k, x, a, forall(k, y, a, arrow(k, app2(k, r, x, y), eq)));
        rest = forall(k, b, sort(k, v), forall(k, f, arrow(k, a, b),
                      arrow(k, respects, arrow(k, quot, b))));
        break;
    }
    default: {
        LeanTerm mk = app3(k, at_level(k, k->quot[1], u), a, r, x);
        LeanTerm base = forall(k, x, a, app(k, b, mk));
        rest = forall(k, b, arrow(k, quot, k->prop), arrow(k, base, forall(k, y, quot, app(k, b, y))));
        break;
    }
    }
    return forall(k, a, sort(k, u), forall(k, r, relation(k, a), rest));
}

bool lean_quotient(LeanKernel *k, const LeanDecl *d) {
    unsigned i = d->ordinal;
    if (i >= 4 || (k->quot_seen & (1u << i)) || d->name != k->quot[i] ||
        width(k, d->params) != (i == 2 ? 2u : 1u))
        return lean_fail(k, LEAN_REFUSE, "quotient metadata");
    if (!k->quot_seen) {
        if (!equality_installed(k)) return lean_fail(k, LEAN_REFUSE, "quotient requires Eq");
        LeanTerm u_name = lean_name(k, "u"), v_name = lean_name(k, "v");
        LeanTerm u = LEAN_NODE(k, L_PARAM, u_name), v = LEAN_NODE(k, L_PARAM, v_name);
        for (unsigned j = 0; j < 4; ++j) {
            LeanDecl q = {.kind=LD_QUOT, .name=k->quot[j], .ordinal=j,
                .params=j == 2 ? LEAN_TUPLE(k, u_name, v_name) : LEAN_TUPLE(k, u_name),
                .type=quotient_type(k, j, u, v)};
            lean_begin(k, q.params);
            if (!lean_formation(k, q.type, NULL, NULL) || !lean_install(k, &q)) return false;
        }
    }
    LeanTerm u = LEAN_NODE(k, L_PARAM, part(k, d->params, 0));
    LeanTerm v = i == 2 ? LEAN_NODE(k, L_PARAM, part(k, d->params, 1)) : 0;
    if (d->type != quotient_type(k, i, u, v))
        return lean_fail(k, LEAN_REFUSE, "quotient signature");
    k->quot_seen |= (uint8_t)(1u << i);
    return true;
}

static bool axiom_allowed(LeanKernel *k, const LeanDecl *d) {
    if (k->policy == CETTA_LEAN_PROFILE_SEALED) return false;
    LeanTerm a = local_name(k, 0), b = local_name(k, 1), x = local_name(k, 2), y = local_name(k, 3);
    if (d->name == lean_name(k, "propext")) {
        const LeanDecl *iff = lean_find(k, lean_name(k, "Iff"));
        if (!iff || iff->kind != LD_FAMILY || !equality_installed(k) || d->params != k->nil ||
            iff->type != relation(k, k->prop) || width(k, iff->ctors) != 1) return false;
        LeanTerm iff_ab = app2(k, mono(k, iff->name), a, b);
        const LeanDecl *intro = lean_find(k, part(k, iff->ctors, 0));
        if (!intro || intro->type != forall(k, a, k->prop, forall(k, b, k->prop,
            arrow(k, arrow(k, a, b), arrow(k, arrow(k, b, a), iff_ab))))) return false;
        LeanTerm eq = at_level(k, k->eq, succ(k, k->zero));
        return d->type == forall(k, a, k->prop, forall(k, b, k->prop,
                          arrow(k, iff_ab, app3(k, eq, k->prop, a, b))));
    }
    bool choice = d->name == lean_name(k, "Classical.choice");
    if (!choice && d->name != lean_name(k, "Quot.sound"))
        return k->policy == CETTA_LEAN_PROFILE_OPEN;
    if (width(k, d->params) != 1) return false;
    LeanTerm u = LEAN_NODE(k, L_PARAM, part(k, d->params, 0));
    if (choice) {
        const LeanDecl *ne = lean_find(k, lean_name(k, "Nonempty"));
        if (!ne || ne->kind != LD_FAMILY || width(k, ne->params) != 1 || width(k, ne->ctors) != 1)
            return false;
        const LeanDecl *intro = lean_find(k, part(k, ne->ctors, 0));
        LeanTerm w = LEAN_NODE(k, L_PARAM, part(k, ne->params, 0));
        if (!intro || ne->type != arrow(k, sort(k, w), k->prop) ||
            intro->type != forall(k, a, sort(k, w), arrow(k, a, app(k, at_level(k, ne->name, w), a))))
            return false;
        return d->type == forall(k, a, sort(k, u), arrow(k, app(k, at_level(k, ne->name, u), a), a));
    }
    if (!k->quot_seen) return false;
    LeanTerm quot = app2(k, at_level(k, k->quot[0], u), a, b);
    LeanTerm mk = app2(k, at_level(k, k->quot[1], u), a, b);
    LeanTerm eq = app3(k, at_level(k, k->eq, u), quot, app(k, mk, x), app(k, mk, y));
    return d->type == forall(k, a, sort(k, u), forall(k, b, relation(k, a),
        forall(k, x, a, forall(k, y, a, arrow(k, app2(k, b, x, y), eq)))));
}

static bool admit_value(LeanKernel *k, LeanDecl *d) {
    if (lean_find(k, d->name)) return lean_fail(k, LEAN_REFUSE, "duplicate declaration");
    for (unsigned i = 0; i < 4; ++i)
        if (d->name == k->quot[i]) return lean_fail(k, LEAN_REFUSE, "reserved quotient name");
    if (d->kind == LD_AXIOM && !axiom_allowed(k, d))
        return lean_fail(k, LEAN_REFUSE, "axiom policy or statement");
    LeanTerm level;
    LeanProof formation;
    if (!lean_formation(k, d->type, &level, &formation))
        return lean_fail(k, LEAN_DECLINE, "type formation");
    if (d->kind == LD_THM && !lean_level_eq(k, level, k->zero))
        return lean_fail(k, LEAN_REFUSE, "theorem outside Prop");
    k->graph.formation = formation;
    if (d->kind != LD_AXIOM) {
        if (!lean_closed(k, d->value)) return false;
        LeanProof proof = lean_check(k, k->nil, d->value, d->type);
        if (!proof) return lean_fail(k, LEAN_DECLINE, "value typing");
        if (!lean_justify(k, proof, k->nil, d->value, d->type))
            return lean_fail(k, LEAN_FAULT, "proof conclusion");
        k->graph.witness = proof;
    }
    if (!lean_install(k, d)) return false;
    if (d->kind == LD_DEF) lean_recognize_arithmetic(k, &k->decls[k->count-1]);
    return k->status == LEAN_ACCEPT;
}

void lean_restore(LeanKernel *k, size_t count, uint8_t quot_seen) {
    while (k->count > count) free(k->decls[--k->count].rules);
    k->quot_seen = quot_seen;
    /* A later retry can declare the same name with another body.
     * Only the structural substitution and level caches are persistent. */
    free(k->head_cache.slots);
    k->head_cache = (TcTermMemo){0};
    lean_begin(k, k->nil);
}

bool lean_admit(LeanKernel *k, LeanBlock *block) {
    if (k->status || !block || !block->decls || !block->size) return false;
    size_t before = k->count;
    uint8_t quot = k->quot_seen;
    LeanDecl *d = block->decls;
    lean_begin(k, d->params);
    bool ok = d->kind == LD_FAMILY ? lean_inductive(k, block) :
              d->kind == LD_QUOT ? lean_quotient(k, d) : admit_value(k, d);
    if (ok && !k->status) return true;
    /* No part of a failed block is visible to an observer of the prefix. */
    lean_restore(k, before, quot);
    return false;
}
