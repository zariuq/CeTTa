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

/* A search answers with a proof, and the proof says what it proves. What
 * is admitted rests on that, so the answer to another question is none. */
LeanTerm lean_level_of(LeanKernel *k, LeanTerm g, LeanTerm type, LeanProof *proof) {
    LeanProof p = lean_expose(k, lean_infer(k, g, type), L_SORT);
    LeanTerm sort = result(k, p);
    if (!p || tag(k, sort) != L_SORT || !lean_justify(k, p, g, type, sort)) return 0;
    if (proof) *proof = p;
    return first(k, sort);
}

bool lean_has_type(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm type) {
    return lean_justify(k, lean_check(k, g, a, type), g, a, type);
}

bool lean_agree(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    return b && lean_converted(k, lean_compare(k, g, a, b), g, a) == b;
}

/* The weak head normal form, which has a type whenever the term has one. */
LeanTerm lean_value(LeanKernel *k, LeanTerm g, LeanTerm a) {
    LeanProof p = lean_whnf(k, g, a);
    return p && (lean_step(k, p)->directions & LE_FORWARD) ? lean_converted(k, p, g, a) : 0;
}

bool lean_formation(LeanKernel *k, LeanTerm e, LeanTerm *level, LeanProof *proof) {
    LeanTerm u = lean_closed(k, e) ? lean_level_of(k, k->nil, e, proof) : 0;
    if (level) *level = u;
    return u && k->status == LEAN_ACCEPT;
}

/* Only the quotient package declares these four. */
bool lean_quotient_name(const LeanKernel *k, LeanTerm name) {
    for (unsigned i = 0; i < 4; ++i)
        if (name == k->quot[i]) return true;
    return false;
}

static LeanTerm at_level(LeanKernel *k, LeanTerm name, LeanTerm u) {
    return constant(k, name, LEAN_TUPLE(k, u));
}

/* Equality elimination and the quotient need precisely the reflexivity
 * constructor. Its name and the parameter/index split are immaterial.
 * The block checker has already checked ownership and the recursor. */
bool lean_equality_installed(LeanKernel *k) {
    const LeanDecl *eq = lean_find(k, k->eq);
    if (!eq || eq->kind != LD_FAMILY || width(k, eq->params) != 1 ||
        width(k, eq->ctors) != 1) return false;
    const LeanDecl *ctor = lean_find(k, part(k, eq->ctors, 0));
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != k->eq || !width(k, ctor->params))
        return false;
    LeanTerm u = LEAN_NODE(k, L_PARAM, part(k, eq->params, 0));
    LeanTerm v = LEAN_NODE(k, L_PARAM, part(k, ctor->params, 0));
    LeanTerm a = local_name(k, 0), x = local_name(k, 1);
    LeanTerm equal = at_level(k, k->eq, v);
    return eq->type == forall(k, a, sort(k, u), arrow(k, a, arrow(k, a, k->prop))) &&
           ctor->type == forall(k, a, sort(k, v), forall(k, x, a, app3(k, equal, a, x, x)));
}

static LeanTerm relation(LeanKernel *k, LeanTerm a) {
    return arrow(k, a, arrow(k, a, k->prop));
}

/* The universe of a quotient of a type in universe u. */
static LeanTerm quotient_level(LeanKernel *k, LeanTerm u) {
    return k->version->quotient_is_data ? LEAN_NODE(k, L_MAX, succ(k, k->zero), u) : u;
}

static LeanTerm quotient_type(LeanKernel *k, unsigned i, LeanTerm u, LeanTerm v) {
    LeanTerm a = local_name(k, 0), r = local_name(k, 1), b = local_name(k, 2);
    LeanTerm f = local_name(k, 3), x = local_name(k, 4), y = local_name(k, 5);
    LeanTerm quot = app2(k, at_level(k, k->quot[0], u), a, r);
    LeanTerm rest;
    switch (i) {
    case 0:
        rest = sort(k, quotient_level(k, u));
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

static LeanDecl canonical_quotient(LeanKernel *k, unsigned i) {
    LeanTerm un = lean_name(k, "u"), vn = lean_name(k, "v");
    LeanTerm u = LEAN_NODE(k, L_PARAM, un), v = LEAN_NODE(k, L_PARAM, vn);
    return (LeanDecl){.kind=LD_QUOT, .name=k->quot[i], .ordinal=i,
        .params=i == 2 ? LEAN_TUPLE(k, un, vn) : LEAN_TUPLE(k, un),
        .type=quotient_type(k, i, u, v)};
}

/* The quotient records describe constants generated by the kernel,
 * including the names of their universe parameters. */
bool lean_quotient_record(LeanKernel *k, const LeanDecl *d) {
    unsigned i = d->ordinal;
    if (i >= 4 || (k->quot_seen & (1u << i)) || d->name != k->quot[i])
        return lean_fail(k, LEAN_REFUSE, "quotient metadata");
    LeanDecl canonical = canonical_quotient(k, i);
    return (d->params == canonical.params && d->type == canonical.type && !k->status) ||
           lean_fail(k, LEAN_REFUSE, "quotient signature");
}

static bool install_quotient(LeanKernel *k, const LeanDecl *d) {
    if (d->ordinal) return lean_fail(k, LEAN_REFUSE, "missing Quot declaration");
    if (!lean_quotient_record(k, d)) return false;
    if (!lean_equality_installed(k)) return lean_fail(k, LEAN_REFUSE, "quotient requires Eq");
    for (unsigned i = 0; i < 4; ++i) {
        LeanDecl q = canonical_quotient(k, i);
        lean_begin(k, q.params);
        if (!lean_formation(k, q.type, NULL, NULL) || !lean_install(k, &q)) return false;
    }
    k->quot_seen = 1;
    return true;
}

/* The standard axiom policy requires the precise Prelude declarations
 * for Iff and Nonempty, including their named introduction forms. */
static const LeanDecl *standard_intro(LeanKernel *k, const LeanDecl *family,
                                      unsigned levels, unsigned parameters, unsigned fields) {
    if (!family || family->kind != LD_FAMILY || width(k, family->params) != levels ||
        family->num_params != parameters || family->indices || family->nested ||
        family->recursive || family->reflexive || width(k, family->members) != 1 ||
        part(k, family->members, 0) != family->name || width(k, family->ctors) != 1 ||
        part(k, family->ctors, 0) != lean_suffix(k, family->name, "intro")) return NULL;
    const LeanDecl *intro = lean_find(k, part(k, family->ctors, 0));
    return intro && intro->kind == LD_CTOR && intro->family == family->name &&
           intro->params == family->params && !intro->ordinal &&
           intro->num_params == parameters && intro->fields == fields ? intro : NULL;
}

static bool axiom_allowed(LeanKernel *k, const LeanDecl *d) {
    if (k->policy == CETTA_LEAN_PROFILE_SEALED) return false;
    LeanTerm a = local_name(k, 0), b = local_name(k, 1), x = local_name(k, 2), y = local_name(k, 3);
    if (d->name == lean_name(k, "propext")) {
        const LeanDecl *iff = lean_find(k, lean_name(k, "Iff"));
        const LeanDecl *intro = standard_intro(k, iff, 0, 2, 2);
        if (!intro || !lean_equality_installed(k) || d->params != k->nil ||
            iff->type != relation(k, k->prop)) return false;
        LeanTerm iff_ab = app2(k, mono(k, iff->name), a, b);
        if (intro->type != forall(k, a, k->prop, forall(k, b, k->prop,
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
        const LeanDecl *intro = standard_intro(k, ne, 1, 1, 1);
        if (!intro) return false;
        LeanTerm w = LEAN_NODE(k, L_PARAM, part(k, ne->params, 0));
        if (ne->type != arrow(k, sort(k, w), k->prop) ||
            intro->type != forall(k, a, sort(k, w), arrow(k, a, app(k, at_level(k, ne->name, w), a))))
            return false;
        return d->type == forall(k, a, sort(k, u), arrow(k, app(k, at_level(k, ne->name, u), a), a));
    }
    if (!k->quot_seen) return false;
    LeanTerm quot = app2(k, at_level(k, k->quot[0], u), a, b);
    LeanTerm mk = app2(k, at_level(k, k->quot[1], u), a, b);
    LeanTerm eq = app3(k, at_level(k, k->eq, quotient_level(k, u)), quot, app(k, mk, x), app(k, mk, y));
    return d->type == forall(k, a, sort(k, u), forall(k, b, relation(k, a),
        forall(k, x, a, forall(k, y, a, arrow(k, app2(k, b, x, y), eq)))));
}

static bool admit_value(LeanKernel *k, LeanDecl *d) {
    if (lean_find(k, d->name)) return lean_fail(k, LEAN_REFUSE, "duplicate declaration");
    if (lean_quotient_name(k, d->name)) return lean_fail(k, LEAN_REFUSE, "reserved quotient name");
    /* An axiom outside the policy is no mistake in the document. */
    if (d->kind == LD_AXIOM && !axiom_allowed(k, d))
        return lean_fail(k, LEAN_DECLINE, "axiom policy or statement");
    LeanTerm level;
    LeanProof formation;
    if (!lean_formation(k, d->type, &level, &formation))
        return lean_diagnose(k, d->type, 0);
    if (d->kind == LD_THM && !lean_level_eq(k, level, k->zero))
        return lean_fail(k, LEAN_REFUSE, "theorem outside Prop");
    k->graph.formation = formation;
    if (d->kind != LD_AXIOM) {
        if (!lean_closed(k, d->value)) return false;
        LeanProof proof = lean_check(k, k->nil, d->value, d->type);
        if (!proof) return lean_diagnose(k, d->value, d->type);
        if (!lean_justify(k, proof, k->nil, d->value, d->type))
            return lean_fail(k, LEAN_FAULT, "proof conclusion");
        k->graph.witness = proof;
    }
    if (!lean_install(k, d)) return false;
    if (d->kind == LD_DEF) {
        LeanDecl *installed = &k->decls[k->count-1];
        lean_recognize_arithmetic(k, installed);
        lean_recognize_lookup(k, installed);
    }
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

static bool admit(LeanKernel *k, LeanBlock *block) {
    LeanDecl *d = block->decls;
    lean_begin(k, d->params);
    bool ok = d->kind == LD_FAMILY ? lean_inductive(k, block) :
              d->kind == LD_QUOT ? install_quotient(k, d) : admit_value(k, d);
    return ok && !k->status;
}

/* The block has failed, and a theorem hid a proof on the way. Suppose that
 * every such proof has constructor form, which allows all that unfolding
 * the theorems could. What is refused even so is wrong, and otherwise
 * nothing is known. Within a document the block then stays for the time
 * being, to learn whether anything after it is wrong. */
static bool settle(LeanKernel *k, LeanBlock *block, size_t before, uint8_t quot) {
    enum { WORK = 1 << 24 };
    LeanVerdict verdict = k->status;
    const char *reason = k->reason;
    LeanTerm conflict = k->conflict;
    uint64_t rest = k->remaining > WORK ? k->remaining - WORK : 0;
    k->remaining -= rest;
    k->status = LEAN_ACCEPT;
    k->reason = NULL;
    k->conflict = 0;
    k->proof_forms = LEAN_EVERY_FORM;
    bool possible = admit(k, block), wrong = !possible && k->status == LEAN_REFUSE;
    k->proof_forms = LEAN_NO_FORM;
    k->remaining += rest;
    if (possible && k->document) {
        if (!k->doubt) k->doubt = reason;
        return true;
    }
    lean_restore(k, before, quot);
    k->status = wrong ? LEAN_REFUSE : LEAN_DECLINE;
    if (!wrong || verdict != LEAN_DECLINE) {
        k->reason = reason;
        k->conflict = conflict;
    }
    return false;
}

bool lean_admit(LeanKernel *k, LeanBlock *block) {
    if (k->status || !block || !block->decls || !block->size) return false;
    size_t before = k->count;
    uint8_t quot = k->quot_seen;
    for (;;) {
        k->held_by_proof = false;
        bool ok = admit(k, block);
        bool again = !ok && k->held_by_proof && k->proof_forms == LEAN_NO_FORM &&
                     (k->status == LEAN_REFUSE || k->status == LEAN_DECLINE);
        k->proof_forms = again ? LEAN_DETERMINED_FORM : LEAN_NO_FORM;
        if (ok) return true;
        /* No part of a failed block is visible to an observer of the prefix. */
        lean_restore(k, before, quot);
        if (!again) break;
        k->status = LEAN_ACCEPT;
        k->reason = NULL;
        k->conflict = 0;
    }
    return k->held_by_proof && (k->status == LEAN_REFUSE || k->status == LEAN_DECLINE) &&
        settle(k, block, before, quot);
}
