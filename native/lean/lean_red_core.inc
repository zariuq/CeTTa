/* Single-source weak-head reduction engine for CeTTa's native Lean 4 kernel.
 *
 * Included twice with compile-time specialization (zero indirect calls,
 * zero runtime mode branches):
 *   1. native/lean/lean_eval.c (evidence mode: De Bruijn L_SCOPE contexts,
 *      returns LeanProof steps checked by lean_evidence.c / exported to MM0).
 *   2. native/lean/lean_place.c via lean_place_whnf.inc (verdict-only mode:
 *      LeanPlaceCtx frames + epoch-stamped 2-way caches, returns LeanTerm
 *      with zero LeanStep allocations).
 *
 * Both instantiations share the exact same reduction rules, iterative heap
 * worklist (head_closure), edition-policy gates (reveals_theorems,
 * evaluates_proof_major, record_elimination, has_byte_arrays), and
 * attempt-truncation cache discipline. All pure term-level reduction
 * primitives live in lean_reduce.c. */

/* Earlier strings expand through ofList. With byte literals the data
 * projection computes directly, even on a structure without eta. */
static RED_STEP RED_FN(data_head)(RED_CTX ctx, LeanTerm term, LeanTerm *force) {
    LeanKernel *k = ctx.k;
    RED_STEP p = RED_DEMAND_HEAD(ctx, term, force);
    LeanTerm literal = RED_TERM(k, p);
    if (!RED_OK(p) || k->version->has_byte_arrays || tag(k, literal) != L_STRING) return p;
    RED_STEP q = RED_UNFOLD_LITERAL(ctx, literal);
    if (!RED_OK(q)) return 0;
    RED_STEP head = RED_DEMAND_HEAD(ctx, RED_TERM(k, q), force);
    return RED_OK(head) ? RED_TRANS(ctx, p, RED_TRANS(ctx, q, head)) : 0;
}

/* A case split can use succ without forcing the predecessor. An arithmetic
 * operand can need the entire number. Keep the two demands separate so a
 * weak-head cache hit never forces a unary computation. */
static RED_STEP RED_FN(operand)(RED_CTX ctx, LeanTerm t, LeanTerm *force) {
    LeanKernel *k = ctx.k;
    RED_STEP p = RED_DEMAND_HEAD(ctx, t, force);
    LeanTerm v = RED_TERM(k, p);
    if (!RED_OK(p) || tag(k, v) != L_APP || first(k, v) != mono(k, k->nat_succ)) return p;
    RED_STEP value = RED_OBSERVED_NAT(ctx, v);
    return RED_OK(value) ? RED_TRANS(ctx, p, value) : p;
}

static RED_STEP RED_FN(numeric_call)(RED_CTX ctx, LeanTerm a, LeanTerm *force,
                                     const LeanDecl *d, uint32_t n) {
    LeanKernel *k = ctx.k;
    if (!d || !lean_natural_operation(k, d, n)) return 0;
    RED_STEP y = n == 2 ? RED_FN(operand)(ctx, second(k, a), force) : 0;
    if (n == 2 && !RED_OK(y)) return 0;
    LeanTerm right = RED_TERM(k, y);
    if (n == 1 || (tag(k, right) == L_NAT && first(k, right) != small(k, 0)) ||
        (lean_zero_numeral(k, right) && (d->name == k->byte_get || lean_right_unit_zero(d->arithmetic)))) {
        RED_STEP x = RED_FN(operand)(ctx, lean_arg(k, a, n - 1u), force);
        if (!RED_OK(x)) return 0;
        RED_STEP p = RED_COMPUTE_NAT(ctx, a, x, y, n);
        if (RED_OK(p) || k->status) return p;
    }
    return d->arithmetic == ADD ? RED_OFFSET(ctx, a, y) : 0;
}

static bool RED_FN(can_unfold)(RED_CTX ctx, LeanTerm term, bool unfold, LeanTerm *force,
                               const LeanDecl *d, uint32_t n) {
    LeanKernel *k = ctx.k;
    if (!unfold) return false;
    /* A neutral last argument cannot choose a branch, so keep the
     * potentially expensive first argument suspended. */
    if (d && d->arithmetic == BEQ && n == 2) {
        RED_STEP p = RED_DEMAND_HEAD(ctx, second(k, term), force);
        if (!RED_OK(p) || RED_IS_VAR_NODE(ctx, RED_TERM(k, p))) return false;
    }
    /* A successor already exposes a constructor. Compact a literal
     * predecessor, but do not evaluate a suspended one to find a head. */
    if (d && d->name == k->nat_succ && d->kind == LD_CTOR && n == 1)
        return tag(k, second(k, term)) == L_NAT || second(k, term) == mono(k, k->nat_zero);
    return d && d->kind == LD_DEF;
}

/* A historical proof can itself be the argument of an elimination.
 * Read the checked value at the requested universes and arguments and
 * justify the change by proof irrelevance at the instantiated proposition. */
static RED_STEP RED_FN(reveal)(RED_CTX ctx, RED_STEP p) {
    LeanKernel *k = ctx.k;
    RED_STEP path = p;
    while (RED_OK(path) && !k->status) {
        LeanTerm x = RED_TERM(k, path);
        const LeanDecl *d = lean_root_decl(k, x);
        if (!d || d->kind != LD_THM) break;
        if (d->hidden) k->hidden = true;
        if (!lean_tick(k)) return 0;
        LeanTerm body = lean_theorem_body(k, x);
        if (!body) return 0;
        RED_STEP proof = RED_PROOF_EQ(ctx, x, body);
        if (!RED_OK(proof)) return 0;
        RED_STEP reduced = RED_WHNF(ctx, body);
        if (!RED_OK(reduced)) return 0;
        path = RED_TRANS(ctx, path, RED_TRANS(ctx, proof, reduced));
    }
    return path != p ? path : 0;
}

static RED_STEP RED_FN(indexed_proof)(RED_CTX ctx, LeanTerm call,
                                      const LeanDecl *rec, LeanTerm levels) {
    LeanKernel *k = ctx.k;
    if (!rec->indices || rec->rule_count != 1 || !rec->rules[0].fields ||
        rec->rules[0].fields > rec->indices || !lean_recursor_computes(k, rec) ||
        !lean_eliminates_proof(k, rec, levels))
        return 0;
    LeanTerm major = second(k, call);
    LeanTerm type = RED_INFER_WHNF(ctx, major);
    if (!type) return 0;
    LeanTerm candidate = lean_indexed_proof_candidate(k, rec, type);
    return candidate ? RED_PROOF_EQ(ctx, major, candidate) : 0;
}

static RED_STEP RED_FN(proof_form)(RED_CTX ctx, LeanTerm call,
                                   const LeanDecl *d, LeanTerm levels) {
    LeanKernel *k = ctx.k;
    if (d->kind == LD_REC) {
        RED_STEP p = RED_FN(indexed_proof)(ctx, call, d, levels);
        if (RED_OK(p) || k->status) return p;
    }
    if (!k->version->reveals_theorems) return 0;
    if (d->kind != LD_QUOT && !k->version->evaluates_proof_major) return 0;
    RED_STEP mv = RED_WHNF(ctx, second(k, call));
    return RED_OK(mv) ? RED_FN(reveal)(ctx, mv) : 0;
}

/* Projection observes its receiver independently of the recursor major
 * policy. Historical theorem projections can reduce. */
static RED_STEP RED_FN(field_head)(RED_CTX ctx, LeanTerm term, LeanTerm *force) {
    LeanKernel *k = ctx.k;
    RED_STEP p = RED_FN(data_head)(ctx, term, force);
    if (!RED_OK(p) || !k->version->reveals_theorems) return p;
    RED_STEP q = RED_FN(reveal)(ctx, p);
    return RED_OK(q) ? q : p;
}

static RED_STEP RED_FN(recursor)(RED_CTX ctx, LeanTerm a, LeanTerm op,
                                 const LeanDecl *d, uint32_t n, LeanTerm *force) {
    LeanKernel *k = ctx.k;
    bool quot = d->kind == LD_QUOT;
    if (!quot && !lean_recursor_computes(k, d)) return 0;
    if (d->hidden) k->hidden = true;
    LeanTerm major = second(k, a);
    uint32_t count = 0;
    LeanTerm head = lean_spine(k, major, &count);
    const LeanDecl *decl = tag(k, head) == L_CONST ? lean_find(k, first(k, head)) : NULL;
    LeanTerm levels = second(k, op);
    bool proof_given = !quot && !k->version->evaluates_proof_major &&
                       lean_eliminates_proof(k, d, levels);
    RED_STEP p = (decl && decl->kind == LD_CTOR) ? RED_REFL(ctx, major) :
                 proof_given ? 0 : RED_FN(data_head)(ctx, major, force);
    if (!RED_OK(p) && !proof_given) return 0;
    RED_STEP q = RED_OK(p) ? RED_RECURSOR_APPLY(ctx, quot, d, levels, a, n, p) : 0;
    if (RED_OK(q)) return q;
    if (quot) {
        RED_STEP cls = RED_FN(proof_form)(ctx, a, d, levels);
        return RED_OK(cls) ? RED_RECURSOR_APPLY(ctx, true, d, levels, a, n, cls) : 0;
    }
    if (d->singleton && d->rule_count == 1 && !d->rules[0].fields) {
        LeanTerm ctor = lean_singleton_ctor(k, d, levels, a, n);
        if (!ctor) return 0;
        RED_STEP eq = RED_PROOF_EQ(ctx, major, ctor);
        return RED_OK(eq) ? RED_RECURSOR_APPLY(ctx, false, d, levels, a, n, eq) : 0;
    }
    if (lean_record_elimination(k, d, levels)) {
        RED_STEP eta = RED_STRUCT_ETA(ctx, major);
        if (RED_OK(eta)) return RED_RECURSOR_APPLY(ctx, false, d, levels, a, n, eta);
    }
    RED_STEP pf = RED_FN(proof_form)(ctx, a, d, levels);
    return RED_OK(pf) ? RED_RECURSOR_APPLY(ctx, false, d, levels, a, n, pf) : 0;
}

static RED_STEP RED_FN(head_step)(RED_CTX ctx, LeanTerm a, bool unfold, LeanTerm *force,
                                  bool forcing, bool delayed, const LeanEndpoint *view) {
    LeanKernel *k = ctx.k;
    RED_STEP fvar_step = 0;
    if (RED_TRY_FVAR(ctx, a, &fvar_step)) return fvar_step;
    LeanTerm x = first(k, a), y = second(k, a);
    switch (view ? (view->arity ? L_APP : view->op) : tag(k, a)) {
    case L_VAR:
        return RED_LOOKUP_VAR(ctx, a);
    case L_LET:
        return RED_ZETA(ctx, a);
    case L_CONST: {
        if (!unfold) return 0;
        const LeanDecl *d = view ? view->decl : lean_find(k, x);
        if (!d || d->kind != LD_DEF) return 0;
        return RED_DELTA(ctx, a);
    }
    case L_PROJ: {
        LeanTerm obj = third(k, a);
        if (delayed && RED_PROJ_DELAYED_OK(ctx, obj, unfold)) {
            RED_STEP path = RED_DELAYED(ctx, a, forcing);
            if (RED_OK(path) || k->status) return path;
        }
        RED_STEP p = RED_FN(field_head)(ctx, obj, force);
        if (!RED_OK(p)) return 0;
        LeanTerm ov = RED_TERM(k, p);
        if (k->version->has_byte_arrays && (tag(k, ov) == L_STRING || tag(k, ov) == L_BYTES)) {
            RED_STEP lit = RED_PROJ_LITERAL(ctx, a, p);
            if (RED_OK(lit) || k->status) return lit;
            return ov != obj ? RED_PROJ_CONG(ctx, a, p) : 0;
        }
        return RED_PROJ_FIELD(ctx, a, p);
    }
    case L_APP: {
        if (tag(k, x) == L_LAM) {
            if (delayed && unfold && forcing) {
                RED_STEP path = RED_DELAYED(ctx, a, forcing);
                if (RED_OK(path) || k->status) return path;
            }
            return RED_BETA(ctx, a);
        }
        uint32_t n = view ? view->arity : 0;
        LeanTerm h = view ? view->head : lean_spine(k, a, &n);
        LeanTag op = view ? view->op : tag(k, h);
        if (op == L_CONST) {
            const LeanDecl *d = view ? view->decl : lean_find(k, first(k, h));
            uint32_t arity = lean_eliminator_arity(d);
            if (n && n == arity) {
                unsigned need = 0;
                if (delayed && forcing && !k->checking_equations && tag(k, y) == L_PROJ &&
                    !RED_WHNF_CACHED(ctx, y) &&
                    lean_strict_recursor(k, d, h, n, &need) && need == n) {
                    RED_STEP p = RED_DELAYED(ctx, a, true);
                    if (RED_OK(p) || k->status) return p;
                }
                return RED_FN(recursor)(ctx, a, h, d, n, force);
            }
            if (arity && n > arity)
                return RED_UNDER_APP(ctx, a, unfold, force, forcing, n, arity);
            if (RED_FN(can_unfold)(ctx, a, unfold, force, d, n)) {
                if (delayed && d && d->kind == LD_DEF && !d->arithmetic && !d->lookup.arity &&
                    (forcing || lean_field_application(k, d, n))) {
                    RED_STEP path = RED_DELAYED(ctx, a, forcing);
                    if (RED_OK(path) || k->status) return path;
                }
                RED_STEP p = RED_FN(numeric_call)(ctx, a, force, d, n);
                if (RED_OK(p) || k->status || (force && *force)) return p;
                return d->kind == LD_DEF ? RED_DELTA(ctx, a) : 0;
            }
            return 0;
        }
        if (delayed && unfold && forcing && !RED_IS_VAR_NODE(ctx, h)) {
            RED_STEP path = RED_DELAYED(ctx, a, forcing);
            if (RED_OK(path) || k->status) return path;
        }
        if (op == L_LAM) return n > 1 ? RED_BETA(ctx, a) : 0;
        return RED_UNDER_APP(ctx, a, unfold, force, forcing, n, 0);
    }
    default:
        return 0;
    }
}

/* Repeat head steps iteratively on a local-first heap worklist so deep
 * chains of successors, projections, or arithmetic operands never overflow
 * the C stack in either mode. A 4-entry stack-local ring remembers recently
 * completed sub-demands so progress is guaranteed even when a limited
 * attempt prevents storing a truncated result into a longer-lived cache. */
static RED_STEP RED_FN(head_closure)(RED_CTX ctx, LeanTerm x) {
    LeanKernel *k = ctx.k;
    typedef struct { LeanTerm source, term; RED_STEP prefix; uint64_t trunc0; } Request;
    RED_RECENT recent = {{0}, {0}, 0};
    ctx.recent = &recent;
    Request local[32], *parents = local;
    size_t size = 0, cap = 32;
    Request goal = {x, x, 0, k->attempt_truncations};
    RED_STEP result_id = 0;
    while (!k->status && RED_ALIVE(ctx)) {
        LeanTerm need = 0;
        RED_STEP p = RED_HEAD_STEP_FORCING(ctx, goal.term, &need);
        if (k->status || !RED_ALIVE(ctx)) break;
        if (need) {
            if (RED_CLOSED_DEMAND_SHORTCUT(ctx, need)) {
                RED_STEP sub = RED_WHNF(ctx, need);
                if (!RED_OK(sub)) break;
                unsigned slot = recent.next++ & 3u;
                recent.src[slot] = need;
                recent.val[slot] = sub;
                continue;
            }
            if (size == cap) {
                size_t ncap = cap * 2u;
                Request *np = parents == local
                    ? malloc(ncap * sizeof(*np))
                    : realloc(parents, ncap * sizeof(*np));
                if (!np) { lean_fail(k, LEAN_RESOURCE, "reduction stack"); break; }
                if (parents == local) memcpy(np, local, size * sizeof(*np));
                parents = np;
                cap = ncap;
            }
            parents[size++] = goal;
            goal = (Request){need, need, 0, k->attempt_truncations};
            continue;
        }
        if (RED_OK(p)) {
            if (RED_TERM(k, p) == goal.term) break;
            goal.prefix = RED_OK(goal.prefix) ? RED_TRANS(ctx, goal.prefix, p) : p;
            if (!RED_OK(goal.prefix)) break;
            goal.term = RED_TERM(k, goal.prefix);
            if (!RED_IS_WHNF_TERMINAL(ctx, goal.term)) {
                RED_STEP tail = RED_WHNF_TAIL_GET(ctx, goal.term);
                if (!RED_OK(tail)) continue;
                goal.prefix = RED_TRANS(ctx, goal.prefix, tail);
            }
        } else if (!RED_OK(goal.prefix)) {
            goal.prefix = RED_REFL(ctx, goal.term);
        }
        if (!RED_OK(goal.prefix)) break;

        if (!size) { result_id = goal.prefix; break; }
        unsigned slot = recent.next++ & 3u;
        recent.src[slot] = goal.source;
        recent.val[slot] = goal.prefix;
        if ((!k->attempts || k->attempt_truncations == goal.trunc0) &&
            !RED_WHNF_CACHE_PUT(ctx, goal.source, goal.prefix))
            break;
        goal = parents[--size];
    }
    if (parents != local) free(parents);
    return result_id;
}
