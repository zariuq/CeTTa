/* Typed replay of the native checker's optional proof steps.
 * The decoder has access to the named declaration and its prefix.
 * Memo entries are usable only at the requested terms and scope. */
#include "lean_trace_replay.h"
#include "lean_fast.h"

#include <stdlib.h>
#include <string.h>

enum { REPLAY_MAX_DEPTH = 4096, REPLAY_MAX_SPINE = 256 };

typedef struct {
    LeanKernel    *k;
    const uint8_t *data;
    size_t         len, pos;
    uint32_t       depth;
    LeanProof     *slots;
    uint32_t       nslots;
    uint32_t       slot_cap;
} ReplayCur;

static bool rc_push_slot(ReplayCur *rc, LeanProof p) {
    if (rc->nslots == rc->slot_cap) {
        if (rc->slot_cap > UINT32_MAX / 2u)
            return lean_fail(rc->k, LEAN_RESOURCE, "proof slots");
        uint32_t ncap = rc->slot_cap ? rc->slot_cap * 2u : 256u;
        LeanProof *ns = realloc(rc->slots, (size_t)ncap * sizeof(*ns));
        if (!ns) return lean_fail(rc->k, LEAN_RESOURCE, "proof slots");
        rc->slots = ns;
        rc->slot_cap = ncap;
    }
    rc->slots[rc->nslots++] = p;
    return true;
}

static inline bool rc_u8(ReplayCur *rc, uint8_t *out) {
    if (rc->pos >= rc->len) return false;
    *out = rc->data[rc->pos++];
    return true;
}

static inline bool rc_uleb(ReplayCur *rc, uint32_t *out) {
    uint32_t v = 0, shift = 0;
    for (;;) {
        uint8_t b;
        if (!rc_u8(rc, &b)) return false;
        if (shift == 28u && b > 15u) return false;
        if (shift && b == 0) return false;
        v |= (uint32_t)(b & 0x7fu) << shift;
        if (!(b & 0x80u)) { *out = v; return true; }
        shift += 7u;
    }
}

static LeanProof replay_reduce(ReplayCur *rc, LeanTerm g, LeanTerm cur);
static LeanProof replay_conv(ReplayCur *rc, LeanTerm g, LeanTerm a, LeanTerm b);
static LeanProof replay_type(ReplayCur *rc, LeanTerm g, LeanTerm term);
static LeanProof replay_check(ReplayCur *rc, LeanTerm g, LeanTerm term, LeanTerm expected);

static LeanProof replay_ext(LeanKernel *k, LeanProof path, LeanProof step) {
    if (!step) return 0;
    return path ? lean_trans(k, path, step) : step;
}

static LeanProof replay_meet(LeanKernel *k, LeanProof l, LeanProof core, LeanProof r) {
    if (!core) return 0;
    LeanProof eq = l ? lean_trans(k, l, core) : core;
    if (!eq) return 0;
    return r ? lean_trans(k, eq, lean_symm(k, r)) : eq;
}

static LeanTerm replay_singleton_ctor(LeanKernel *k, LeanTerm call) {
    uint32_t n;
    LeanTerm h = lean_spine(k, call, &n);
    if (tag(k, h) != L_CONST) return 0;
    const LeanDecl *d = lean_find(k, first(k, h));
    if (!d || d->kind != LD_REC || n < d->num_params || !d->singleton || d->rule_count != 1 || d->rules[0].fields)
        return 0;
    const LeanDecl *ctor = lean_find(k, d->rules[0].constructor);
    if (!ctor) return 0;
    LeanTerm actuals = second(k, h);
    uint32_t size = width(k, actuals), count = width(k, ctor->params);
    if (size < count) return 0;
    LeanTerm local[8] = {0}, *ls = count <= 8 ? local : malloc(count * sizeof(*ls));
    if (!ls) { lean_fail(k, LEAN_RESOURCE, "constructor levels"); return 0; }
    for (uint32_t j = 0; j < count; ++j) ls[j] = part(k, actuals, size - count + j);
    LeanTerm c = constant(k, ctor->name, count ? lean_vector(k, ls, count) : k->nil);
    if (ls != local) free(ls);
    for (uint32_t j = n; c && j > n - d->num_params; --j)
        c = app(k, c, lean_arg(k, call, j - 1u));
    return c;
}

static LeanTerm replay_indexed_ctor(LeanKernel *k, LeanTerm call, LeanTerm major_type) {
    uint32_t cn;
    LeanTerm ch = lean_spine(k, call, &cn);
    if (tag(k, ch) != L_CONST) return 0;
    const LeanDecl *rec = lean_find(k, first(k, ch));
    if (!rec || rec->kind != LD_REC || !rec->indices || rec->rule_count != 1 ||
        !rec->rules[0].fields || rec->rules[0].fields > rec->indices) return 0;
    const LeanDecl *ctor = lean_find(k, rec->rules[0].constructor);
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != rec->family ||
        ctor->fields != rec->rules[0].fields) return 0;
    LeanTerm type = major_type, image = ctor->type;
    while (tag(k, image) == L_PI) image = body_of(k, image);
    uint32_t n, m;
    LeanTerm head = lean_spine(k, type, &n), target = lean_spine(k, image, &m);
    if (tag(k, head) != L_CONST || first(k, head) != rec->family ||
        tag(k, target) != L_CONST || first(k, target) != rec->family || m != n ||
        n < rec->indices || n - rec->indices != ctor->num_params ||
        width(k, second(k, head)) != width(k, ctor->params)) return 0;
    uint32_t count = ctor->num_params + ctor->fields;
    LeanTerm local[8] = {0}, *xs = count <= 8 ? local : calloc(count, sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "constructor arguments"); return 0; }
    for (uint32_t j = 0; j < rec->indices; ++j) {
        LeanTerm index = second(k, image);
        if (tag(k, index) == L_VAR) {
            uint32_t i = index_of(k, first(k, index));
            if (i < ctor->fields) xs[count - 1u - i] = second(k, type);
        }
        type = first(k, type);
        image = first(k, image);
    }
    lean_arguments(k, type, xs, ctor->num_params);
    LeanTerm cand = 0;
    for (uint32_t j = ctor->num_params; j < count; ++j) if (!xs[j]) goto done;
    cand = lean_apply(k, constant(k, ctor->name, second(k, head)), xs, count);
done:
    if (xs != local) free(xs);
    return cand;
}

static LeanProof replay_reduce(ReplayCur *rc, LeanTerm g, LeanTerm cur) {
    LeanKernel *k = rc->k;
    if (rc->depth >= REPLAY_MAX_DEPTH) {
        lean_fail(k, LEAN_RESOURCE, "proof nesting");
        return 0;
    }
    ++rc->depth;

    LeanProof path = 0;
    for (;;) {
        uint8_t op;
        if (!rc_u8(rc, &op) || !lean_tick(k)) { path = 0; break; }
        if (op == FTR_END) {
            if (!path) path = lean_refl(k, g, cur);
            break;
        }

        LeanProof step = 0;
        switch (op) {
        case FTR_BETA:   step = lean_mk_beta(k, g, cur); break;
        case FTR_ZETA:   step = lean_mk_zeta(k, g, cur); break;
        case FTR_LOOKUP: step = lean_mk_lookup(k, g, cur); break;
        case FTR_DELTA:  step = lean_mk_delta(k, g, cur); break;
        case FTR_LITERAL:
            step = lean_mk_computation(k, LE_LITERAL, g, cur, 0, 0);
            break;
        case FTR_HEAD_APP: {
            uint32_t pending;
            if (!rc_uleb(rc, &pending) || !pending || pending > REPLAY_MAX_SPINE) break;
            LeanTerm spine[REPLAY_MAX_SPINE];
            LeanTerm head = cur;
            bool valid = true;
            for (uint32_t j = pending; j > 0; --j) {
                if (tag(k, head) != L_APP) { valid = false; break; }
                spine[j - 1u] = head;
                head = first(k, head);
            }
            if (!valid) break;
            LeanProof hp = replay_reduce(rc, g, head);
            if (!hp || !(lean_step(k, hp)->directions & LE_FORWARD)) break;
            for (uint32_t j = 0; hp && j < pending; ++j) {
                LeanTerm x = second(k, spine[j]);
                LeanProof rx = lean_refl(k, g, x);
                hp = rx ? lean_mk_app_eq(k, g, spine[j], app(k, result(k, hp), x), hp, rx) : 0;
            }
            step = hp;
            break;
        }
        case FTR_FIELD: {
            uint8_t has_enc;
            if (tag(k, cur) != L_PROJ || !rc_u8(rc, &has_enc) || has_enc > 1) break;
            LeanProof sub = replay_reduce(rc, g, third(k, cur));
            if (!sub || !(lean_step(k, sub)->directions & LE_FORWARD)) break;
            LeanProof enc = 0;
            if (has_enc) {
                LeanTerm fr = 0, to = 0;
                if (!lean_encoding_check(k, result(k, sub), &fr, &to)) break;
                enc = replay_conv(rc, k->nil, fr, to);
                if (!enc) break;
            }
            step = lean_mk_computation(k, LE_FIELD, g, cur, sub, enc);
            break;
        }
        case FTR_IOTA: {
            if (tag(k, cur) != L_APP) break;
            LeanProof sub = replay_reduce(rc, g, second(k, cur));
            if (!sub || !(lean_step(k, sub)->directions & LE_FORWARD)) break;
            step = lean_mk_computation(k, LE_IOTA, g, cur, sub, 0);
            break;
        }
        case FTR_QUOT: {
            if (tag(k, cur) != L_APP) break;
            LeanProof sub = replay_reduce(rc, g, second(k, cur));
            if (!sub || !(lean_step(k, sub)->directions & LE_FORWARD)) break;
            step = lean_mk_computation(k, LE_QUOT, g, cur, sub, 0);
            break;
        }
        case FTR_COMPUTE: {
            uint8_t arity;
            if (!rc_u8(rc, &arity) || (arity != 1 && arity != 2) || tag(k, cur) != L_APP) break;
            LeanProof xp = 0, yp = 0;
            if (arity == 1) {
                xp = replay_reduce(rc, g, second(k, cur));
                if (!xp) break;
            } else {
                if (tag(k, first(k, cur)) != L_APP) break;
                xp = replay_reduce(rc, g, second(k, first(k, cur)));
                yp = xp ? replay_reduce(rc, g, second(k, cur)) : 0;
                if (!yp) break;
            }
            step = lean_mk_computation(k, LE_COMPUTE, g, cur, xp, yp);
            break;
        }
        case FTR_OFFSET: {
            if (tag(k, cur) != L_APP) break;
            LeanProof yp = replay_reduce(rc, g, second(k, cur));
            if (!yp || !(lean_step(k, yp)->directions & LE_FORWARD)) break;
            step = lean_mk_computation(k, LE_OFFSET, g, cur, yp, 0);
            break;
        }
        case FTR_REVEAL: {
            LeanTerm body = lean_theorem_body(k, cur);
            if (!body) break;
            step = replay_conv(rc, g, cur, body);
            break;
        }
        case FTR_STRUCT: {
            LeanProof ty = replay_type(rc, g, cur);
            if (!ty) break;
            step = lean_mk_computation(k, LE_STRUCT, g, cur, ty, 0);
            break;
        }
        case FTR_K_IOTA: {
            uint8_t mode;
            if (tag(k, cur) != L_APP || !rc_u8(rc, &mode) || mode > 1) break;
            LeanTerm cand = 0;
            if (mode == 0) {
                cand = replay_singleton_ctor(k, cur);
            } else {
                LeanProof mty = replay_type(rc, g, second(k, cur));
                if (mty) cand = replay_indexed_ctor(k, cur, result(k, mty));
            }
            if (!cand) break;
            LeanProof eq = replay_conv(rc, g, second(k, cur), cand);
            if (!eq || !(lean_step(k, eq)->directions & LE_FORWARD)) break;
            step = lean_mk_computation(k, LE_IOTA, g, cur, eq, 0);
            break;
        }
        case FTR_PROJ_STEP: {
            if (tag(k, cur) != L_PROJ) break;
            LeanProof sub = replay_reduce(rc, g, third(k, cur));
            if (!sub || !(lean_step(k, sub)->directions & LE_FORWARD)) break;
            LeanTerm nxt = LEAN_NODE(k, L_PROJ, first(k, cur), second(k, cur), result(k, sub));
            step = lean_mk_proj_eq(k, g, cur, nxt, sub);
            break;
        }
        case FTR_OBSERVE: {
            uint8_t kind;
            if (!rc_u8(rc, &kind)) break;
            LeanTerm tgt = 0;
            if (kind == 1) tgt = mono(k, k->yes);
            else if (kind == 2) tgt = mono(k, k->no);
            else if (kind == 0) {
                uint32_t dlen;
                if (!rc_uleb(rc, &dlen) || dlen == 0 || rc->pos + dlen > rc->len) break;
                const char *s = (const char *)(rc->data + rc->pos);
                rc->pos += dlen;
                bool digits_ok = true;
                for (uint32_t j = 0; j < dlen; ++j)
                    if (s[j] < '0' || s[j] > '9') { digits_ok = false; break; }
                if (digits_ok) {
                    LeanTerm num = tc_number(k->terms, s, dlen);
                    if (num) tgt = LEAN_NODE(k, L_NAT, num);
                }
            }
            if (tgt) step = lean_observation(k, g, cur, tgt);
            break;
        }
        case FTR_ETA: {
            LeanProof ty = replay_type(rc, g, cur);
            const LeanStep *st = ty ? lean_step(k, ty) : NULL;
            if (!st || st->why > LT_LITERAL || st->a != cur || tag(k, st->b) != L_PI) break;
            LeanTerm rhs = lam(k, domain(k, st->b), app(k, lift(k, cur, 1), var(k, 0)));
            step = lean_issue(k, (LeanStep){LE_ETA, 0, g, cur, rhs, {ty}});
            break;
        }
        case FTR_MEMO_DEF: {
            LeanProof p = replay_reduce(rc, g, cur);
            if (p && (lean_step(k, p)->directions & LE_FORWARD) && rc_push_slot(rc, p))
                step = p;
            break;
        }
        case FTR_MEMO_DEF_CLOSED: {
            LeanProof p = replay_reduce(rc, k->nil, cur);
            if (p && (lean_step(k, p)->directions & LE_FORWARD) && rc_push_slot(rc, p))
                step = (g == k->nil) ? p : lean_mk_weaken(k, g, p, true);
            break;
        }
        case FTR_MEMO_REF: {
            uint32_t sid = 0;
            if (!rc_uleb(rc, &sid) || sid >= rc->nslots) break;
            LeanProof p = rc->slots[sid];
            const LeanStep *s = lean_step(k, p);
            if (!s || s->why <= LT_LITERAL || !(s->directions & LE_FORWARD) || s->a != cur) {
                break;
            }
            if (s->context == g) step = p;
            else if (s->context == k->nil && g != k->nil) step = lean_mk_weaken(k, g, p, true);
            break;
        }
        default:
            break;
        }
        if (!step || !(lean_step(k, step)->directions & LE_FORWARD)) {
            path = 0; break;
        }
        path = replay_ext(k, path, step);
        if (!path) break;
        cur = result(k, path);
    }

    --rc->depth;
    return path;
}

static LeanProof replay_conv(ReplayCur *rc, LeanTerm g, LeanTerm a, LeanTerm b) {
    LeanKernel *k = rc->k;
    if (rc->depth >= REPLAY_MAX_DEPTH) {
        lean_fail(k, LEAN_RESOURCE, "proof nesting");
        return 0;
    }
    ++rc->depth;

    LeanProof lpath = 0, rpath = 0, out = 0;
    for (;;) {
        uint8_t op;
        if (!rc_u8(rc, &op) || !lean_tick(k)) break;

        if (op == FTO_L_REDUCE) {
            LeanProof lp = replay_reduce(rc, g, a);
            if (!lp) break;
            lpath = replay_ext(k, lpath, lp);
            if (!lpath) break;
            a = result(k, lpath);
            continue;
        }
        if (op == FTO_R_REDUCE) {
            LeanProof rp = replay_reduce(rc, g, b);
            if (!rp) break;
            rpath = replay_ext(k, rpath, rp);
            if (!rpath) break;
            b = result(k, rpath);
            continue;
        }

        LeanProof core = 0;
        switch (op) {
        case FTO_REFL:
            core = (a == b) ? lean_refl(k, g, a) : 0;
            break;
        case FTO_SORT:
            core = (a == b) ? lean_refl(k, g, a) : lean_mk_sort_eq(k, g, a, b);
            break;
        case FTO_CONST:
            core = (a == b) ? lean_refl(k, g, a) : lean_mk_const_eq(k, g, a, b);
            break;
        case FTO_SYMM: {
            LeanProof rev = replay_conv(rc, g, b, a);
            core = rev ? lean_symm(k, rev) : 0;
            break;
        }
        case FTO_APP: {
            if (tag(k, a) != L_APP || tag(k, b) != L_APP) break;
            LeanProof f = replay_conv(rc, g, first(k, a), first(k, b));
            LeanProof x = f ? replay_conv(rc, g, second(k, a), second(k, b)) : 0;
            core = x ? lean_mk_app_eq(k, g, a, b, f, x) : 0;
            break;
        }
        case FTO_APP_N: {
            uint32_t n;
            if (!rc_uleb(rc, &n) || !n || n > REPLAY_MAX_SPINE) break;
            LeanTerm sa[REPLAY_MAX_SPINE], sb[REPLAY_MAX_SPINE];
            LeanTerm ha = a, hb = b;
            bool valid = true;
            for (uint32_t j = n; j > 0; --j) {
                if (tag(k, ha) != L_APP || tag(k, hb) != L_APP) { valid = false; break; }
                sa[j - 1u] = ha;
                sb[j - 1u] = hb;
                ha = first(k, ha);
                hb = first(k, hb);
            }
            if (!valid) break;
            LeanProof p = replay_conv(rc, g, ha, hb);
            for (uint32_t j = 0; p && j < n; ++j) {
                LeanProof q = replay_conv(rc, g, second(k, sa[j]), second(k, sb[j]));
                p = q ? lean_mk_app_eq(k, g, sa[j], sb[j], p, q) : 0;
            }
            core = p;
            break;
        }
        case FTO_PI:
        case FTO_LAM: {
            LeanTag want = (op == FTO_PI) ? L_PI : L_LAM;
            if (tag(k, a) != want || tag(k, b) != want) break;
            LeanProof d = replay_conv(rc, g, domain(k, a), domain(k, b));
            LeanProof bd = d ? replay_conv(rc, extend(k, g, domain(k, a)), body_of(k, a), body_of(k, b)) : 0;
            core = bd ? lean_mk_binder_eq(k, op == FTO_PI ? LE_PI : LE_LAM, g, a, b, d, bd) : 0;
            break;
        }
        case FTO_PROJ: {
            if (tag(k, a) != L_PROJ || tag(k, b) != L_PROJ ||
                first(k, a) != first(k, b) || second(k, a) != second(k, b)) break;
            LeanProof obj = replay_conv(rc, g, third(k, a), third(k, b));
            core = obj ? lean_mk_proj_eq(k, g, a, b, obj) : 0;
            break;
        }
        case FTO_IRREL: {
            LeanProof pa = replay_type(rc, g, a);
            LeanProof pb = pa ? replay_type(rc, g, b) : 0;
            LeanProof eq = pb ? replay_conv(rc, g, result(k, pa), result(k, pb)) : 0;
            LeanProof pr = eq ? replay_type(rc, g, result(k, pa)) : 0;
            if (pr && result(k, pr) == k->prop)
                core = lean_mk_irrel(k, g, a, b, pa, pb, eq, pr);
            break;
        }
        case FTO_UNIQUE: {
            LeanProof pa = replay_type(rc, g, a);
            LeanTerm ty = pa ? result(k, pa) : 0;
            LeanProof pb = ty ? replay_check(rc, g, b, ty) : 0;
            if (!pb) break;
            bool closed = tc_locally_closed(k->terms, ty) == TC_DECIDED_ADMITTED;
            LeanTerm base = closed ? k->nil : g;
            LeanTerm ctx = extend(k, extend(k, base, ty), lift(k, ty, 1));
            LeanProof same = ctx ? replay_conv(rc, ctx, var(k, 1), var(k, 0)) : 0;
            if (same) core = lean_issue(k, (LeanStep){LE_UNIQUE, 0, g, a, b, {pa, pb, same}});
            break;
        }
        case FTO_COMPUTE:
            core = lean_observation(k, g, a, b);
            break;
        case FTO_MEMO_DEF: {
            LeanProof p = replay_conv(rc, g, a, b);
            if (p && rc_push_slot(rc, p)) core = p;
            break;
        }
        case FTO_MEMO_DEF_CLOSED: {
            LeanProof p = replay_conv(rc, k->nil, a, b);
            if (p && rc_push_slot(rc, p))
                core = (g == k->nil) ? p : lean_mk_weaken(k, g, p, true);
            break;
        }
        case FTO_MEMO_REF: {
            uint32_t sid = 0;
            if (!rc_uleb(rc, &sid) || sid >= rc->nslots) {
                break;
            }
            LeanProof p = rc->slots[sid];
            const LeanStep *s = lean_step(k, p);
            if (!s || s->why <= LT_LITERAL || s->a != a || s->b != b) {
                break;
            }
            if (s->context == g) core = p;
            else if (s->context == k->nil && g != k->nil) core = lean_mk_weaken(k, g, p, true);
            break;
        }
        default:
            break;
        }
        out = core ? replay_meet(k, lpath, core, rpath) : 0;
        break;
    }

    --rc->depth;
    return out;
}

static LeanProof replay_check(ReplayCur *rc, LeanTerm g, LeanTerm term, LeanTerm expected) {
    LeanKernel *k = rc->k;
    if (rc->depth >= REPLAY_MAX_DEPTH) {
        lean_fail(k, LEAN_RESOURCE, "proof nesting");
        return 0;
    }
    uint8_t op;
    if (!rc_u8(rc, &op) || !lean_tick(k)) return 0;

    ++rc->depth;
    LeanProof out = 0;
    if (op == FTC_EXACT) {
        LeanProof p = replay_type(rc, g, term);
        if (p && result(k, p) == expected) out = p;
    } else if (op == FTC_CONV) {
        uint8_t has_formed;
        if (rc_u8(rc, &has_formed) && has_formed <= 1) {
            LeanProof p = replay_type(rc, g, term);
            LeanProof eq = p ? replay_conv(rc, g, result(k, p), expected) : 0;
            LeanProof f = (eq && has_formed) ? replay_type(rc, g, expected) : 0;
            if (eq && (!has_formed || f))
                out = lean_mk_conv(k, p, eq, f);
        }
    }
    --rc->depth;
    return out;
}

static LeanProof replay_type(ReplayCur *rc, LeanTerm g, LeanTerm term) {
    LeanKernel *k = rc->k;
    if (rc->depth >= REPLAY_MAX_DEPTH) {
        lean_fail(k, LEAN_RESOURCE, "proof nesting");
        return 0;
    }
    uint8_t op;
    if (!rc_u8(rc, &op) || !lean_tick(k)) return 0;

    ++rc->depth;
    LeanProof out = 0;

    switch (op) {
    case FTT_VAR:   out = lean_mk_var(k, g, term); break;
    case FTT_SORT:  out = lean_mk_sort(k, g, term); break;
    case FTT_CONST: out = lean_mk_const(k, g, term); break;
    case FTT_LIT:   out = lean_mk_literal(k, g, term); break;
    case FTT_APP: {
        uint32_t n;
        if (!rc_uleb(rc, &n) || !n || n > LEAN_SPINE) break;
        LeanTerm args[LEAN_SPINE];
        LeanTerm fn = term;
        bool valid = true;
        for (uint32_t j = n; j > 0; --j) {
            if (tag(k, fn) != L_APP) { valid = false; break; }
            args[j - 1u] = second(k, fn);
            fn = first(k, fn);
        }
        if (!valid) break;
        LeanProof ids[LEAN_SPINE + 1];
        ids[0] = replay_type(rc, g, fn);
        if (!ids[0]) break;
        LeanTerm type = result(k, ids[0]);
        for (uint32_t j = 0; j < n; ++j) {
            if (tag(k, type) != L_PI) { valid = false; break; }
            LeanTerm exp = tc_binder_instantiate(k->binder, domain(k, type), args, j);
            if (!exp) { valid = false; break; }
            ids[j + 1u] = replay_check(rc, g, args[j], exp);
            if (!ids[j + 1u]) { valid = false; break; }
            type = body_of(k, type);
        }
        if (!valid) break;
        LeanTerm res = tc_binder_instantiate(k->binder, type, args, n);
        out = res ? lean_application(k, g, term, res, ids, n + 1u) : 0;
        break;
    }
    case FTT_LAM: {
        if (tag(k, term) != L_LAM) break;
        LeanProof dom = replay_type(rc, g, domain(k, term));
        LeanProof body = dom ? replay_type(rc, extend(k, g, domain(k, term)), body_of(k, term)) : 0;
        out = body ? lean_mk_lam(k, g, term, dom, body) : 0;
        break;
    }
    case FTT_PI: {
        if (tag(k, term) != L_PI) break;
        LeanProof dom = replay_type(rc, g, domain(k, term));
        LeanProof body = dom ? replay_type(rc, extend(k, g, domain(k, term)), body_of(k, term)) : 0;
        out = body ? lean_mk_pi(k, g, term, dom, body) : 0;
        break;
    }
    case FTT_LET: {
        if (tag(k, term) != L_LET) break;
        LeanProof dom = replay_type(rc, g, first(k, term));
        LeanProof val = dom ? replay_check(rc, g, second(k, term), first(k, term)) : 0;
        LeanProof body = val ? replay_type(rc, define_local(k, g, first(k, term), second(k, term)),
                                           body_of(k, term)) : 0;
        out = body ? lean_mk_let(k, g, term, dom, val, body) : 0;
        break;
    }
    case FTT_PROJ: {
        uint8_t flags;
        if (tag(k, term) != L_PROJ || !rc_u8(rc, &flags) || (flags & ~3u)) break;
        LeanProof p = replay_type(rc, g, third(k, term));
        LeanProof q = p ? replay_type(rc, g, result(k, p)) : 0;
        if (!q || tag(k, result(k, q)) != L_SORT) break;
        bool proof = lean_gives_proofs_only(k, first(k, result(k, q)));
        uint32_t dep = UINT32_MAX;
        LeanTerm fty = lean_field_type(k, third(k, term), result(k, p), first(k, term),
                                       index_of(k, second(k, term)), proof ? &dep : NULL);
        if (!fty) break;
        LeanProof r = 0, t = 0;
        if (flags & 1u) {
            r = replay_check(rc, g, fty, k->prop);
            if (!r) break;
        }
        if (flags & 2u) {
            if (dep == UINT32_MAX) break;
            t = replay_type(rc, g, projection(k, first(k, term), dep, third(k, term)));
            if (!t) break;
        }
        out = lean_issue(k, (LeanStep){LT_PROJ, 0, g, term, fty, {p, q, r, t}});
        break;
    }
    case FTT_CONV_RED: {
        LeanProof p = replay_type(rc, g, term);
        LeanProof eq = p ? replay_reduce(rc, g, result(k, p)) : 0;
        out = eq ? lean_mk_conv(k, p, eq, 0) : 0;
        break;
    }
    case FTT_CONV_PROP: {
        LeanProof p = replay_type(rc, g, term);
        LeanProof eq = p ? lean_mk_sort_eq(k, g, result(k, p), k->prop) : 0;
        out = eq ? lean_mk_conv(k, p, eq, 0) : 0;
        break;
    }
    case FTT_MEMO_DEF: {
        LeanProof p = replay_type(rc, g, term);
        if (p && rc_push_slot(rc, p)) out = p;
        break;
    }
    case FTT_MEMO_DEF_CLOSED: {
        LeanProof p = replay_type(rc, k->nil, term);
        if (p && rc_push_slot(rc, p))
            out = (g == k->nil) ? p : lean_mk_weaken(k, g, p, false);
        break;
    }
    case FTT_MEMO_REF: {
        uint32_t sid;
        if (!rc_uleb(rc, &sid) || sid >= rc->nslots) break;
        LeanProof p = rc->slots[sid];
        const LeanStep *s = lean_step(k, p);
        if (!s || s->why > LT_LITERAL || s->a != term) {
            break;
        }
        if (s->context == g) out = p;
        else if (s->context == k->nil && g != k->nil) out = lean_mk_weaken(k, g, p, false);
        break;
    }
    default:
        break;
    }

    --rc->depth;
    return out;
}

/* The requested endpoints come from the declaration. No prefix of a
 * successful trace and no bytes after it constitute a second proof. */
static LeanProof read_proof(LeanKernel *k, LeanTerm term, LeanTerm expected, const uint8_t *trace,
                            size_t size, LeanTerm *level, uint64_t *steps) {
    if (!trace || !size || !term || k->status) return 0;
    size_t before = k->graph.size, inputs = k->graph.input_count;
    ReplayCur rc = {.k=k, .data=trace, .len=size};
    LeanProof p = expected ? replay_check(&rc, k->nil, term, expected) : replay_type(&rc, k->nil, term);
    free(rc.slots);
    const LeanStep *s = p ? lean_step(k, p) : NULL;
    if (s && s->why <= LT_LITERAL && s->context == k->nil && s->a == term &&
        (expected ? s->b == expected : tag(k, s->b) == L_SORT) && rc.pos == size && !k->status) {
        LeanTerm type = s->b;
        LeanEvidence ev = lean_evidence(k, p);
        if (lean_replay(k, &ev, k->nil, term, type)) {
            if (level) *level = first(k, type);
            if (steps) *steps += k->graph.size - before;
            return p;
        }
    }
    k->graph.size = before;
    k->graph.input_count = inputs;
    free(k->graph.head.slots);
    k->graph.head = (TcTermMemo){0};
    return 0;
}

LeanProof lean_trace_type(LeanKernel *k, LeanTerm term, const uint8_t *trace, size_t size,
                          LeanTerm *level, uint64_t *steps) {
    return read_proof(k, term, 0, trace, size, level, steps);
}

LeanProof lean_trace_check(LeanKernel *k, LeanTerm term, LeanTerm expected, const uint8_t *trace,
                           size_t size, uint64_t *steps) {
    return expected ? read_proof(k, term, expected, trace, size, NULL, steps) : 0;
}
