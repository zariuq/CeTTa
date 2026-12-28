/* Independent Two-Decoder Trace Replay Auditor
 *
 * Security boundary:
 * 1. Producer side: FastKernel (lean_fast_parse.c + lean_fast_check.c) decodes
 *    the NDJSON export independently into 16-byte FastExpr slabs and emits
 *    elementary proof traces (FTT/FTC/FTO/FTR) per declaration.
 * 2. Verifier side: stock native/lean/lean_input.c decodes the EXACT SAME
 *    NDJSON export independently into stock TcTerms + stock LeanKernel.
 *    ZERO shared ASTs, ZERO shared tables, ZERO fast decoder on the verifier side!
 * 3. Elementary Replayer: calls ONLY stock elementary proof constructors
 *    (lean_mk_*, lean_refl, lean_symm, lean_trans, lean_application, lean_issue,
 *    lean_observation). ZERO calls to lean_infer, lean_check, lean_whnf,
 *    lean_compare, lean_head_step, lean_conversion, or any search/cache!
 * 4. Every replayed declaration proof is independently verified by stock
 *    lean_replay() before stock lean_install() advances the prefix. */
#define _GNU_SOURCE
#include "lean_fast.h"
#include "lean_kernel.h"
#include "lean_history.h"
#include "symbol.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Forward declaration of our replay hook replacing lean_admit inside stock lean_input.c */
static bool stock_replay_admit(LeanKernel *k, LeanBlock *block);

/* Compile stock native/lean/lean_input.c UNCHANGED, intercepting ONLY lean_admit! */
#define lean_admit stock_replay_admit
#include "native/lean/lean_input.c"
#undef lean_admit

/* =========================================================================
 * 1. Trace Archive (per-declaration trace bytes produced by FastKernel)
 * ========================================================================= */

typedef struct {
    uint8_t  kind;
    uint32_t decl_index;
    uint8_t *ty_data;
    size_t   ty_len;
    uint8_t *val_data;
    size_t   val_len;
} TraceRecord;

typedef struct {
    TraceRecord *items;
    size_t       count;
    size_t       cap;
    size_t       cursor;
    uint64_t     total_bytes;
    uint64_t     replayed_decls;
    uint64_t     replayed_steps;
    uint64_t     replay_ok;
    uint64_t     replay_fail;
    bool         oom;
    bool         save_only;
    FILE        *stream_fp;   /* when non-NULL: stream directly to/from disk (O(1) RAM!) */
    TraceRecord  stream_rec;
} TraceArchive;

static void archive_free(TraceArchive *a) {
    if (a->items) {
        for (size_t i = 0; i < a->count; ++i) {
            free(a->items[i].ty_data);
            free(a->items[i].val_data);
        }
        free(a->items);
    }
    free(a->stream_rec.ty_data);
    free(a->stream_rec.val_data);
    if (a->stream_fp) fclose(a->stream_fp);
    *a = (TraceArchive){0};
}

static bool archive_push(TraceArchive *a, uint8_t kind, uint32_t decl_idx,
                         const uint8_t *ty, size_t ty_len,
                         const uint8_t *val, size_t val_len) {
    if (a->oom) return false;
    if (a->count == a->cap) {
        size_t ncap = a->cap ? a->cap * 2u : 1024u;
        TraceRecord *ni = realloc(a->items, ncap * sizeof(*ni));
        if (!ni) { a->oom = true; return false; }
        a->items = ni; a->cap = ncap;
    }
    uint8_t *tc = ty_len ? malloc(ty_len) : NULL;
    uint8_t *vc = val_len ? malloc(val_len) : NULL;
    if ((ty_len && !tc) || (val_len && !vc)) {
        free(tc); free(vc); a->oom = true; return false;
    }
    if (ty_len) memcpy(tc, ty, ty_len);
    if (val_len) memcpy(vc, val, val_len);
    a->items[a->count++] = (TraceRecord){kind, decl_idx, tc, ty_len, vc, val_len};
    a->total_bytes += ty_len + val_len;
    return true;
}

static bool audit_record_cb(void *ctx, size_t decl_index, const FastDecl *d,
                            const uint8_t *ty, size_t ty_len,
                            const uint8_t *val, size_t val_len) {
    TraceArchive *a = ctx;
    if (a->stream_fp) {
        uint64_t meta[4] = {(uint64_t)d->kind, (uint64_t)decl_index, (uint64_t)ty_len, (uint64_t)val_len};
        if (fwrite(meta, sizeof(uint64_t), 4, a->stream_fp) != 4 ||
            (ty_len && fwrite(ty, 1, ty_len, a->stream_fp) != ty_len) ||
            (val_len && fwrite(val, 1, val_len, a->stream_fp) != val_len)) {
            a->oom = true;
            return false;
        }
        ++a->count;
        a->total_bytes += ty_len + val_len;
        return true;
    }
    return archive_push(a, (uint8_t)d->kind, (uint32_t)decl_index, ty, ty_len, val, val_len);
}

/* =========================================================================
 * 2. Search-Free Elementary Replayer (ZERO search, ZERO cache, stock lean_mk_*)
 * ========================================================================= */

enum { REPLAY_MAX_DEPTH = 4096, REPLAY_MAX_SPINE = 256 };
static bool g_run_neg_tests = false;

typedef struct {
    LeanKernel    *k;
    const uint8_t *data;
    size_t         len, pos;
    uint32_t       depth;
    uint64_t       steps;
    LeanProof     *slots;
    uint32_t       nslots;
    uint32_t       slot_cap;
} ReplayCur;

static bool rc_push_slot(ReplayCur *rc, LeanProof p) {
    if (rc->nslots == rc->slot_cap) {
        uint32_t ncap = rc->slot_cap ? rc->slot_cap * 2u : 256u;
        LeanProof *ns = realloc(rc->slots, (size_t)ncap * sizeof(*ns));
        if (!ns) return false;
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
        if (shift >= 32u) return false;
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
    if (!d || d->kind != LD_REC || !d->singleton || d->rule_count != 1 || d->rules[0].fields)
        return 0;
    const LeanDecl *ctor = lean_find(k, d->rules[0].constructor);
    if (!ctor) return 0;
    LeanTerm actuals = second(k, h);
    uint32_t size = width(k, actuals), count = width(k, ctor->params);
    if (size < count) return 0;
    LeanTerm local[8] = {0}, *ls = count <= 8 ? local : malloc(count * sizeof(*ls));
    if (count > 8 && !ls) return 0;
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
    if (!xs) return 0;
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
    if (rc->depth >= REPLAY_MAX_DEPTH) return 0;
    ++rc->depth;

    LeanProof path = 0;
    for (;;) {
        uint8_t op;
        if (!rc_u8(rc, &op) || !lean_tick(k)) { path = 0; break; }
        if (op == FTR_END) {
            if (!path) path = lean_refl(k, g, cur);
            break;
        }
        ++rc->steps;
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
                if (!g_run_neg_tests)
                    fprintf(stderr, "  [MEMO_MISMATCH red] sid=%u/%u s_a=%u cur=%u ctx=(%u vs %u)\n",
                            sid, rc->nslots, s ? s->a : 0, cur, s ? s->context : 0, g);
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
            if (!g_run_neg_tests)
                fprintf(stderr, "  [FAIL red] op=%u pos=%zu/%zu cur_tag=%u step=%u\n", op, rc->pos, rc->len, tag(k, cur), step);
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
    if (rc->depth >= REPLAY_MAX_DEPTH) return 0;
    ++rc->depth;

    LeanProof lpath = 0, rpath = 0, out = 0;
    for (;;) {
        uint8_t op;
        if (!rc_u8(rc, &op) || !lean_tick(k)) break;
        ++rc->steps;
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
                if (!g_run_neg_tests) fprintf(stderr, "  [MEMO_OOB conv] sid=%u nslots=%u\n", sid, rc->nslots);
                break;
            }
            LeanProof p = rc->slots[sid];
            const LeanStep *s = lean_step(k, p);
            if (!s || s->why <= LT_LITERAL || s->a != a || s->b != b) {
                if (!g_run_neg_tests)
                    fprintf(stderr, "  [MEMO_MISMATCH conv] sid=%u/%u why=%d s=(%u,%u) want=(%u,%u) ctx=(%u vs %u)\n",
                            sid, rc->nslots, s ? (int)s->why : -1, s ? s->a : 0, s ? s->b : 0, a, b, s ? s->context : 0, g);
                break;
            }
            if (s->context == g) core = p;
            else if (s->context == k->nil && g != k->nil) core = lean_mk_weaken(k, g, p, true);
            else if (!g_run_neg_tests)
                fprintf(stderr, "  [MEMO_CTX conv] sid=%u ctx=%u want=%u\n", sid, s->context, g);
            break;
        }
        default:
            break;
        }
        out = core ? replay_meet(k, lpath, core, rpath) : 0;
        break;
    }

    if (!out && !g_run_neg_tests) {
        fprintf(stderr, "  [FAIL conv] pos=%zu/%zu last=%u a_tag=%u b_tag=%u bytes:",
                rc->pos, rc->len, rc->pos ? rc->data[rc->pos - 1u] : 0u, tag(k, a), tag(k, b));
        size_t s = rc->pos > 12 ? rc->pos - 12 : 0;
        for (size_t i = s; i < rc->pos && i < rc->len; ++i) fprintf(stderr, " %02x", rc->data[i]);
        fprintf(stderr, "\n");
    }
    --rc->depth;
    return out;
}

static LeanProof replay_check(ReplayCur *rc, LeanTerm g, LeanTerm term, LeanTerm expected) {
    LeanKernel *k = rc->k;
    if (rc->depth >= REPLAY_MAX_DEPTH) return 0;
    uint8_t op;
    if (!rc_u8(rc, &op) || !lean_tick(k)) return 0;
    ++rc->steps;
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
    if (!out && !g_run_neg_tests)
        fprintf(stderr, "  [FAIL check] op=%u pos=%zu/%zu a_tag=%u exp_tag=%u\n", op, rc->pos, rc->len, tag(k, term), tag(k, expected));
    --rc->depth;
    return out;
}

static LeanProof replay_type(ReplayCur *rc, LeanTerm g, LeanTerm term) {
    LeanKernel *k = rc->k;
    if (rc->depth >= REPLAY_MAX_DEPTH) return 0;
    uint8_t op;
    if (!rc_u8(rc, &op) || !lean_tick(k)) return 0;
    ++rc->steps;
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
            if (!g_run_neg_tests)
                fprintf(stderr, "  [MEMO_MISMATCH type] sid=%u/%u s_a=%u term=%u ctx=(%u vs %u)\n",
                        sid, rc->nslots, s ? s->a : 0, term, s ? s->context : 0, g);
            break;
        }
        if (s->context == g) out = p;
        else if (s->context == k->nil && g != k->nil) out = lean_mk_weaken(k, g, p, false);
        break;
    }
    default:
        break;
    }

    if (!out && !g_run_neg_tests)
        fprintf(stderr, "  [FAIL type] op=%u pos=%zu/%zu term_tag=%u\n", op, rc->pos, rc->len, tag(k, term));
    --rc->depth;
    return out;
}

static bool replay_verify_type(LeanKernel *k, LeanTerm term,
                               const uint8_t *trace, size_t trace_len,
                               LeanTerm *out_sort_lvl, uint64_t *steps_io) {
    if (!trace || !trace_len || !term || k->status) return false;
    size_t saved_size = k->graph.size, saved_inputs = k->graph.input_count;
    ReplayCur rc = {.k = k, .data = trace, .len = trace_len, .pos = 0};
    LeanProof p = replay_type(&rc, k->nil, term);
    const LeanStep *s = p ? lean_step(k, p) : NULL;
    bool ok = p && s && s->why <= LT_LITERAL && s->context == k->nil &&
              s->a == term && tag(k, s->b) == L_SORT && rc.pos == rc.len && !k->status;
    if (ok) {
        LeanEvidence ev = lean_evidence(k, p);
        ok = lean_replay(k, &ev, k->nil, term, s->b);
    }
    free(rc.slots);
    if (ok && out_sort_lvl) *out_sort_lvl = first(k, s->b);
    if (ok && steps_io) *steps_io += k->graph.size - saved_size;
    if (!ok) {
        if (!g_run_neg_tests)
            fprintf(stderr, "  [DIAG type] p=%u pos=%zu/%zu status=%d s_b=%u(tag=%u)\n",
                    p, rc.pos, rc.len, k->status, s ? s->b : 0, s ? tag(k, s->b) : 0);
        k->graph.size = saved_size;
        k->graph.input_count = saved_inputs;
        free(k->graph.head.slots);
        k->graph.head = (TcTermMemo){0};
    }
    return ok;
}

static bool replay_verify_check(LeanKernel *k, LeanTerm term, LeanTerm expected,
                                const uint8_t *trace, size_t trace_len,
                                uint64_t *steps_io) {
    if (!trace || !trace_len || !term || !expected || k->status) return false;
    size_t saved_size = k->graph.size, saved_inputs = k->graph.input_count;
    ReplayCur rc = {.k = k, .data = trace, .len = trace_len, .pos = 0};
    LeanProof p = replay_check(&rc, k->nil, term, expected);
    const LeanStep *s = p ? lean_step(k, p) : NULL;
    bool ok = p && s && s->why <= LT_LITERAL && s->context == k->nil &&
              s->a == term && s->b == expected && rc.pos == rc.len && !k->status;
    if (ok) {
        LeanEvidence ev = lean_evidence(k, p);
        ok = lean_replay(k, &ev, k->nil, term, expected);
    }
    free(rc.slots);
    if (ok && steps_io) *steps_io += k->graph.size - saved_size;
    if (!ok) {
        if (!g_run_neg_tests)
            fprintf(stderr, "  [DIAG check] p=%u pos=%zu/%zu status=%d s_b=%u(tag=%u) exp=%u(tag=%u)\n",
                    p, rc.pos, rc.len, k->status, s ? s->b : 0, s ? tag(k, s->b) : 0, expected, tag(k, expected));
        k->graph.size = saved_size;
        k->graph.input_count = saved_inputs;
        free(k->graph.head.slots);
        k->graph.head = (TcTermMemo){0};
    }
    return ok;
}

/* =========================================================================
 * 3. Independent Stock lean_input.c Admission Hook
 * ========================================================================= */

static TraceArchive *g_active_archive = NULL;
static unsigned      g_neg_pass = 0, g_neg_fail = 0;

static void check_neg(bool cond, const char *msg) {
    if (cond) ++g_neg_pass;
    else { ++g_neg_fail; fprintf(stderr, "NEG FAIL: %s\n", msg); }
}

static bool stock_replay_admit(LeanKernel *k, LeanBlock *block) {
    if (!k || k->status || !block || !block->decls || !block->size) return false;
    LeanDecl *d = block->decls;
    /* Structural blocks (inductive/quotient): admit via stock lean_admit */
    if (d->kind == LD_FAMILY || d->kind == LD_QUOT)
        return lean_admit(k, block);

    TraceArchive *a = g_active_archive;
    if (!a || a->cursor >= a->count) {
        return lean_fail(k, LEAN_FAULT, "missing trace record");
    }
    TraceRecord *rec = NULL;
    if (a->stream_fp) {
        free(a->stream_rec.ty_data); a->stream_rec.ty_data = NULL;
        free(a->stream_rec.val_data); a->stream_rec.val_data = NULL;
        uint64_t meta[4] = {0};
        if (fread(meta, sizeof(uint64_t), 4, a->stream_fp) != 4)
            return lean_fail(k, LEAN_FAULT, "truncated trace stream header");
        size_t tl = (size_t)meta[2], vl = (size_t)meta[3];
        uint8_t *td = tl ? malloc(tl) : NULL;
        uint8_t *vd = vl ? malloc(vl) : NULL;
        if ((tl && (!td || fread(td, 1, tl, a->stream_fp) != tl)) ||
            (vl && (!vd || fread(vd, 1, vl, a->stream_fp) != vl))) {
            free(td); free(vd);
            return lean_fail(k, LEAN_FAULT, "truncated trace stream body");
        }
        a->stream_rec = (TraceRecord){(uint8_t)meta[0], (uint32_t)meta[1], td, tl, vd, vl};
        a->total_bytes += tl + vl;
        ++a->cursor;
        rec = &a->stream_rec;
    } else {
        rec = &a->items[a->cursor++];
    }
    if (rec->kind != (uint8_t)d->kind)
        return lean_fail(k, LEAN_FAULT, "trace declaration kind mismatch");

    size_t before = k->count;
    uint8_t quot = k->quot_seen;

    if (lean_find(k, d->name)) return lean_fail(k, LEAN_REFUSE, "duplicate declaration");
    if (lean_quotient_name(k, d->name)) return lean_fail(k, LEAN_REFUSE, "reserved quotient name");
    lean_begin(k, d->params);

    if (!lean_closed(k, d->type)) { lean_restore(k, before, quot); return false; }

    /* Independent search-free replay + stock lean_replay() of declaration type! */
    LeanTerm sort_lvl = 0;
    if (!replay_verify_type(k, d->type, rec->ty_data, rec->ty_len, &sort_lvl, &a->replayed_steps)) {
        ++a->replay_fail;
        fprintf(stderr, "REPLAY TYPE FAIL at decl %zu (stock line %zu, ty_len=%zu)\n",
                a->cursor - 1u, k->line, rec->ty_len);
        lean_restore(k, before, quot);
        return lean_fail(k, LEAN_FAULT, "independent type trace replay failed");
    }
    if (d->kind == LD_THM && !lean_level_eq(k, sort_lvl, k->zero)) {
        lean_restore(k, before, quot);
        return lean_fail(k, LEAN_REFUSE, "theorem outside Prop");
    }

    /* Independent search-free replay + stock lean_replay() of declaration value! */
    if (d->kind != LD_AXIOM) {
        if (!lean_closed(k, d->value)) { lean_restore(k, before, quot); return false; }
        /* Adversarial negative trace tests on the first non-trivial declaration with val_len >= 4! */
        if (g_run_neg_tests && g_neg_pass == 0 && rec->val_len >= 4) {
            /* 1. Empty trace -> MUST reject */
            check_neg(!replay_verify_check(k, d->value, d->type, rec->val_data, 0, NULL),
                      "empty val trace rejected");
            /* 2. Truncated traces (len-1, len/2) -> MUST reject */
            check_neg(!replay_verify_check(k, d->value, d->type, rec->val_data, rec->val_len - 1u, NULL),
                      "truncated (len-1) val trace rejected");
            check_neg(!replay_verify_check(k, d->value, d->type, rec->val_data, rec->val_len / 2u, NULL),
                      "truncated (len/2) val trace rejected");
            /* 3. Overlong traces (+1 byte: 0x00, FTR_END, FTC_EXACT) -> MUST reject */
            uint8_t *over = malloc(rec->val_len + 1u);
            if (over) {
                memcpy(over, rec->val_data, rec->val_len);
                over[rec->val_len] = 0x00;
                check_neg(!replay_verify_check(k, d->value, d->type, over, rec->val_len + 1u, NULL),
                          "overlong (+0x00) val trace rejected");
                over[rec->val_len] = FTC_EXACT;
                check_neg(!replay_verify_check(k, d->value, d->type, over, rec->val_len + 1u, NULL),
                          "overlong (+FTC_EXACT) val trace rejected");
                free(over);
            }
            /* 4. Forged opcodes (corrupt byte 0, byte 1, last byte) -> MUST reject */
            uint8_t *forged = malloc(rec->val_len);
            if (forged) {
                memcpy(forged, rec->val_data, rec->val_len);
                forged[0] = (forged[0] == FTC_EXACT) ? FTC_CONV : FTC_EXACT;
                check_neg(!replay_verify_check(k, d->value, d->type, forged, rec->val_len, NULL),
                          "forged byte 0 rejected");
                memcpy(forged, rec->val_data, rec->val_len);
                forged[1] ^= 0xffu;
                check_neg(!replay_verify_check(k, d->value, d->type, forged, rec->val_len, NULL),
                          "forged byte 1 rejected");
                memcpy(forged, rec->val_data, rec->val_len);
                forged[rec->val_len - 1u] ^= 0x5au;
                check_neg(!replay_verify_check(k, d->value, d->type, forged, rec->val_len, NULL),
                          "forged last byte rejected");
                free(forged);
            }
            /* 5. Mismatched statement (wrong expected type: Sort 0) -> MUST reject */
            if (d->type != k->prop) {
                check_neg(!replay_verify_check(k, d->value, k->prop, rec->val_data, rec->val_len, NULL),
                          "valid trace against mismatched statement rejected");
            }
            /* Reset any non-fatal status if a forged test tripped anything */
            if (k->status) { k->status = LEAN_ACCEPT; k->reason = NULL; }
        }
        if (!replay_verify_check(k, d->value, d->type, rec->val_data, rec->val_len, &a->replayed_steps)) {
            ++a->replay_fail;
            fprintf(stderr, "REPLAY VAL FAIL at decl %zu (stock line %zu, val_len=%zu)\n",
                    a->cursor - 1u, k->line, rec->val_len);
            lean_restore(k, before, quot);
            return lean_fail(k, LEAN_FAULT, "independent value trace replay failed");
        }
        if (k->graph.capacity > 4u * 1024u * 1024u) {
            free(k->graph.nodes); k->graph.nodes = NULL; k->graph.capacity = 0; k->graph.size = 0;
            free(k->graph.inputs); k->graph.inputs = NULL; k->graph.input_room = 0; k->graph.input_count = 0;
        }
    }

    if (!lean_install(k, d)) { lean_restore(k, before, quot); return false; }
    if (d->kind == LD_DEF) {
        LeanDecl *inst = &k->decls[k->count - 1u];
        lean_recognize_arithmetic(k, inst);
        lean_recognize_lookup(k, inst);
    }
    ++a->replayed_decls;
    ++a->replay_ok;
    free(rec->ty_data); rec->ty_data = NULL;
    free(rec->val_data); rec->val_data = NULL;
    return k->status == LEAN_ACCEPT;
}

/* =========================================================================
 * 4. Standalone Adversarial Rollback + Reused-LevelParams Replay Test
 * ========================================================================= */

static void run_adversarial_replay_tests(void) {
    /* Verify:
     * (A) Rollback + redeclare at same name/index invalidates prior trace!
     * (B) Reused expression with different levelParams fails independent replay! */
    SymbolTable syms;
    symbol_table_init(&syms);
    symbol_table_init_builtins(&syms, &g_builtin_syms);
    g_symbols = &syms;

    CettaLeanCliOpts opts = {.profile = CETTA_LEAN_PROFILE_OPEN, .max_steps = UINT64_MAX};
    LeanHistory h;
    if (!lean_history_open(&h, &opts)) {
        check_neg(false, "adv lean_history_open");
        goto done_syms;
    }
    LeanKernel *sk = &h.kernel;

    /* Build FastKernel side independently */
    CettaLeanStrategy fst = fk_default_strategy();
    fst.emit_trace = true;
    FastKernel fk;
    check_neg(fk_init(&fk, &fst), "adv fk_init");

    /* Admit `foo : Prop -> Prop := λp. p` on BOTH kernels */
    FName fn_foo = fk_name_cstr(&fk, "foo");
    FExpr f_pp = fk_mk_pi(&fk, fk.e_prop, fk.e_prop, 0);
    FExpr f_id = fk_mk_lam(&fk, fk.e_prop, fk_mk_bvar(&fk, 0, 0), 0);
    FastDecl fd_foo1 = {.kind = LD_DEF, .name = fn_foo, .type = f_pp, .value = f_id};
    check_neg(fk_admit_decl(&fk, &fd_foo1), "adv fk admit foo v1");

    LeanTerm sn_foo = lean_name(sk, "foo");
    LeanTerm s_pp = pi(sk, sk->prop, lift(sk, sk->prop, 1));
    LeanTerm s_id = lam(sk, sk->prop, var(sk, 0));
    size_t sk_before = sk->count;
    uint8_t sk_quot = sk->quot_seen;
    LeanDecl sd_foo1 = {.kind = LD_DEF, .name = sn_foo, .params = sk->nil, .type = s_pp, .value = s_id};
    lean_begin(sk, sk->nil);
    check_neg(lean_install(sk, &sd_foo1), "adv sk install foo v1");

    /* Prove `use_foo : (∀ p : Prop, p) -> foo (∀ p : Prop, p) := λ h. h` under foo v1!
     * FastKernel emits a valid trace using FTR_DELTA on `foo (∀ p, p)`! */
    FExpr f_bot = fk_mk_pi(&fk, fk.e_prop, fk_mk_bvar(&fk, 0, 0), 0);
    FExpr f_app = fk_mk_app(&fk, fk_mk_const(&fk, fn_foo, NULL, 0, 0), f_bot, 0);
    FExpr f_ty  = fk_mk_pi(&fk, f_bot, f_app, 0);
    FExpr f_val = fk_mk_lam(&fk, f_bot, fk_mk_bvar(&fk, 0, 0), 0);
    TraceArchive tr_v1 = {0};
    fk.audit_fn = audit_record_cb;
    fk.audit_ctx = &tr_v1;
    FastDecl fd_use = {.kind = LD_DEF, .name = fk_name_cstr(&fk, "use_foo"), .type = f_ty, .value = f_val};
    check_neg(fk_admit_decl(&fk, &fd_use) && tr_v1.count == 1, "adv fk emit trace under foo v1");

    LeanTerm s_bot = pi(sk, sk->prop, var(sk, 0));
    LeanTerm s_app = app(sk, mono(sk, sn_foo), s_bot);
    LeanTerm s_ty  = pi(sk, s_bot, lift(sk, s_app, 1));
    LeanTerm s_val = lam(sk, s_bot, var(sk, 0));
    lean_begin(sk, sk->nil);
    /* Under foo v1, trace MUST replay cleanly! */
    check_neg(replay_verify_check(sk, s_val, s_ty, tr_v1.items[0].val_data, tr_v1.items[0].val_len, NULL),
              "adv trace replays cleanly under foo v1");

    /* Now ROLLBACK sk and REDECLARE foo at SAME index & name with DIFFERENT body: λp. (p -> p)! */
    lean_restore(sk, sk_before, sk_quot);
    LeanTerm s_imp = lam(sk, sk->prop, pi(sk, var(sk, 0), var(sk, 1)));
    LeanDecl sd_foo2 = {.kind = LD_DEF, .name = sn_foo, .params = sk->nil, .type = s_pp, .value = s_imp};
    lean_begin(sk, sk->nil);
    check_neg(lean_install(sk, &sd_foo2), "adv sk redeclare foo v2 after rollback");
    /* Replaying foo v1's trace after rollback+redeclare MUST FAIL! */
    check_neg(!replay_verify_check(sk, s_val, s_ty, tr_v1.items[0].val_data, tr_v1.items[0].val_len, NULL),
              "adv stale trace from before rollback+redeclare REJECTED");
    if (sk->status) { sk->status = LEAN_ACCEPT; sk->reason = NULL; }

    /* (B) Reused expr with different levelParams: prove id.{u}, try replaying under levelParams=[v]! */
    FName fn_u = fk_name_cstr(&fk, "u");
    uint32_t fp_u = fk_push_names(&fk, &fn_u, 1);
    FLevel fl_u = fk_lvl_param(&fk, fn_u);
    FExpr f_su = fk_mk_sort(&fk, fl_u, 0);
    FExpr f_id_ty = fk_mk_pi(&fk, f_su, fk_mk_pi(&fk, fk_mk_bvar(&fk, 0, 0), fk_mk_bvar(&fk, 1, 0), 0), 0);
    FExpr f_id_vl = fk_mk_lam(&fk, f_su, fk_mk_lam(&fk, fk_mk_bvar(&fk, 0, 0), fk_mk_bvar(&fk, 0, 0), 0), 0);
    FastDecl fd_id = {.kind = LD_DEF, .name = fk_name_cstr(&fk, "id_u"),
                      .params_off = fp_u, .params_count = 1, .type = f_id_ty, .value = f_id_vl};
    check_neg(fk_admit_decl(&fk, &fd_id) && tr_v1.count == 2, "adv fk emit polymorphic id.{u} trace");

    LeanTerm sn_u = lean_name(sk, "u"), sn_v = lean_name(sk, "v");
    LeanTerm sl_u = LEAN_NODE(sk, L_PARAM, sn_u);
    LeanTerm s_su = sort(sk, sl_u);
    LeanTerm s_id_ty = pi(sk, s_su, pi(sk, var(sk, 0), var(sk, 1)));
    LeanTerm s_id_vl = lam(sk, s_su, lam(sk, var(sk, 0), var(sk, 0)));
    /* Under [u], replays cleanly */
    lean_begin(sk, LEAN_TUPLE(sk, sn_u));
    check_neg(lean_closed(sk, s_id_ty) &&
              replay_verify_type(sk, s_id_ty, tr_v1.items[1].ty_data, tr_v1.items[1].ty_len, NULL, NULL) &&
              replay_verify_check(sk, s_id_vl, s_id_ty, tr_v1.items[1].val_data, tr_v1.items[1].val_len, NULL),
              "adv polymorphic id.{u} replays cleanly under [u]");
    /* Under [v] (reused expr with wrong levelParams), lean_closed MUST REFUSE! */
    lean_begin(sk, LEAN_TUPLE(sk, sn_v));
    check_neg(!lean_closed(sk, s_id_ty), "adv reused expr under wrong levelParams [v] REJECTED");

    archive_free(&tr_v1);
    fk_destroy(&fk);
    lean_history_close(&h);
done_syms:
    g_symbols = NULL;
    symbol_table_free(&syms);
}

/* =========================================================================
 * 5. Main Driver
 * ========================================================================= */

typedef struct {
    const char   *path;
    const char   *trace_file;
    bool          emit_only;
    bool          replay_only;
    bool          neg_tests;
    int           rc;
} ReplayJob;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return 1000.0 * (double)ts.tv_sec + 1e-6 * (double)ts.tv_nsec;
}

static void *replay_worker(void *arg) {
    ReplayJob *job = arg;
    TraceArchive arch = {0};
    double t_p1 = 0, t_p2 = 0;

    if (!job->replay_only) {
        if (job->trace_file) {
            arch.stream_fp = fopen(job->trace_file, "wb");
            if (!arch.stream_fp) { fprintf(stderr, "fopen(%s, wb) failed\n", job->trace_file); job->rc = 1; return NULL; }
            uint64_t hdr[2] = {0x464B545241434531ULL, 0};
            if (fwrite(hdr, sizeof(uint64_t), 2, arch.stream_fp) != 2) { archive_free(&arch); job->rc = 1; return NULL; }
        }
        double t0 = now_ms();
        CettaLeanStrategy st = fk_default_strategy();
        st.hash_input = false;
        st.emit_trace = true;
        FastKernel fk;
        if (!fk_init(&fk, &st)) { fprintf(stderr, "fk_init failed\n"); archive_free(&arch); job->rc = 1; return NULL; }
        fk.stack_budget = (size_t)224u * 1024u * 1024u;
        fk.audit_fn = audit_record_cb;
        fk.audit_ctx = &arch;
        bool ok = fk_check_file(&fk, job->path);
        t_p1 = now_ms() - t0;
        if (!ok || arch.oom) {
            fprintf(stderr, "PASS1 (FastKernel trace emit) FAILED: status=%d line=%zu reason=%s\n",
                    fk.status, fk.line, fk.reason ? fk.reason : "?");
            fk_destroy(&fk);
            archive_free(&arch);
            job->rc = 1;
            return NULL;
        }
        fprintf(stderr, "[REPLAY_P1] decls=%zu traced=%zu bytes=%" PRIu64 " wall=%.2fms\n",
                fk.checked, arch.count, arch.total_bytes, t_p1);
        fk_destroy(&fk);
        if (arch.stream_fp) {
            uint64_t hdr[2] = {0x464B545241434531ULL, (uint64_t)arch.count};
            if (fseek(arch.stream_fp, 0, SEEK_SET) != 0 ||
                fwrite(hdr, sizeof(uint64_t), 2, arch.stream_fp) != 2 ||
                fclose(arch.stream_fp) != 0) {
                arch.stream_fp = NULL;
                fprintf(stderr, "stream finalize(%s) failed\n", job->trace_file);
                archive_free(&arch);
                job->rc = 1;
                return NULL;
            }
            arch.stream_fp = NULL;
        }
        if (job->emit_only) {
            archive_free(&arch);
            job->rc = 0;
            return NULL;
        }
        if (job->trace_file) {
            arch.stream_fp = fopen(job->trace_file, "rb");
            uint64_t hdr[2] = {0};
            if (!arch.stream_fp || fread(hdr, sizeof(uint64_t), 2, arch.stream_fp) != 2 ||
                hdr[0] != 0x464B545241434531ULL) {
                fprintf(stderr, "stream reopen(%s) failed\n", job->trace_file);
                archive_free(&arch);
                job->rc = 1;
                return NULL;
            }
            arch.count = (size_t)hdr[1];
            arch.total_bytes = 0;
        }
    } else {
        arch.stream_fp = fopen(job->trace_file, "rb");
        uint64_t hdr[2] = {0};
        if (!arch.stream_fp || fread(hdr, sizeof(uint64_t), 2, arch.stream_fp) != 2 ||
            hdr[0] != 0x464B545241434531ULL) {
            fprintf(stderr, "archive_open(%s) failed\n", job->trace_file);
            archive_free(&arch);
            job->rc = 1;
            return NULL;
        }
        arch.count = (size_t)hdr[1];
    }

    /* Pass 2: Independent Stock lean_input.c Decode + Search-Free Elementary Replayer + Stock lean_replay()! */
    double t2 = now_ms();
    g_active_archive = &arch;
    g_run_neg_tests = job->neg_tests;

    SymbolTable syms;
    symbol_table_init(&syms);
    symbol_table_init_builtins(&syms, &g_builtin_syms);
    g_symbols = &syms;

    CettaLeanCliOpts opts = {.profile = CETTA_LEAN_PROFILE_OPEN, .max_steps = UINT64_MAX};
    LeanHistory h;
    bool ok2 = false;
    if (lean_history_open(&h, &opts)) {
        h.kernel.stack_budget = (size_t)224u * 1024u * 1024u;
        FILE *f = fopen(job->path, "rb");
        if (f) {
            LeanVerdict v = lean_history_read(&h, f, &opts);
            fclose(f);
            ok2 = (v == LEAN_ACCEPT) && (arch.cursor == arch.count) && (arch.replay_fail == 0);
            if (!ok2) {
                fprintf(stderr, "PASS2 (Independent Replay) FAILED: v=%d line=%zu reason=%s cursor=%zu/%zu fail=%" PRIu64 "\n",
                        v, h.kernel.line, h.kernel.reason ? h.kernel.reason : "?",
                        arch.cursor, arch.count, arch.replay_fail);
            }
        }
        lean_history_close(&h);
    }
    g_symbols = NULL;
    symbol_table_free(&syms);
    g_active_archive = NULL;
    t_p2 = now_ms() - t2;

    if (ok2 && job->neg_tests) {
        run_adversarial_replay_tests();
        fprintf(stderr, "[REPLAY_NEG] pass=%u fail=%u\n", g_neg_pass, g_neg_fail);
        if (g_neg_fail || g_neg_pass < 14) ok2 = false;
    }

    fprintf(stderr, "[REPLAY_P2] status=%s replayed=%" PRIu64 "/%zu steps=%" PRIu64 " bytes=%" PRIu64 " wall=%.2fms\n",
            ok2 ? "PASS" : "FAIL", arch.replayed_decls, arch.count, arch.replayed_steps, arch.total_bytes, t_p2);

    archive_free(&arch);
    job->rc = ok2 ? 0 : 1;
    return NULL;
}

int main(int argc, char **argv) {
    ReplayJob job = {0};
    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--emit-only")) job.emit_only = true;
        else if (!strcmp(argv[i], "--neg-tests")) job.neg_tests = true;
        else if (!strcmp(argv[i], "--save-traces") && i + 1 < argc) {
            job.emit_only = true;
            job.trace_file = argv[++i];
        } else if (!strcmp(argv[i], "--stream-file") && i + 1 < argc) {
            job.trace_file = argv[++i];
        } else if (!strcmp(argv[i], "--replay-traces") && i + 1 < argc) {
            job.replay_only = true;
            job.trace_file = argv[++i];
        } else {
            job.path = argv[i];
        }
    }
    if (!job.path) {
        fprintf(stderr, "usage: %s [--emit-only|--neg-tests|--save-traces F|--replay-traces F] <file.ndjson>\n", argv[0]);
        return 2;
    }
    pthread_t th;
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) == 0 &&
        pthread_attr_setstacksize(&attr, (size_t)256u * 1024u * 1024u) == 0 &&
        pthread_create(&th, &attr, replay_worker, &job) == 0) {
        pthread_join(th, NULL);
        pthread_attr_destroy(&attr);
    } else {
        replay_worker(&job);
    }
    return job.rc;
}
