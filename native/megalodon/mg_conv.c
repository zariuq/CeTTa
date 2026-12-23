#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "mg_core.h"
#include "mg_program.h"
#include "mg_comparison_view_v1.h"
#include "mg_compiled_kernel.h"
#include "mg_binder_kernel.h"
#include "mg_paper_kernel.h"

#include <string.h>

/*
 * Lazy conversion (an optimization with the reference verdicts).
 *
 * The reference kernel (MathdataKernel.normalize) decides judgments by full
 * beta-eta-delta normal forms.  On large libraries the normal forms of
 * intermediate propositions can be huge, while a proof only ever compares a
 * few of them.  Upstream's own .mg checker (syntax.ml conv2/headnorm)
 * therefore compares lazily, unfolding definitions on demand.
 *
 * This file decides the same relation as the reference: mg_conv(a, b) holds
 * iff normalize(a) == normalize(b).  On well-typed (hence strongly
 * normalizing) terms the algorithm is complete:
 *   - both sides are put in weak head normal form for beta (both sorts);
 *   - equal structures compare componentwise; a lambda on one side only is
 *     compared through eta (body against the other side applied to the new
 *     variable), at both sorts;
 *   - neutral spines with the same rigid head compare argumentwise;
 *   - whenever that does not settle the question and a head is a defined
 *     name, the later-admitted defined head is unfolded (both, when they are
 *     the same name) and the comparison continues;
 *   - two different undefined heads, or a rigid mismatch with no defined
 *     head, are different normal forms.
 * Definitions are acyclic in a lineage and every unfolding and reduction is
 * charged to the budget, so the procedure terminates or reports an
 * undecided outcome.  Successful and failed comparisons are memoized per
 * call on (node, node) pairs, so shared DAGs are compared once.
 *
 * mg_infer_proof_lazy mirrors MathdataKernel.inferProof with the same
 * rules, but keeps propositions as they are produced (no normalization) and
 * compares through mg_conv where the reference compares normal forms.  Its
 * accept/refuse verdict for a stated claim equals the reference's; the
 * differential tests in tests/megalodon run both on the same data.
 */

static inline MgStore *ST(MgCheck *c) { return &c->env.theory->store; }

static inline bool live(MgCheck *c, uint64_t units) {
    if (c->status != MG_OK)
        return false;
    if (!mg_budget_charge(c->budget, units))
        return mg_fail(c, c->budget->stop, "budget");
    return true;
}

/* ── spines ───────────────────────────────────────────────────────────── */

typedef struct {
    const void *arg;   /* MgTm* (term argument) or MgTp* (type argument) */
    bool type;
} SpineArg;

typedef struct {
    SpineArg *args;    /* args[0] is applied first */
    uint32_t len, cap;
    MgTm *head;
    bool nomem;
} Spine;

static void spine_free(Spine *s) {
    mg_sys_free(s->args);
    memset(s, 0, sizeof(*s));
}

static void spine_of(Spine *sp, MgTm *m) {
    sp->len = 0;
    uint32_t n = 0;
    for (MgTm *t = m; t->tag == MG_TM_AP || t->tag == MG_TM_TAP; t = t->f)
        ++n;
    if (n > sp->cap) {
        SpineArg *grown = mg_sys_realloc(sp->args, sizeof(SpineArg) * n);
        if (!grown) {
            sp->nomem = true;
            return;
        }
        sp->args = grown;
        sp->cap = n;
    }
    sp->len = n;
    MgTm *t = m;
    for (uint32_t i = n; i > 0u; --i) {
        if (t->tag == MG_TM_AP)
            sp->args[i - 1u] = (SpineArg){t->x, false};
        else
            sp->args[i - 1u] = (SpineArg){t->tp, true};
        t = t->f;
    }
    sp->head = t;
}

static MgTm *spine_build(MgStore *s, MgTm *head, const SpineArg *args, uint32_t from,
                         uint32_t to) {
    MgTm *m = head;
    for (uint32_t i = from; m && i < to; ++i)
        m = args[i].type ? mg_tm_tap(s, m, (MgTp *)args[i].arg)
                         : mg_tm_ap(s, m, (MgTm *)args[i].arg);
    return m;
}

/* ── head reduction ───────────────────────────────────────────────────── */

/* Beta at the head, both sorts, no delta. */
static MgTm *whnf_beta(MgCheck *c, MgTm *m) {
    if (m->tag != MG_TM_AP && m->tag != MG_TM_TAP)
        return m;
    Spine sp = {0};
    for (;;) {
        if (!live(c, 1u))
            break;
        if (m->tag != MG_TM_AP && m->tag != MG_TM_TAP)
            break;
        spine_of(&sp, m);
        if (sp.nomem) {
            mg_fail(c, MG_NOMEM, "spine");
            break;
        }
        MgTm *h = sp.head;
        MgTm *reduced = NULL;
        if (h->tag == MG_TM_LAM && !sp.args[0].type)
            reduced = mg_tm_instantiate(c, h->f, 0, (MgTm *)sp.args[0].arg);
        else if (h->tag == MG_TM_TLAM && sp.args[0].type)
            reduced = mg_tm_tinstantiate(c, h->f, 0, (MgTp *)sp.args[0].arg);
        else
            break;
        if (!reduced)
            break;
        m = spine_build(ST(c), reduced, sp.args, 1u, sp.len);
        if (!m) {
            mg_fail(c, MG_NOMEM, "allocation");
            break;
        }
    }
    spine_free(&sp);
    return c->status == MG_OK ? m : NULL;
}

/* The visible definition of a name head, or NULL. */
static const MgDecl *defined_head(MgCheck *c, const MgTm *head) {
    if (head->tag != MG_TM_NAME)
        return NULL;
    const MgDecl *d = mg_env_lookup(c, head->n, MG_NS_TERM);
    return d && d->def ? d : NULL;
}

static const MgDecl *head_definition(MgCheck *c, MgTm *m) {
    while (m->tag == MG_TM_AP || m->tag == MG_TM_TAP)
        m = m->f;
    return defined_head(c, m);
}

/* Replace the defined head of a spine by its body. */
static MgTm *unfold_head(MgCheck *c, MgTm *m) {
    Spine sp = {0};
    spine_of(&sp, m);
    MgTm *r = NULL;
    if (sp.nomem) {
        mg_fail(c, MG_NOMEM, "spine");
    } else {
        const MgDecl *d = defined_head(c, sp.head);
        if (d && live(c, 1u)) {
            ++c->deltas;
            r = spine_build(ST(c), d->def, sp.args, 0u, sp.len);
            if (!r)
                mg_fail(c, MG_NOMEM, "allocation");
        }
    }
    spine_free(&sp);
    return r;
}

MgTm *mg_whnf(MgCheck *c, MgTm *m) {
    for (;;) {
        m = whnf_beta(c, m);
        if (!m)
            return NULL;
        if (!head_definition(c, m))
            return m;
        m = unfold_head(c, m);
        if (!m)
            return NULL;
    }
}

/* ── conversion ───────────────────────────────────────────────────────── */

typedef struct {
    const MgTm *a, *b;
    uint8_t result;   /* 1 equal, 2 different */
} ConvSlot;

typedef struct {
    MgCheck *c;
    ConvSlot *slots;
    size_t cap, len;
    bool frozen;
} Conv;

static size_t conv_index(const MgTm *a, const MgTm *b, size_t cap) {
    uint64_t h = (uint64_t)(uintptr_t)a * UINT64_C(0x9e3779b97f4a7c15) ^
                 (uint64_t)(uintptr_t)b * UINT64_C(0xc2b2ae3d27d4eb4f);
    h ^= h >> 29;
    return (size_t)h & (cap - 1u);
}

static uint8_t conv_get(const Conv *v, const MgTm *a, const MgTm *b) {
    if (!v->cap)
        return 0;
    for (size_t i = conv_index(a, b, v->cap);; i = (i + 1u) & (v->cap - 1u)) {
        if (!v->slots[i].a)
            return 0;
        if (v->slots[i].a == a && v->slots[i].b == b)
            return v->slots[i].result;
    }
}

static void conv_put(Conv *v, const MgTm *a, const MgTm *b, bool equal) {
    if (v->frozen)
        return;
    if ((v->len + 1u) * 2u > v->cap) {
        size_t cap = v->cap ? v->cap * 2u : 256u;
        ConvSlot *slots = mg_sys_alloc(sizeof(ConvSlot) * cap);
        if (!slots) {
            v->frozen = true;
            return;
        }
        memset(slots, 0, sizeof(ConvSlot) * cap);
        for (size_t j = 0; j < v->cap; ++j) {
            ConvSlot e = v->slots[j];
            if (!e.a)
                continue;
            size_t i = conv_index(e.a, e.b, cap);
            while (slots[i].a)
                i = (i + 1u) & (cap - 1u);
            slots[i] = e;
        }
        mg_sys_free(v->slots);
        v->slots = slots;
        v->cap = cap;
    }
    size_t i = conv_index(a, b, v->cap);
    while (v->slots[i].a)
        i = (i + 1u) & (v->cap - 1u);
    v->slots[i] = (ConvSlot){a, b, (uint8_t)(equal ? 1u : 2u)};
    ++v->len;
}

static bool is_structure(const MgTm *m) {
    switch (m->tag) {
    case MG_TM_LAM:
    case MG_TM_ALL:
    case MG_TM_IMP:
    case MG_TM_TLAM:
    case MG_TM_TALL:
        return true;
    default:
        return false;
    }
}

static bool conv_rec(Conv *v, MgTm *a, MgTm *b);

/* Compare two neutral spines with the same head argumentwise. */
static bool spine_args_conv(Conv *v, const Spine *x, const Spine *y) {
    if (x->len != y->len)
        return false;
    for (uint32_t i = 0; i < x->len; ++i) {
        if (x->args[i].type != y->args[i].type)
            return false;
        if (x->args[i].type) {
            if (x->args[i].arg != y->args[i].arg)
                return false;
        } else if (!conv_rec(v, (MgTm *)x->args[i].arg, (MgTm *)y->args[i].arg)) {
            return false;
        }
    }
    return true;
}

static bool conv_rec(Conv *v, MgTm *a, MgTm *b) {
    MgCheck *c = v->c;
    if (a == b)
        return true;
    if (c->status != MG_OK)
        return false;
    uint8_t memo = conv_get(v, a, b);
    if (memo)
        return memo == 1u;
    const MgTm *key_a = a, *key_b = b;
    if (++c->depth > c->depth_limit) {
        --c->depth;
        return mg_fail(c, MG_CAPACITY, "conversion depth");
    }
    bool result = false;
    for (;;) {
        if (!live(c, 1u))
            break;
        a = whnf_beta(c, a);
        b = a ? whnf_beta(c, b) : NULL;
        if (!a || !b)
            break;
        if (a == b) {
            result = true;
            break;
        }
        /* eta, both sorts: a lambda against a neutral term; against any
         * other structure it is a different normal-form constructor */
        if (a->tag == MG_TM_LAM && b->tag == MG_TM_LAM) {
            result = a->tp == b->tp && conv_rec(v, a->f, b->f);
            break;
        }
        if (a->tag == MG_TM_TLAM && b->tag == MG_TM_TLAM) {
            result = conv_rec(v, a->f, b->f);
            break;
        }
        if (a->tag == MG_TM_LAM || b->tag == MG_TM_LAM ||
            a->tag == MG_TM_TLAM || b->tag == MG_TM_TLAM) {
            bool left = a->tag == MG_TM_LAM || a->tag == MG_TM_TLAM;
            MgTm *lam = left ? a : b;
            MgTm *other = left ? b : a;
            if (is_structure(other))
                break;
            MgTm *applied = NULL;
            if (lam->tag == MG_TM_LAM) {
                MgTm *shifted = mg_tm_shift(c, other, 0, 1);
                applied = shifted ? mg_tm_ap(ST(c), shifted, mg_tm_db(ST(c), 0)) : NULL;
            } else {
                MgTm *shifted = mg_tm_tshift(c, other, 0, 1);
                applied = shifted ? mg_tm_tap(ST(c), shifted, mg_tp_var(ST(c), 0)) : NULL;
            }
            if (!applied) {
                if (c->status == MG_OK)
                    mg_fail(c, MG_NOMEM, "allocation");
                break;
            }
            result = conv_rec(v, lam->f, applied);
            break;
        }
        bool sa = is_structure(a), sb = is_structure(b);
        if (sa && sb) {
            if (a->tag != b->tag)
                break; /* different normal-form constructors */
            switch (a->tag) {
            case MG_TM_ALL:
                result = a->tp == b->tp && conv_rec(v, a->f, b->f);
                break;
            case MG_TM_IMP:
                result = conv_rec(v, a->f, b->f) && conv_rec(v, a->x, b->x);
                break;
            case MG_TM_TALL:
                result = conv_rec(v, a->f, b->f);
                break;
            default:
                break;
            }
            break;
        }
        if (sa || sb) {
            /* a structure against a neutral: only unfolding can help */
            MgTm *neutral = sa ? b : a;
            if (!head_definition(c, neutral))
                break;
            MgTm *u = unfold_head(c, neutral);
            if (!u)
                break;
            if (sa)
                b = u;
            else
                a = u;
            continue;
        }
        /* two neutral spines */
        Spine x = {0}, y = {0};
        spine_of(&x, a);
        spine_of(&y, b);
        if (x.nomem || y.nomem) {
            spine_free(&x);
            spine_free(&y);
            mg_fail(c, MG_NOMEM, "spine");
            break;
        }
        bool same_head = x.head == y.head;
        if (same_head && spine_args_conv(v, &x, &y)) {
            spine_free(&x);
            spine_free(&y);
            result = true;
            break;
        }
        const MgDecl *da = defined_head(c, x.head);
        const MgDecl *db = defined_head(c, y.head);
        spine_free(&x);
        spine_free(&y);
        if (c->status != MG_OK)
            break;
        if (!da && !db)
            break; /* rigid heads disagree, or rigid arguments disagree */
        if (da && db) {
            if (da == db) {
                a = unfold_head(c, a);
                b = a ? unfold_head(c, b) : NULL;
            } else if (da->seq >= db->seq) {
                a = unfold_head(c, a);
            } else {
                b = unfold_head(c, b);
            }
        } else if (da) {
            a = unfold_head(c, a);
        } else {
            b = unfold_head(c, b);
        }
        if (!a || !b)
            break;
    }
    --c->depth;
    if (c->status == MG_OK) {
        conv_put(v, key_a, key_b, result);
        return result;
    }
    return false;
}

static MgStatus conv_baseline(MgCheck *c, MgTm *a, MgTm *b, bool *equal) {
    *equal = false;
    if (c->status != MG_OK)
        return c->status;
    MgTheory *t = c->env.theory;
    if (t->kernel_mode == MG_KERNEL_COMPILED) {
        MgCkState *ck = mg_ck_for_theory(t);
        if (!ck)
            return mg_fail(c, MG_NOMEM, "compiled kernel state"), MG_NOMEM;
        return mg_ck_conv_typed(ck, c, a, b, equal);
    }
    if (t->kernel_mode == MG_KERNEL_TCALC_BINDER) {
        MgBkState *bk = mg_bk_for_theory(t);
        if (!bk)
            return mg_fail(c, MG_NOMEM, "binder kernel state"), MG_NOMEM;
        return mg_bk_conv_typed(bk, c, a, b, equal);
    }
    if (t->kernel_mode == MG_KERNEL_PAPER) {
        MgPkState *pk = mg_pk_for_theory(t);
        if (!pk)
            return mg_fail(c, MG_NOMEM, "paper kernel state"), MG_NOMEM;
        return mg_pk_conv_typed(pk, c, a, b, equal);
    }
    Conv v = {.c = c};
    bool r = conv_rec(&v, a, b);
    mg_sys_free(v.slots);
    if (c->status != MG_OK)
        return c->status;
    *equal = r;
    return MG_OK;
}

MgStatus mg_conv(MgCheck *c, MgTm *a, MgTm *b, bool *equal) {
    MgAuthoredComparison *audit = c->env.theory->authored;
    if (!audit) return conv_baseline(c, a, b, equal);
    *equal = false;
    if (c->status != MG_OK) return c->status;
    if (a == b) {
        *equal = true;
        return MG_OK;
    }

    uint64_t allowance = UINT64_MAX;
    if (c->budget && c->budget->work_limit) {
        if (c->budget->work_used >= c->budget->work_limit)
            return mg_fail(c, MG_EXHAUSTED, "authored comparison budget"), c->status;
        allowance = c->budget->work_limit - c->budget->work_used;
    }
    ++audit->comparisons;
    audit->open += a->fv || a->ftv || b->fv || b->ftv;
    MgFootprint reads;
    mg_footprint_init(&reads);
    bool no_memory = false;
    MgComparisonView source = {.env = c->env, .budget = c->budget,
        .footprint = c->footprint ? &reads : NULL, .no_memory = &no_memory};
    CettaRankedNamedViewV1 view = mg_comparison_named_view(&source);
    CettaRankedObservationV2 candidate = {0};
    CettaRankedTermV1 left = {a, MG_VIEW_TM}, right = {b, MG_VIEW_TM};
    CettaRankedStatusV1 observed = audit->named
        ? audit->named->compare(&view, "Tm", left, right, allowance, false, &candidate)
        : audit->provider->observe(&view.storage, "Tm", left, right, allowance, false, &candidate);
    if (candidate.observation.trace) {
        void (*release)(void *) = audit->named ? audit->named->release : audit->provider->release;
        release(candidate.observation.trace);
    }
    if (candidate.work_used > allowance) {
        mg_fail(c, MG_MALFORMED, "authored comparison exceeded its reported allowance");
    } else {
        const uint64_t room = UINT64_MAX - audit->work;
        audit->work += candidate.work_used < room ? candidate.work_used : room;
        if (!mg_budget_charge(c->budget, candidate.work_used)) {
            mg_fail(c, c->budget->stop, "authored comparison budget");
        } else if (no_memory) {
            mg_fail(c, MG_NOMEM, "authored comparison dependencies");
        } else if (observed == CETTA_RANKED_UNAVAILABLE_V1) {
            ++audit->deferred;
        } else if (observed != CETTA_RANKED_READY_V1) {
            mg_fail(c, mg_comparison_status(observed), "authored comparison");
        }
    }
    MgStatus status = c->status;
    if (status == MG_OK) status = conv_baseline(c, a, b, equal);
    if (status == MG_OK && observed == CETTA_RANKED_READY_V1) {
        if (*equal != candidate.observation.equal)
            mg_fail(c, MG_REFUSED, "authored/reference conversion disagreement");
        else if (c->footprint && !mg_footprint_union(c->footprint, &reads))
            mg_fail(c, MG_NOMEM, "authored comparison dependencies");
        else
            ++audit->agreed;
    }
    mg_footprint_free(&reads);
    return status == MG_OK ? c->status : status;
}

/* ConversionEvidence.fireRoot, with the original type fields retained. */
static MgTm *conversion_fire_root(MgCheck *c, MgConversionRule rule, MgTm *term) {
    switch (rule) {
    case MG_CONV_BETA:
        if (term->tag == MG_TM_AP && term->f->tag == MG_TM_LAM)
            return mg_tm_instantiate(c, term->f->f, 0, term->x);
        break;
    case MG_CONV_TYPE_BETA:
        if (term->tag == MG_TM_TAP && term->f->tag == MG_TM_TLAM)
            return mg_tm_tinstantiate(c, term->f->f, 0, term->tp);
        break;
    case MG_CONV_ETA:
        if (term->tag == MG_TM_LAM && term->f->tag == MG_TM_AP &&
            term->f->x->tag == MG_TM_DB && term->f->x->n == 0 &&
            !mg_tm_free_db(term->f->f, 0))
            return mg_tm_shift(c, term->f->f, 0, -1);
        break;
    case MG_CONV_TYPE_ETA:
        if (term->tag == MG_TM_TLAM && term->f->tag == MG_TM_TAP &&
            term->f->tp->tag == MG_TP_VAR && term->f->tp->n == 0 &&
            !mg_tm_free_tv(term->f->f, 0))
            return mg_tm_tshift(c, term->f->f, 0, -1);
        break;
    case MG_CONV_UNFOLD: {
        const MgDecl *definition = defined_head(c, term);
        if (definition) return definition->def;
        break;
    }
    }
    return NULL;
}

typedef struct {
    MgTmTag tag;
    bool second;
    size_t slot;
    CettaRankedBinderV1 binder;
} ConversionField;

static const ConversionField conversion_fields[] = {
    [MG_CONV_APP_FN]        = {MG_TM_AP, false, 0, CETTA_RANKED_NO_BINDER_V1},
    [MG_CONV_APP_ARG]       = {MG_TM_AP, true,  1, CETTA_RANKED_NO_BINDER_V1},
    [MG_CONV_LAM_BODY]      = {MG_TM_LAM, false, 1, CETTA_RANKED_TERM_BINDER_V1},
    [MG_CONV_TYPE_APP_FN]   = {MG_TM_TAP, false, 0, CETTA_RANKED_NO_BINDER_V1},
    [MG_CONV_TYPE_LAM_BODY] = {MG_TM_TLAM, false, 0, CETTA_RANKED_TYPE_BINDER_V1},
    [MG_CONV_IMP_LEFT]      = {MG_TM_IMP, false, 0, CETTA_RANKED_NO_BINDER_V1},
    [MG_CONV_IMP_RIGHT]     = {MG_TM_IMP, true,  1, CETTA_RANKED_NO_BINDER_V1},
    [MG_CONV_ALL_BODY]      = {MG_TM_ALL, false, 1, CETTA_RANKED_TERM_BINDER_V1},
    [MG_CONV_TYPE_ALL_BODY] = {MG_TM_TALL, false, 0, CETTA_RANKED_TYPE_BINDER_V1},
};

/* Compare the two contexts in place. At each field, its sibling and type
 * annotation must agree. Only the redex itself is constructed by replay. */
static bool conversion_fires(MgCheck *c, const MgConversionStep *step, MgTm *redex, MgTm *result) {
    for (size_t i = 0; i < step->path_len; ++i) {
        unsigned slot = step->path[i];
        if (!live(c, 1) || slot >= sizeof conversion_fields / sizeof *conversion_fields) return false;
        const ConversionField *field = &conversion_fields[slot];
        if (redex->tag != field->tag || result->tag != field->tag ||
            redex->tp != result->tp)
            return false;
        if (field->second) {
            if (redex->f != result->f) return false;
            redex = redex->x;
            result = result->x;
        } else {
            if (redex->x != result->x) return false;
            redex = redex->f;
            result = result->f;
        }
    }
    return live(c, 1) && conversion_fire_root(c, step->rule, redex) == result;
}

typedef MgTp *(*MgTermInference)(MgCheck *, uint32_t, MgTpList *, MgTm *);

static bool hypotheses_formed(MgCheck *c, const MgCtx *ctx, MgTermInference infer) {
    for (MgTmList *l = ctx->hyps; l; l = l->tail) {
        MgTp *type = infer(c, ctx->depth, ctx->terms, l->head);
        if (!type) return false;
        if (type != ST(c)->tp_prop)
            return mg_fail(c, MG_REFUSED, "a hypothesis of the context is not a proposition");
    }
    return true;
}

static bool proposition_formed(MgCheck *, uint32_t, MgTpList *, MgTm *, MgTermInference);

/* Receipt formation uses its receiving snapshot and the independent
 * inference code. Its footprint includes the syntax on a cache hit. */
static bool conversion_proposition(MgCheck *c, MgCtx *ctx, MgTm *term, const char *reason) {
    if (!mg_tm_protected(term) || !proposition_formed(c, ctx->depth, ctx->terms, term, mg_infer_native))
        return mg_fail(c, MG_REFUSED, reason);
    if (c->footprint && !mg_footprint_add_term(c->footprint, term))
        return mg_fail(c, MG_NOMEM, "conversion dependencies");
    return true;
}

static bool conversion_context(MgCheck *c, MgCtx *ctx) {
    if (!ctx->safe) return mg_fail(c, MG_REFUSED, "conversion hypotheses are outside their scope");
    for (const MgTpList *local = ctx->terms; local; local = local->tail) {
        if (!live(c, 1)) return false;
        if (!mg_tp_plain_wf(local->head, ctx->depth))
            return mg_fail(c, MG_REFUSED, "conversion context has an ill-formed term type");
    }
    if (!hypotheses_formed(c, ctx, mg_infer_native))
        return mg_fail(c, MG_REFUSED, "conversion context is not well formed");
    if (c->footprint) {
        for (const MgTmList *hyp = ctx->hyps; hyp; hyp = hyp->tail)
            if (!mg_footprint_add_term(c->footprint, hyp->head))
                return mg_fail(c, MG_NOMEM, "conversion context dependencies");
    }
    return true;
}

MgStatus mg_replay_prop_conversion(MgCheck *c, MgCtx *ctx, MgTm *first, MgTm *last,
                                   const MgConversionStep *steps, size_t count) {
    if (!ctx || !first || !last || (count && !steps))
        return mg_fail(c, MG_MALFORMED, "conversion request"), c->status;
    if (!conversion_context(c, ctx) ||
        !conversion_proposition(c, ctx, first, "conversion source is not a proposition"))
        return c->status;
    MgTm *current = first;
    for (size_t i = 0; i < count; ++i) {
        const MgConversionStep *step = &steps[i];
        if (!step->next || (step->path_len && !step->path))
            return mg_fail(c, MG_MALFORMED, "conversion step"), c->status;
        if (!conversion_proposition(c, ctx, step->next, "conversion result is not a proposition"))
            return c->status;
        MgTm *redex = step->backwards ? step->next : current;
        MgTm *result = step->backwards ? current : step->next;
        if (!conversion_fires(c, step, redex, result))
            return mg_fail(c, MG_REFUSED, "conversion step does not replay"), c->status;
        current = step->next;
    }
    if (current != last)
        mg_fail(c, MG_REFUSED, "conversion endpoint differs from the claim");
    return c->status;
}

/* A forward head address is the length of the surrounding function spine. */
static MgTm *conversion_head_fire(MgCheck *c, const Spine *sp, const CettaRankedHeadStepV1 *step) {
    MgTm *reduced = NULL;
    uint32_t first = 0;
    if (step->rule == CETTA_RANKED_HEAD_UNFOLD_V1) {
        const MgDecl *definition = defined_head(c, sp->head);
        if (!definition || step->spine_depth != sp->len || step->name != sp->head->n ||
            step->rank != definition->seq)
            return mg_fail(c, MG_REFUSED, "head unfolding receipt has the wrong definition or position"), NULL;
        reduced = definition->def;
        ++c->deltas;
    } else {
        bool type_beta = step->rule == CETTA_RANKED_HEAD_TYPE_BETA_V1;
        if ((!type_beta && step->rule != CETTA_RANKED_HEAD_BETA_V1) ||
            !sp->len || step->spine_depth != sp->len - 1u || sp->args[0].type != type_beta ||
            sp->head->tag != (type_beta ? MG_TM_TLAM : MG_TM_LAM))
            return mg_fail(c, MG_REFUSED, "head beta receipt has the wrong rule or position"), NULL;
        MgTm *redex = spine_build(ST(c), sp->head, sp->args, 0u, 1u);
        if (redex) reduced = conversion_fire_root(c, type_beta ? MG_CONV_TYPE_BETA : MG_CONV_BETA, redex);
        first = 1u;
    }
    MgTm *result = reduced ? spine_build(ST(c), reduced, sp->args, first, sp->len) : NULL;
    if (!result) mg_fail(c, MG_NOMEM, "head conversion allocation");
    return result;
}

static bool conversion_head_ready(MgCheck *c, const Spine *sp) {
    bool type_beta = sp->len && sp->args[0].type && sp->head->tag == MG_TM_TLAM;
    bool term_beta = sp->len && !sp->args[0].type && sp->head->tag == MG_TM_LAM;
    if (type_beta || term_beta || defined_head(c, sp->head))
        return mg_fail(c, MG_REFUSED, "head conversion stopped before the next firing");
    return c->status == MG_OK;
}

typedef struct {
    MgCheck *check;
    MgCtx *context;
    MgTm *term;
    Spine spine;
} HeadReplay;

static bool replay_head_step(void *opaque, CettaRankedConversionStepV1 step) {
    HeadReplay *run = opaque;
    MgCheck *c = run->check;
    if (c->status != MG_OK) return false;
    if (step.op != CETTA_RANKED_CONVERSION_HEAD_V1 || step.action.head.right)
        return mg_fail(c, MG_MALFORMED, "head receipt requires a forward head firing");
    spine_of(&run->spine, run->term);
    if (run->spine.nomem) return mg_fail(c, MG_NOMEM, "head conversion spine");
    if (!live(c, 1 + (uint64_t)run->spine.len)) return false;
    run->term = conversion_head_fire(c, &run->spine, &step.action.head.step);
    return run->term && conversion_proposition(c, run->context, run->term,
                                                "head conversion result is not a proposition");
}

static MgStatus replay_projected_head(MgCheck *c, MgCtx *ctx, MgTm *term,
                                      MgProjectPositioned project, void *input, MgTm **result) {
    if (!ctx || !term || !result || !project)
        return mg_fail(c, MG_MALFORMED, "head conversion request"), c->status;
    *result = NULL;
    if (!conversion_context(c, ctx) ||
        !conversion_proposition(c, ctx, term, "head conversion source is not a proposition"))
        return c->status;
    HeadReplay run = {.check = c, .context = ctx, .term = term};
    MgStatus status = project(input, replay_head_step, &run);
    if (status != MG_OK) mg_fail(c, status, "positioned head evidence");
    if (c->status == MG_OK) {
        spine_of(&run.spine, run.term);
        if (run.spine.nomem) mg_fail(c, MG_NOMEM, "head conversion spine");
        else if (live(c, 1 + (uint64_t)run.spine.len) && conversion_head_ready(c, &run.spine))
            *result = run.term;
    }
    spine_free(&run.spine);
    return c->status;
}

typedef struct {
    const CettaRankedHeadStepV1 *steps;
    size_t count;
} HeadArray;

static MgStatus replay_head_array(void *opaque, MgReceivePositioned receive, void *receiver) {
    const HeadArray *array = opaque;
    for (size_t i = 0; i < array->count; ++i)
        if (!receive(receiver, (CettaRankedConversionStepV1){.op = CETTA_RANKED_CONVERSION_HEAD_V1,
                        .action.head.step = array->steps[i]})) return MG_REFUSED;
    return MG_OK;
}

MgStatus mg_replay_head_proposal(MgCheck *c, MgCtx *ctx, MgTm *term,
                                const CettaRankedHeadStepV1 *steps, size_t count, MgTm **result) {
    if (count && !steps) return mg_fail(c, MG_MALFORMED, "head conversion request"), c->status;
    HeadArray array = {steps, count};
    return replay_projected_head(c, ctx, term, replay_head_array, &array, result);
}

typedef struct {
    MgTm *parent[2];
    const ConversionField *field;
} ConversionFrame;

typedef struct {
    MgTm *focus[2];
    ConversionFrame *frames;
    size_t depth, capacity;
} ConversionCursor;

static bool conversion_descend(MgCheck *c, ConversionCursor *cursor, size_t slot,
                               CettaRankedBinderV1 binder) {
    MgTm *a = cursor->focus[0], *b = cursor->focus[1];
    if (a->tag != b->tag || a->tp != b->tp)
        return mg_fail(c, MG_REFUSED, "different constructors or types at conversion field");
    const ConversionField *field = NULL;
    for (size_t i = 0; i < sizeof conversion_fields / sizeof *conversion_fields; ++i) {
        const ConversionField *candidate = &conversion_fields[i];
        if (candidate->tag == a->tag && candidate->slot == slot && candidate->binder == binder) {
            field = candidate;
            break;
        }
    }
    if (!field) return mg_fail(c, MG_REFUSED, "invalid conversion field or binder");
    if (cursor->depth == cursor->capacity) {
        if (cursor->capacity > SIZE_MAX / 2u / sizeof *cursor->frames)
            return mg_fail(c, MG_NOMEM, "conversion path capacity");
        size_t next = cursor->capacity ? cursor->capacity * 2u : 8u;
        ConversionFrame *frames = mg_sys_realloc(cursor->frames, next * sizeof *frames);
        if (!frames) return mg_fail(c, MG_NOMEM, "conversion path");
        cursor->frames = frames;
        cursor->capacity = next;
    }
    cursor->frames[cursor->depth++] = (ConversionFrame){.parent = {a, b}, .field = field};
    cursor->focus[0] = field->second ? a->x : a->f;
    cursor->focus[1] = field->second ? b->x : b->f;
    return true;
}

static MgTm *conversion_plug(MgStore *store, MgTm *parent, const ConversionField *field, MgTm *child) {
    MgTm *left = field->second ? parent->f : child;
    MgTm *right = field->second ? child : parent->x;
    switch (field->tag) {
    case MG_TM_AP: return mg_tm_ap(store, left, right);
    case MG_TM_IMP: return mg_tm_imp(store, left, right);
    case MG_TM_TAP: return mg_tm_tap(store, left, parent->tp);
    case MG_TM_LAM: return mg_tm_lam(store, parent->tp, left);
    case MG_TM_ALL: return mg_tm_all(store, parent->tp, left);
    case MG_TM_TLAM: return mg_tm_tlam(store, left);
    case MG_TM_TALL: return mg_tm_tall(store, left);
    default: return NULL;
    }
}

static bool conversion_replace(MgCheck *c, MgCtx *ctx, ConversionCursor *cursor,
                               bool right, MgTm *term) {
    cursor->focus[right] = term;
    for (size_t i = cursor->depth; i; --i) {
        ConversionFrame *frame = &cursor->frames[i - 1];
        if (!live(c, 1)) return false;
        term = conversion_plug(ST(c), frame->parent[right], frame->field, term);
        if (!term) return mg_fail(c, MG_NOMEM, "conversion context allocation");
        frame->parent[right] = term;
    }
    return conversion_proposition(c, ctx, term, "conversion changed proposition typing");
}

static bool conversion_expand_eta(MgCheck *c, MgCtx *ctx, ConversionCursor *cursor,
                                  const CettaRankedConversionStepV1 *step) {
    const bool right = step->action.eta.right;
    const CettaRankedBinderV1 binder = step->action.eta.binder;
    MgTm *term = cursor->focus[right], *other = cursor->focus[!right], *expanded = NULL;
    MgConversionRule inverse;
    switch (binder) {
    case CETTA_RANKED_TERM_BINDER_V1: {
        if (other->tag != MG_TM_LAM) return mg_fail(c, MG_REFUSED, "missing term eta domain");
        MgTm *shifted = mg_tm_shift(c, term, 0, 1);
        MgTm *index = shifted ? mg_tm_db(ST(c), 0) : NULL;
        MgTm *body = index ? mg_tm_ap(ST(c), shifted, index) : NULL;
        if (body) expanded = mg_tm_lam(ST(c), other->tp, body);
        inverse = MG_CONV_ETA;
        break;
    }
    case CETTA_RANKED_TYPE_BINDER_V1: {
        if (other->tag != MG_TM_TLAM) return mg_fail(c, MG_REFUSED, "missing type eta binder");
        if (term->fv || !mg_tm_protected(term))
            return mg_fail(c, MG_REFUSED, "type eta requires a term-closed protected focus");
        MgTm *shifted = mg_tm_tshift(c, term, 0, 1);
        MgTp *index = shifted ? mg_tp_var(ST(c), 0) : NULL;
        MgTm *body = index ? mg_tm_tap(ST(c), shifted, index) : NULL;
        if (body) expanded = mg_tm_tlam(ST(c), body);
        inverse = MG_CONV_TYPE_ETA;
        break;
    }
    default: return mg_fail(c, MG_REFUSED, "invalid eta binder");
    }
    if (!expanded) return mg_fail(c, MG_NOMEM, "eta construction");
    if (conversion_fire_root(c, inverse, expanded) != term)
        return mg_fail(c, MG_REFUSED, "eta receipt does not replay");
    return conversion_replace(c, ctx, cursor, right, expanded) &&
        conversion_descend(c, cursor, binder == CETTA_RANKED_TERM_BINDER_V1 ? 1u : 0u, binder);
}

typedef struct {
    MgCheck *check;
    MgCtx *context;
    ConversionCursor cursor;
    Spine spine;
    bool head_only;
} PositionedReplay;

static bool replay_positioned_step(void *opaque, CettaRankedConversionStepV1 step) {
    PositionedReplay *run = opaque;
    MgCheck *c = run->check;
    ConversionCursor *cursor = &run->cursor;
    if (c->status != MG_OK || !live(c, 1)) return false;
    if (run->head_only && (step.op != CETTA_RANKED_CONVERSION_HEAD_V1 || step.action.head.right))
        return mg_fail(c, MG_MALFORMED, "head receipt requires a forward head firing");
    switch (step.op) {
    case CETTA_RANKED_CONVERSION_HEAD_V1: {
        bool right = step.action.head.right;
        spine_of(&run->spine, cursor->focus[right]);
        if (run->spine.nomem) return mg_fail(c, MG_NOMEM, "head conversion spine");
        if (!live(c, run->spine.len)) return false;
        MgTm *term = conversion_head_fire(c, &run->spine, &step.action.head.step);
        return term && conversion_replace(c, run->context, cursor, right, term);
    }
    case CETTA_RANKED_CONVERSION_FIELD_V1:
        return conversion_descend(c, cursor, step.action.field.slot, step.action.field.binder);
    case CETTA_RANKED_CONVERSION_FUNCTION_V1: {
        MgTmTag tag = cursor->focus[0]->tag;
        if (tag != MG_TM_AP && tag != MG_TM_TAP)
            return mg_fail(c, MG_REFUSED, "conversion path expected a function field");
        return conversion_descend(c, cursor, 0u, CETTA_RANKED_NO_BINDER_V1);
    }
    case CETTA_RANKED_CONVERSION_ETA_V1:
        return conversion_expand_eta(c, run->context, cursor, &step);
    case CETTA_RANKED_CONVERSION_RETURN_V1:
        if (!step.action.return_count || step.action.return_count > cursor->depth)
            return mg_fail(c, MG_REFUSED, "conversion returned outside its scope");
        cursor->depth -= step.action.return_count;
        cursor->focus[0] = cursor->frames[cursor->depth].parent[0];
        cursor->focus[1] = cursor->frames[cursor->depth].parent[1];
        return true;
    }
    return mg_fail(c, MG_MALFORMED, "unknown conversion instruction");
}

MgStatus mg_replay_projected_comparison(MgCheck *c, MgCtx *ctx, MgTm *a, MgTm *b, bool head_only,
                                       MgProjectPositioned project, void *input) {
    if (!ctx || !a || !b || !project)
        return mg_fail(c, MG_MALFORMED, "scoped conversion request"), c->status;
    if (!conversion_context(c, ctx) ||
        !conversion_proposition(c, ctx, a, "conversion left endpoint is not a proposition") ||
        (b != a && !conversion_proposition(c, ctx, b, "conversion right endpoint is not a proposition")))
        return c->status;
    PositionedReplay run = {.check = c, .context = ctx, .cursor = {.focus = {a, b}}, .head_only = head_only};
    MgStatus status = project(input, replay_positioned_step, &run);
    if (status != MG_OK) mg_fail(c, status, "positioned conversion evidence");
    if (c->status == MG_OK && (run.cursor.depth || run.cursor.focus[0] != run.cursor.focus[1]))
        mg_fail(c, MG_REFUSED, "scoped conversion did not close at a common endpoint");
    if (c->status == MG_OK && head_only) {
        spine_of(&run.spine, b);
        if (run.spine.nomem) mg_fail(c, MG_NOMEM, "head conversion spine");
        else if (live(c, 1 + (uint64_t)run.spine.len)) (void)conversion_head_ready(c, &run.spine);
    }
    spine_free(&run.spine);
    mg_sys_free(run.cursor.frames);
    return c->status;
}

typedef struct {
    const CettaRankedConversionStepV1 *steps;
    size_t count;
} PositionedArray;

static MgStatus replay_positioned_array(void *opaque, MgReceivePositioned receive, void *receiver) {
    const PositionedArray *array = opaque;
    for (size_t i = 0; i < array->count; ++i)
        if (!receive(receiver, array->steps[i])) return MG_REFUSED;
    return MG_OK;
}

MgStatus mg_replay_scoped_comparison(MgCheck *c, MgCtx *ctx, MgTm *a, MgTm *b,
                                    const CettaRankedConversionStepV1 *steps, size_t count) {
    if (count && !steps) return mg_fail(c, MG_MALFORMED, "scoped conversion request"), c->status;
    PositionedArray array = {steps, count};
    return mg_replay_projected_comparison(c, ctx, a, b, false, replay_positioned_array, &array);
}

typedef struct {
    MgCheck *check;
    MgCtx *ctx;
    MgTm *source, *target, *head;
    size_t steps;
    uint64_t allowance, work;
    bool offered, paid;
} EvidenceReceiver;

static bool begin_receipt(EvidenceReceiver *receiver, uint64_t work) {
    if (receiver->offered || work > receiver->allowance)
        return mg_fail(receiver->check, MG_MALFORMED, "invalid ranked receipt allowance");
    receiver->offered = true;
    receiver->work = work;
    return true;
}

static bool receive_conversion(void *raw, const CettaRankedConversionStepV1 *steps,
                                size_t count, uint64_t work) {
    EvidenceReceiver *receiver = raw;
    if (!begin_receipt(receiver, work)) return false;
    receiver->paid = true;
    receiver->steps = count;
    return live(receiver->check, work) && mg_replay_scoped_comparison(receiver->check, receiver->ctx,
                                    receiver->source, receiver->target, steps, count) == MG_OK;
}

typedef struct {
    const CettaRankedStreamV1 *stream;
    MgCheck *check;
    MgReceivePositioned receive;
    void *receiver;
    uint64_t allowance, observed, total;
    size_t steps;
    CettaRankedStatusV1 status;
    bool visited, malformed;
} StreamReplay;

static bool replay_stream_step(void *opaque, CettaRankedConversionStepV1 step, uint64_t work) {
    StreamReplay *replay = opaque;
    if (work < replay->observed || work > replay->allowance) {
        replay->malformed = true;
        return false;
    }
    uint64_t charge = work - replay->observed;
    replay->observed = work;
    if (!live(replay->check, charge)) return false;
    ++replay->steps;
    return replay->receive(replay->receiver, step);
}

static MgStatus replay_ranked_stream(void *opaque, MgReceivePositioned receive, void *receiver) {
    StreamReplay *replay = opaque;
    replay->receive = receive;
    replay->receiver = receiver;
    replay->visited = true;
    replay->status = replay->stream->visit(replay->stream->state, replay_stream_step, replay, &replay->total);
    return mg_comparison_status(replay->status);
}

static bool receive_stream(void *opaque, const CettaRankedStreamV1 *stream) {
    EvidenceReceiver *receiver = opaque;
    MgCheck *check = receiver->check;
    if (!stream || !stream->visit)
        return mg_fail(check, MG_MALFORMED, "invalid ranked evidence stream");
    if (!begin_receipt(receiver, stream->search_work)) return false;

    /* A producer may exhaust after supplying a prefix. Keep replay's
     * verdict and charges provisional until projection has completed. */
    MgCheck trial = *check;
    MgBudget budget;
    if (check->budget) {
        budget = *check->budget;
        trial.budget = &budget;
    }
    StreamReplay replay = {.stream = stream, .check = &trial, .allowance = receiver->allowance,
        .observed = stream->search_work, .total = stream->search_work};
    MgTm *head = NULL;
    if (live(&trial, stream->search_work)) {
        if (receiver->target)
            mg_replay_projected_comparison(&trial, receiver->ctx, receiver->source, receiver->target,
                                           false, replay_ranked_stream, &replay);
        else replay_projected_head(&trial, receiver->ctx, receiver->source,
                                    replay_ranked_stream, &replay, &head);
    }
    if (!replay.visited)
        replay.status = stream->visit(stream->state, NULL, NULL, &replay.total);

    receiver->work = replay.total;
    if (replay.malformed || replay.total < replay.observed || replay.total > receiver->allowance)
        return mg_fail(check, MG_MALFORMED, "invalid ranked stream work");
    if (replay.status != CETTA_RANKED_READY_V1) return false;

    /* Settle the trailing producer work even if replay already refused.
     * A budget failure takes precedence over that provisional verdict. */
    if (check->budget) {
        if (!mg_budget_charge(&budget, replay.total - replay.observed)) {
            trial.status = budget.stop;
            trial.reason = "budget";
        }
        *check->budget = budget;
    }
    trial.budget = check->budget;
    *check = trial;
    receiver->paid = true;
    receiver->steps = replay.steps;
    receiver->head = head;
    return check->status == MG_OK;
}

static void finish_evidence(EvidenceReceiver *receiver, CettaRankedStatusV1 observed,
                            uint64_t work, bool no_memory, uint64_t *meter) {
    MgCheck *check = receiver->check;
    if (work > receiver->allowance || (receiver->offered && receiver->work != work)) {
        mg_fail(check, MG_MALFORMED, "invalid authored evidence work");
        return;
    }
    uint64_t room = UINT64_MAX - *meter;
    *meter += work < room ? work : room;
    if (!receiver->paid) (void)live(check, work);
    if (no_memory) mg_fail(check, MG_NOMEM, "authored evidence dependencies");
    if (observed == CETTA_RANKED_READY_V1 && check->status == MG_OK && !mg_budget_poll(check->budget))
        mg_fail(check, check->budget->stop, "authored evidence interrupted");
}

MgStatus mg_conv_scoped(MgCheck *c, MgCtx *ctx, MgTm *a, MgTm *b, bool *equal) {
    MgAuthoredComparison *audit = c->env.theory->authored;
    if (!audit || !mg_authored_has_conversion(audit) || a == b) return mg_conv(c, a, b, equal);
    *equal = false;
    if (c->status != MG_OK) return c->status;
    uint64_t allowance = UINT64_MAX;
    if (c->budget && c->budget->work_limit) {
        if (c->budget->work_used >= c->budget->work_limit)
            return mg_fail(c, MG_EXHAUSTED, "authored conversion budget"), c->status;
        allowance = c->budget->work_limit - c->budget->work_used;
    }
    MgStoreMark mark;
    if (!mg_store_mark(ST(c), &mark)) return mg_fail(c, MG_NOMEM, "conversion checkpoint"), c->status;
    uint64_t revision = c->env.theory->rev;
    bool closed = c->env.theory->closed;
    ++audit->comparisons;
    ++audit->conversion_calls;
    audit->open += a->fv || a->ftv || b->fv || b->ftv;
    MgFootprint reads;
    mg_footprint_init(&reads);
    bool no_memory = false;
    MgCheck checked;
    mg_check_init(&checked, c->env, c->budget, c->footprint ? &reads : NULL);
    MgComparisonView source = {.env = c->env, .budget = c->budget,
        .footprint = checked.footprint, .no_memory = &no_memory};
    CettaRankedNamedViewV1 view = mg_comparison_named_view(&source);
    EvidenceReceiver receiver = {.check = &checked, .ctx = ctx, .source = a, .target = b,
                                 .allowance = allowance};
    bool candidate = false;
    uint64_t work = 0;
    CettaRankedTermV1 left = {a, MG_VIEW_TM}, right = {b, MG_VIEW_TM};
    CettaRankedStatusV1 observed;
    if (audit->streams && audit->streams->conversion)
        observed = audit->streams->conversion(&view, "Tm", left, right, allowance, receive_stream,
                                              &receiver, &candidate, &work);
    else if (audit->named)
        observed = audit->named->conversion(&view, "Tm", left, right, allowance, receive_conversion,
                                            &receiver, &candidate, &work);
    else observed = audit->conversion->observe(&view.storage, "Tm", left, right, allowance, receive_conversion,
                                                &receiver, &candidate, &work);
    finish_evidence(&receiver, observed, work, no_memory, &audit->work);
    if (observed == CETTA_RANKED_READY_V1 && (candidate != receiver.paid || candidate != receiver.offered))
        mg_fail(&checked, MG_MALFORMED, "authored verdict and conversion receipt differ");
    if (c->env.theory->rev != revision || c->env.theory->closed != closed)
        mg_fail(&checked, MG_CONFLICT, "authored conversion changed its theory cut");
    bool accepted = checked.status == MG_OK && observed == CETTA_RANKED_READY_V1 && candidate;
    if (accepted && c->footprint && !mg_footprint_union(c->footprint, &reads)) {
        mg_fail(&checked, MG_NOMEM, "authored conversion dependencies");
        accepted = false;
    }
    mg_footprint_free(&reads);
    if (accepted) {
        /* No constructed proposition leaves this equality check. */
        if (ST(c)->nodes == mark.nodes) mg_store_keep(ST(c), &mark);
        else if (!mg_store_release(ST(c), &mark))
            return mg_fail(c, MG_NOMEM, "release conversion intermediates"), c->status;
        ++audit->agreed;
        ++audit->conversion_checked;
        audit->conversion_steps += receiver.steps;
        c->deltas += checked.deltas;
        *equal = true;
        return MG_OK;
    }
    (void)mg_store_release(ST(c), &mark);
    if (checked.status != MG_OK) return mg_fail(c, checked.status, checked.reason), c->status;
    if (mg_comparison_interrupted(&source)) return mg_fail(c, MG_INTERRUPTED, "authored conversion"), c->status;
    if (observed != CETTA_RANKED_READY_V1 && observed != CETTA_RANKED_UNAVAILABLE_V1)
        return mg_fail(c, mg_comparison_status(observed), "authored conversion"), c->status;
    MgStatus status = conv_baseline(c, a, b, equal);
    if (observed == CETTA_RANKED_UNAVAILABLE_V1) {
        ++audit->deferred;
    } else if (status == MG_OK) {
        if (*equal) return mg_fail(c, MG_REFUSED, "authored/reference conversion disagreement"), c->status;
        ++audit->agreed;
    }
    return status;
}

static bool receive_head(void *raw, const CettaRankedHeadStepV1 *steps, size_t count, uint64_t work) {
    EvidenceReceiver *receiver = raw;
    if (!begin_receipt(receiver, work)) return false;
    receiver->paid = true;
    receiver->steps = count;
    return live(receiver->check, work) && mg_replay_head_proposal(receiver->check, receiver->ctx,
                                      receiver->source, steps, count, &receiver->head) == MG_OK;
}

static MgTm *authored_whnf(MgCheck *c, MgCtx *ctx, MgTm *term) {
    MgAuthoredComparison *audit = c->env.theory->authored;
    if (!audit || !mg_authored_has_head(audit) ||
        (term->tag != MG_TM_AP && term->tag != MG_TM_TAP && term->tag != MG_TM_NAME))
        return mg_whnf(c, term);
    if (c->status != MG_OK) return NULL;
    uint64_t allowance = UINT64_MAX;
    if (c->budget && c->budget->work_limit) {
        if (c->budget->work_used >= c->budget->work_limit)
            return mg_fail(c, MG_EXHAUSTED, "authored head budget"), NULL;
        allowance = c->budget->work_limit - c->budget->work_used;
    }

    MgStoreMark mark;
    if (!mg_store_mark(ST(c), &mark)) return mg_fail(c, MG_NOMEM, "head receipt checkpoint"), NULL;
    uint64_t revision = c->env.theory->rev;
    bool closed = c->env.theory->closed;
    ++audit->head_calls;
    MgFootprint reads;
    mg_footprint_init(&reads);
    bool no_memory = false;
    MgCheck checked;
    mg_check_init(&checked, c->env, c->budget, c->footprint ? &reads : NULL);
    MgComparisonView source = {.env = c->env, .budget = c->budget,
        .footprint = checked.footprint, .no_memory = &no_memory};
    CettaRankedNamedViewV1 view = mg_comparison_named_view(&source);
    EvidenceReceiver receiver = {.check = &checked, .ctx = ctx, .source = term, .allowance = allowance};
    uint64_t work = 0;
    CettaRankedTermV1 root = {term, MG_VIEW_TM};
    CettaRankedStatusV1 observed;
    if (audit->streams && audit->streams->head)
        observed = audit->streams->head(&view, "Tm", root, allowance, receive_stream, &receiver, &work);
    else if (audit->named)
        observed = audit->named->head(&view, "Tm", root, allowance, receive_head, &receiver, &work);
    else observed = audit->head->observe(&view.storage, "Tm", root, allowance, receive_head, &receiver, &work);
    finish_evidence(&receiver, observed, work, no_memory, &audit->head_work);
    if (c->env.theory->rev != revision || c->env.theory->closed != closed)
        mg_fail(&checked, MG_CONFLICT, "authored head changed its theory cut");
    if (checked.status == MG_OK && observed == CETTA_RANKED_READY_V1) {
        if (!receiver.paid || !receiver.head) mg_fail(&checked, MG_MALFORMED, "authored head result has no receipt");
        else if (c->footprint && !mg_footprint_union(c->footprint, &reads))
            mg_fail(&checked, MG_NOMEM, "authored head dependencies");
    }
    mg_footprint_free(&reads);
    if (checked.status == MG_OK && observed == CETTA_RANKED_READY_V1) {
        mg_store_keep(ST(c), &mark);
        audit->head_steps += receiver.steps;
        c->deltas += checked.deltas;
        return receiver.head;
    }
    (void)mg_store_release(ST(c), &mark);
    if (checked.status != MG_OK) return mg_fail(c, checked.status, checked.reason), NULL;
    if (mg_comparison_interrupted(&source)) return mg_fail(c, MG_INTERRUPTED, "authored head comparison"), NULL;
    if (observed != CETTA_RANKED_UNAVAILABLE_V1)
        return mg_fail(c, mg_comparison_status(observed), "authored head comparison"), NULL;
    ++audit->head_deferred;
    return mg_whnf(c, term);
}

/* ── lazy proof-tree inference ────────────────────────────────────────── */

typedef struct {
    const MgPf *pf;
    const MgCtx *ctx;
    MgTm *prop;
    uint64_t address;   /* recorded row, when recording */
} LazySlot;

typedef struct {
    LazySlot *slots;
    uint32_t cap, len;
    bool frozen;
} LazyMemo;

static uint32_t lazy_hash(const MgPf *pf, const MgCtx *ctx) {
    uint64_t h = (uint64_t)(uintptr_t)pf * UINT64_C(0x9e3779b97f4a7c15) ^
                 (uint64_t)(uintptr_t)ctx * UINT64_C(0xc2b2ae3d27d4eb4f);
    h ^= h >> 31;
    return (uint32_t)h;
}

static const LazySlot *lazy_get(const LazyMemo *m, const MgPf *pf, const MgCtx *ctx) {
    if (!m->cap)
        return NULL;
    for (uint32_t i = lazy_hash(pf, ctx) & (m->cap - 1u);; i = (i + 1u) & (m->cap - 1u)) {
        if (!m->slots[i].pf)
            return NULL;
        if (m->slots[i].pf == pf && m->slots[i].ctx == ctx)
            return &m->slots[i];
    }
}

/* With a recorder the memo is required (a node's row address is found
 * through it): a failed growth is then a resource stop, not a skip. */
static bool lazy_put(LazyMemo *m, const MgPf *pf, const MgCtx *ctx, MgTm *prop,
                     uint64_t address) {
    if (m->frozen)
        return false;
    if ((m->len + 1u) * 2u > m->cap) {
        uint32_t cap = m->cap ? m->cap * 2u : 256u;
        LazySlot *slots = mg_sys_alloc(sizeof(LazySlot) * cap);
        if (!slots) {
            m->frozen = true;
            return false;
        }
        memset(slots, 0, sizeof(LazySlot) * cap);
        for (uint32_t j = 0; j < m->cap; ++j) {
            LazySlot e = m->slots[j];
            if (!e.pf)
                continue;
            uint32_t i = lazy_hash(e.pf, e.ctx) & (cap - 1u);
            while (slots[i].pf)
                i = (i + 1u) & (cap - 1u);
            slots[i] = e;
        }
        mg_sys_free(m->slots);
        m->slots = slots;
        m->cap = cap;
    }
    uint32_t i = lazy_hash(pf, ctx) & (m->cap - 1u);
    while (m->slots[i].pf)
        i = (i + 1u) & (m->cap - 1u);
    m->slots[i] = (LazySlot){pf, ctx, prop, address};
    ++m->len;
    return true;
}

typedef struct {
    MgCheck *c;
    LazyMemo memo;
    MgRowRecorder *recorder;   /* records each distinct step as a row */
} LazyRun;

static MgTm *lazy_refuse(MgCheck *c, const char *why) {
    mg_fail(c, MG_REFUSED, why);
    return NULL;
}

static MgTm *tmlist_nth(MgTmList *l, uint32_t i) {
    while (l && i) {
        l = l->tail;
        --i;
    }
    return l ? l->head : NULL;
}

#include "mg_prove.inc"

static MgTm *lazy_infer(LazyRun *run, MgCtx *ctx, MgPf *pf, uint64_t *addr) {
    MgCheck *c = run->c;
    const LazySlot *hit = lazy_get(&run->memo, pf, ctx);
    if (hit) {
        *addr = hit->address;
        return hit->prop;
    }
    if (!live(c, 1u))
        return NULL;
    if (++c->depth > c->depth_limit) {
        --c->depth;
        mg_fail(c, MG_CAPACITY, "proof depth");
        return NULL;
    }
    MgStore *s = ST(c);
    MgTm *r = NULL;
    /* the step as a row: its witness and its premises' rows */
    MgWitness w;
    memset(&w, 0, sizeof(w));
    uint64_t parents[2] = {0, 0};
    uint32_t nparents = 0;
    if (c->procedure && !run->recorder && pf->tag && pf->tag <= MG_PF_TPLAM) {
        ProofQuestion goal = {run, pf, 0, NULL};
        r = theorem_answer(&goal, ctx, c->procedure->answers[MI_PF+pf->tag-1]);
    } else switch (pf->tag) {
    case MG_PF_GPA:
        lazy_refuse(c, "automation placeholder is not a proof");
        break;
    case MG_PF_HYP:
        w.rule = MG_RULE_HYP;
        w.index = pf->n;
        r = tmlist_nth(ctx->hyps, pf->n);
        if (!r)
            lazy_refuse(c, "no such hypothesis");
        break;
    case MG_PF_KNOWN: {
        w.rule = MG_RULE_KNOWN;
        w.name = pf->n;
        const MgDecl *d = mg_env_lookup(c, pf->n, MG_NS_KNOWN);
        r = d ? d->prop : lazy_refuse(c, "unknown proposition");
        break;
    }
    case MG_PF_TMAP: {
        MgTm *q = lazy_infer(run, ctx, pf->p, &parents[0]);
        nparents = 1;
        MgTm *h = q ? authored_whnf(c, ctx, q) : NULL;
        if (!h)
            break;
        if (h->tag != MG_TM_ALL) {
            lazy_refuse(c, "term application needs a quantified premise");
            break;
        }
        MgTp *actual = mg_infer(c, ctx->depth, ctx->terms, pf->t);
        if (!actual)
            break;
        if (actual != h->tp) {
            lazy_refuse(c, "term argument has the wrong type");
            break;
        }
        w.rule = MG_RULE_TERM_APP;
        w.arg = pf->t;
        w.type = h->tp;
        w.body = h->f;
        r = mg_tm_instantiate(c, h->f, 0, pf->t);
        break;
    }
    case MG_PF_PFAP: {
        MgTm *q = lazy_infer(run, ctx, pf->p, &parents[0]);
        MgTm *h = q ? authored_whnf(c, ctx, q) : NULL;
        if (!h)
            break;
        if (h->tag != MG_TM_IMP) {
            lazy_refuse(c, "proof application needs an implication premise");
            break;
        }
        MgTm *arg = lazy_infer(run, ctx, pf->q, &parents[1]);
        nparents = 2;
        if (!arg)
            break;
        bool same = false;
        if (mg_conv_scoped(c, ctx, arg, h->f, &same) != MG_OK)
            break;
        if (!same) {
            lazy_refuse(c, "premise judgment does not match the rule");
            break;
        }
        w.rule = MG_RULE_PROOF_APP;
        w.domain = h->f;
        r = h->x;
        break;
    }
    case MG_PF_TLAM: {
        if (!mg_tp_plain_wf(pf->tp, ctx->depth)) {
            lazy_refuse(c, "ill-formed quantifier type");
            break;
        }
        MgTpList *terms = mg_tplist_cons(s, pf->tp, ctx->terms);
        MgTmList *hyps = ctx->hyps ? mg_tmlist_shift1(c, ctx->hyps) : NULL;
        MgCtx *inner = terms && (!ctx->hyps || hyps) ? mg_ctx(s, ctx->depth, terms, hyps) : NULL;
        if (!inner) {
            if (c->status == MG_OK)
                mg_fail(c, MG_NOMEM, "allocation");
            break;
        }
        MgTm *q = lazy_infer(run, inner, pf->p, &parents[0]);
        nparents = 1;
        w.rule = MG_RULE_TERM_LAM;
        w.type = pf->tp;
        r = q ? mg_tm_all(s, pf->tp, q) : NULL;
        if (q && !r)
            mg_fail(c, MG_NOMEM, "allocation");
        break;
    }
    case MG_PF_PLAM: {
        MgTp *type = mg_infer(c, ctx->depth, ctx->terms, pf->t);
        if (!type)
            break;
        if (type != s->tp_prop) {
            lazy_refuse(c, "discharged hypothesis is not a proposition");
            break;
        }
        MgTmList *hyps = mg_tmlist_cons(s, pf->t, ctx->hyps);
        MgCtx *inner = hyps ? mg_ctx(s, ctx->depth, ctx->terms, hyps) : NULL;
        if (!inner) {
            mg_fail(c, MG_NOMEM, "allocation");
            break;
        }
        MgTm *q = lazy_infer(run, inner, pf->p, &parents[0]);
        nparents = 1;
        w.rule = MG_RULE_PROOF_LAM;
        w.source = pf->t;
        r = q ? mg_tm_imp(s, pf->t, q) : NULL;
        if (q && !r)
            mg_fail(c, MG_NOMEM, "allocation");
        break;
    }
    case MG_PF_TPAP: {
        if (!mg_tp_plain_wf(pf->tp, ctx->depth)) {
            lazy_refuse(c, "ill-formed type argument");
            break;
        }
        MgTm *q = lazy_infer(run, ctx, pf->p, &parents[0]);
        nparents = 1;
        MgTm *h = q ? authored_whnf(c, ctx, q) : NULL;
        if (!h)
            break;
        if (h->tag != MG_TM_TALL) {
            lazy_refuse(c, "type application needs a type-quantified premise");
            break;
        }
        w.rule = MG_RULE_TYPE_APP;
        w.type = pf->tp;
        w.body = h->f;
        r = mg_tm_tinstantiate(c, h->f, 0, pf->tp);
        break;
    }
    case MG_PF_TPLAM: {
        if (ctx->terms || ctx->hyps) {
            lazy_refuse(c, "type generalization needs empty term and hypothesis contexts");
            break;
        }
        if (ctx->depth == UINT32_MAX) {
            mg_fail(c, MG_CAPACITY, "type depth");
            break;
        }
        MgCtx *inner = mg_ctx(s, ctx->depth + 1u, NULL, NULL);
        if (!inner) {
            mg_fail(c, MG_NOMEM, "allocation");
            break;
        }
        MgTm *q = lazy_infer(run, inner, pf->p, &parents[0]);
        nparents = 1;
        w.rule = MG_RULE_TYPE_LAM;
        r = q ? mg_tm_tall(s, q) : NULL;
        if (q && !r)
            mg_fail(c, MG_NOMEM, "allocation");
        break;
    }
    default:
        mg_fail(c, MG_MALFORMED, "unknown proof constructor");
        break;
    }
    --c->depth;
    if (r && c->status == MG_OK) {
        uint64_t address = 0;
        if (run->recorder) {
            address = run->recorder->row(run->recorder->context, (MgJudgment){ctx, r}, &w,
                                         parents, nparents);
            if (address == UINT64_MAX) {
                mg_fail(c, MG_NOMEM, "evidence row");
                return NULL;
            }
        }
        if (!lazy_put(&run->memo, pf, ctx, r, address) && run->recorder) {
            mg_fail(c, MG_NOMEM, "allocation");
            return NULL;
        }
        *addr = address;
        return r;
    }
    if (c->status == MG_OK)
        mg_fail(c, MG_NOMEM, "allocation");
    return NULL;
}

/* ── formed judgments ─────────────────────────────────────────────────── */

bool mg_ctx_formed(MgCheck *c, MgCtx *ctx) {
    if (!ctx->hyps)
        return true;
    if (ctx->formed && ctx->formed_rev <= c->env.rev &&
        !mg_theory_withdrawn_between(c->env.theory, ctx->formed_rev, c->env.rev))
        return true;
    if (!hypotheses_formed(c, ctx, mg_infer)) return false;
    ctx->formed = true;
    ctx->formed_rev = c->env.rev;
    return true;
}

static bool proposition_formed(MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m, MgTermInference infer) {
    uint32_t entered = 0;
    bool ok = true;
    for (;;) {
        if (m->facts & MG_TM_HAS_TYPEREG) {
            if (m->tag == MG_TM_TALL) {
                /* closed in term variables (Protected) */
                m = m->f;
                ++depth;
                terms = NULL;
                continue;
            }
            if (m->tag == MG_TM_ALL) {
                if (!mg_tp_plain_wf(m->tp, depth)) {
                    ok = mg_fail(c, MG_REFUSED, "ill-formed quantifier type");
                    break;
                }
                terms = mg_tplist_cons(ST(c), m->tp, terms);
                if (!terms) {
                    ok = mg_fail(c, MG_NOMEM, "allocation");
                    break;
                }
                m = m->f;
                continue;
            }
            if (m->tag == MG_TM_IMP) {
                if (++c->depth > c->depth_limit) {
                    --c->depth;
                    ok = mg_fail(c, MG_CAPACITY, "proposition depth");
                    break;
                }
                ++entered;
                if (!proposition_formed(c, depth, terms, m->f, infer)) {
                    ok = false;
                    break;
                }
                m = m->x;
                continue;
            }
        }
        MgTp *t = infer(c, depth, terms, m);
        if (!t)
            ok = false;
        else if (t != ST(c)->tp_prop)
            ok = mg_fail(c, MG_REFUSED, "not a proposition");
        break;
    }
    c->depth -= entered;
    return ok && c->status == MG_OK;
}

bool mg_prop_formed(MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m) {
    return proposition_formed(c, depth, terms, m, mg_infer);
}

MgStatus mg_ctx_conv(MgCheck *c, MgCtx *a, MgCtx *b, bool *same) {
    *same = a == b;
    if (*same || a->depth != b->depth || a->terms != b->terms)
        return c->status;
    MgTmList *x = a->hyps, *y = b->hyps;
    while (x != y) {
        if (!x || !y)
            return c->status;   /* different lengths */
        bool equal = x->head == y->head;
        if (!equal && mg_conv(c, x->head, y->head, &equal) != MG_OK)
            return c->status;
        if (!equal)
            return c->status;
        x = x->tail;
        y = y->tail;
    }
    *same = true;
    return c->status;
}

/* ── lazy LCF steps ───────────────────────────────────────────────────── */

/* Whether two terms are convertible, failing the check when undecided. */
static bool lazy_same(MgCheck *c, MgTm *a, MgTm *b, bool *same) {
    *same = a == b;
    return *same || mg_conv(c, a, b, same) == MG_OK;
}

/* A stated operand is typed before it is converted (see mg_ctx_formed). */
static bool lazy_stated(MgCheck *c, const MgCtx *ctx, MgTm *m) {
    return mg_prop_formed(c, ctx->depth, ctx->terms, m);
}

/* Context.termBinder inverted: the hypotheses without the generalized
 * variable.  The reference rule sees normal forms; a source-form
 * hypothesis can mention the variable while its normal form does not, so
 * exactly such a hypothesis is normalized (it is formed, so this ends). */
static MgTmList *lazy_unshift(MgCheck *c, MgTmList *hyps) {
    bool dependent = false;
    for (MgTmList *l = hyps; l && !dependent; l = l->tail)
        dependent = mg_tm_free_db(l->head, 0);
    if (!dependent)
        return mg_tmlist_unshift1(c, hyps);
    uint32_t n = mg_tmlist_len(hyps), k = 0;
    MgTm **items = mg_sys_alloc(sizeof(MgTm *) * n);
    if (!items) {
        mg_fail(c, MG_NOMEM, "allocation");
        return NULL;
    }
    for (MgTmList *l = hyps; l; l = l->tail) {
        MgTm *h = l->head;
        if (mg_tm_free_db(h, 0)) {
            h = mg_tm_normalize(c, h);
            if (h && mg_tm_free_db(h, 0)) {
                mg_fail(c, MG_REFUSED, "hypothesis depends on the generalized variable");
                h = NULL;
            }
        }
        MgTm *shifted = h ? mg_tm_shift(c, h, 0, -1) : NULL;
        if (!shifted)
            break;
        items[k++] = shifted;
    }
    MgTmList *r = NULL;
    for (uint32_t i = k; k == n && i > 0u; --i)
        if (!(r = mg_tmlist_cons(ST(c), items[i - 1u], r)))
            break;
    mg_sys_free(items);
    if (!r && c->status == MG_OK)
        mg_fail(c, MG_NOMEM, "allocation");
    return c->status == MG_OK ? r : NULL;
}

MgStatus mg_step_lazy(MgCheck *c, MgWitness *w, MgCtx *ctx,
                      const MgJudgment *p, uint32_t count, MgJudgment *out) {
    for (uint32_t i = 0; i < count; ++i)
        if (!mg_judgment_safe(p[i])) {
            mg_fail(c, MG_MALFORMED, "premise outside the protected fragment");
            return MG_MALFORMED;
        }
    if (ctx && !ctx->safe) {
        mg_fail(c, MG_MALFORMED, "context outside the protected fragment");
        return MG_MALFORMED;
    }
    /* Stated operands must be protected; omitted ones are filled from the
     * premises (and are then protected with them). */
    if ((w->arg && !mg_tm_protected(w->arg)) || (w->body && !mg_tm_protected(w->body)) ||
        (w->domain && !mg_tm_protected(w->domain)) ||
        (w->source && !mg_tm_protected(w->source))) {
        mg_fail(c, MG_MALFORMED, "operand outside the protected fragment");
        return MG_MALFORMED;
    }
    if (!live(c, 1u))
        return c->status;
    MgStore *s = ST(c);
    MgJudgment r = {NULL, NULL};
    bool same = false;
    switch (w->rule) {
    case MG_RULE_HYP:
        if (count != 0u || !ctx) {
            lazy_refuse(c, "hypothesis takes no premises");
            break;
        }
        if (!mg_ctx_formed(c, ctx))
            break;
        r = (MgJudgment){ctx, tmlist_nth(ctx->hyps, w->index)};
        if (!r.prop)
            lazy_refuse(c, "no such hypothesis");
        break;
    case MG_RULE_KNOWN: {
        if (count != 0u || !ctx) {
            lazy_refuse(c, "known proposition takes no premises");
            break;
        }
        const MgDecl *d = mg_env_lookup(c, w->name, MG_NS_KNOWN);
        if (!d) {
            lazy_refuse(c, "unknown proposition");
            break;
        }
        if (!mg_ctx_formed(c, ctx))
            break;
        r = (MgJudgment){ctx, d->prop};
        break;
    }
    case MG_RULE_TERM_APP: {
        if (count != 1u) {
            lazy_refuse(c, "term application needs one premise");
            break;
        }
        MgTm *q = authored_whnf(c, p[0].ctx, p[0].prop);
        if (!q)
            break;
        if (q->tag != MG_TM_ALL) {
            lazy_refuse(c, "term application needs a quantified premise");
            break;
        }
        if (!w->arg) {
            mg_fail(c, MG_MALFORMED, "term application needs an argument");
            break;
        }
        MgTp *actual = mg_infer(c, p[0].ctx->depth, p[0].ctx->terms, w->arg);
        if (!actual)
            break;
        if (actual != q->tp) {
            lazy_refuse(c, "term argument has the wrong type");
            break;
        }
        if (w->type && w->type != q->tp) {
            lazy_refuse(c, "the stated domain is not the premise's");
            break;
        }
        if (w->body && w->body != q->f) {
            MgTm *stated = mg_tm_all(s, q->tp, w->body);
            if (!stated) {
                mg_fail(c, MG_NOMEM, "allocation");
                break;
            }
            if (!lazy_stated(c, p[0].ctx, stated) || !lazy_same(c, stated, p[0].prop, &same))
                break;
            if (!same) {
                lazy_refuse(c, "the stated body is not the premise's");
                break;
            }
        } else {
            w->body = q->f;
        }
        w->type = q->tp;
        MgTm *instance = mg_tm_instantiate(c, w->body, 0, w->arg);
        if (instance)
            r = (MgJudgment){p[0].ctx, instance};
        break;
    }
    case MG_RULE_PROOF_APP: {
        if (count != 2u) {
            lazy_refuse(c, "proof application needs two premises");
            break;
        }
        if (mg_ctx_conv(c, p[0].ctx, p[1].ctx, &same) != MG_OK)
            break;
        if (!same) {
            lazy_refuse(c, "premise judgment does not match the rule");
            break;
        }
        MgTm *q = authored_whnf(c, p[0].ctx, p[0].prop);
        if (!q)
            break;
        if (q->tag != MG_TM_IMP) {
            lazy_refuse(c, "proof application needs an implication premise");
            break;
        }
        if (!lazy_same(c, p[1].prop, q->f, &same))
            break;
        if (!same) {
            lazy_refuse(c, "premise judgment does not match the rule");
            break;
        }
        if (w->domain && w->domain != q->f) {
            if (!lazy_stated(c, p[0].ctx, w->domain) || !lazy_same(c, w->domain, q->f, &same))
                break;
            if (!same) {
                lazy_refuse(c, "the stated domain is not the premise's");
                break;
            }
        } else {
            w->domain = q->f;
        }
        r = (MgJudgment){p[0].ctx, q->x};
        break;
    }
    case MG_RULE_PROOF_LAM: {
        if (count != 1u) {
            lazy_refuse(c, "discharge needs one premise");
            break;
        }
        MgCtx *inner = p[0].ctx;
        if (!inner->hyps) {
            lazy_refuse(c, "premise has no hypothesis to discharge");
            break;
        }
        MgCtx *outer = mg_ctx(s, inner->depth, inner->terms, inner->hyps->tail);
        if (!outer) {
            mg_fail(c, MG_NOMEM, "allocation");
            break;
        }
        /* As the reference rule does, whether or not a source is stated:
         * the discharged hypothesis must be a proposition (a context given
         * as data might hold anything). */
        if (!w->source)
            w->source = inner->hyps->head;
        MgTp *type = mg_infer(c, outer->depth, outer->terms, w->source);
        if (!type)
            break;
        if (type != s->tp_prop) {
            lazy_refuse(c, "discharged hypothesis is not a proposition");
            break;
        }
        if (!lazy_same(c, w->source, inner->hyps->head, &same))
            break;
        if (!same) {
            lazy_refuse(c, "discharged hypothesis does not match");
            break;
        }
        MgTm *imp = mg_tm_imp(s, inner->hyps->head, p[0].prop);
        if (!imp)
            mg_fail(c, MG_NOMEM, "allocation");
        else
            r = (MgJudgment){outer, imp};
        break;
    }
    case MG_RULE_TYPE_APP: {
        if (count != 1u) {
            lazy_refuse(c, "type application needs one premise");
            break;
        }
        MgTm *q = authored_whnf(c, p[0].ctx, p[0].prop);
        if (!q)
            break;
        if (q->tag != MG_TM_TALL) {
            lazy_refuse(c, "type application needs a type-quantified premise");
            break;
        }
        if (!w->type) {
            mg_fail(c, MG_MALFORMED, "type application needs a type");
            break;
        }
        if (!mg_tp_plain_wf(w->type,p[0].ctx->depth)) {
            lazy_refuse(c,"ill-formed type argument");
            break;
        }
        if (w->body && w->body != q->f) {
            MgTm *stated = mg_tm_tall(s, w->body);
            if (!stated) {
                mg_fail(c, MG_NOMEM, "allocation");
                break;
            }
            if (!lazy_stated(c, p[0].ctx, stated) || !lazy_same(c, stated, p[0].prop, &same))
                break;
            if (!same) {
                lazy_refuse(c, "the stated body is not the premise's");
                break;
            }
        } else {
            w->body = q->f;
        }
        MgTm *instance = mg_tm_tinstantiate(c, w->body, 0, w->type);
        if (instance)
            r = (MgJudgment){p[0].ctx, instance};
        break;
    }
    case MG_RULE_TERM_LAM: {
        if (count != 1u) {
            lazy_refuse(c, "generalization needs one premise");
            break;
        }
        MgCtx *inner = p[0].ctx;
        if (!inner->terms) {
            lazy_refuse(c, "premise does not bind a term variable");
            break;
        }
        if (!w->type)
            w->type = inner->terms->head;
        if (inner->terms->head != w->type) {
            lazy_refuse(c, "premise does not bind a variable of this type");
            break;
        }
        MgTmList *hyps = inner->hyps ? lazy_unshift(c, inner->hyps) : NULL;
        if (inner->hyps && !hyps)
            break;
        if (!mg_tp_plain_wf(w->type, inner->depth)) {
            lazy_refuse(c, "ill-formed quantifier type");
            break;
        }
        MgCtx *outer = mg_ctx(s, inner->depth, inner->terms->tail, hyps);
        MgTm *all = outer ? mg_tm_all(s, w->type, p[0].prop) : NULL;
        if (!all)
            mg_fail(c, MG_NOMEM, "allocation");
        else
            r = (MgJudgment){outer, all};
        break;
    }
    case MG_RULE_TYPE_LAM:
        /* Structural: no proposition or hypothesis is compared, so the
         * reference rule decides it exactly as after normalization. */
        return mg_step(c, w, ctx, p, count, out);
    default:
        mg_fail(c, MG_MALFORMED, "unknown rule");
        break;
    }
    if (c->status != MG_OK)
        return c->status;
    if (!r.prop) {
        mg_fail(c, MG_NOMEM, "allocation");
        return MG_NOMEM;
    }
    /* The invariant is preserved by every rule (SourceProofInvariant), and
     * the filled witness is a complete row witness. */
    if (!mg_judgment_safe(r) || !mg_witness_safe(w)) {
        mg_fail(c, MG_REFUSED, "internal: protected invariant violated");
        return MG_REFUSED;
    }
    *out = r;
    return MG_OK;
}

MgStatus mg_infer_proof_lazy(MgCheck *c, MgCtx *ctx, MgPf *proof, MgTm **prop) {
    *prop = NULL;
    if (!ctx || !proof)
        return MG_MALFORMED;
    if (!ctx->safe || !proof->payload_protected) {
        mg_fail(c, MG_MALFORMED, "proof outside the protected fragment");
        return MG_MALFORMED;
    }
    MgTheory *t = c->env.theory;
    if (t->kernel_mode == MG_KERNEL_COMPILED) {
        MgCkState *ck = mg_ck_for_theory(t);
        if (!ck)
            return mg_fail(c, MG_NOMEM, "compiled kernel state"), MG_NOMEM;
        return mg_ck_infer_proof(ck, c, ctx, proof, false, prop);
    }
    if (t->kernel_mode == MG_KERNEL_TCALC_BINDER) {
        MgBkState *bk = mg_bk_for_theory(t);
        if (!bk)
            return mg_fail(c, MG_NOMEM, "binder kernel state"), MG_NOMEM;
        return mg_bk_infer_proof(bk, c, ctx, proof, prop);
    }
    if (t->kernel_mode == MG_KERNEL_PAPER) {
        MgPkState *pk = mg_pk_for_theory(t);
        if (!pk)
            return mg_fail(c, MG_NOMEM, "paper kernel state"), MG_NOMEM;
        return mg_pk_infer_proof(pk, c, ctx, proof, prop);
    }
    if (!mg_ctx_formed(c, ctx))
        return c->status;
    LazyRun run = {.c = c};
    uint64_t root = 0;
    MgTm *r = lazy_infer(&run, ctx, proof, &root);
    mg_sys_free(run.memo.slots);
    if (!r)
        return c->status == MG_OK ? MG_NOMEM : c->status;
    *prop = r;
    return MG_OK;
}

MgStatus mg_infer_proof_lazy_recorded(MgCheck *c, MgCtx *ctx, MgPf *proof,
                                      MgRowRecorder *recorder, MgTm **prop,
                                      uint64_t *root) {
    *prop = NULL;
    if (!ctx || !proof)
        return MG_MALFORMED;
    if (!ctx->safe || !proof->payload_protected) {
        mg_fail(c, MG_MALFORMED, "proof outside the protected fragment");
        return MG_MALFORMED;
    }
    if (!mg_ctx_formed(c, ctx))
        return c->status;
    LazyRun run = {.c = c, .recorder = recorder};
    uint64_t address = 0;
    MgTm *r = lazy_infer(&run, ctx, proof, &address);
    mg_sys_free(run.memo.slots);
    if (!r)
        return c->status == MG_OK ? MG_NOMEM : c->status;
    *prop = r;
    if (root)
        *root = address;
    return MG_OK;
}
