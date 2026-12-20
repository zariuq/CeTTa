#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "mg_core.h"
#include "mg_compiled_kernel.h"
#include "mg_binder_kernel.h"
#include "mg_paper_kernel.h"
#include "mg_profiles.h"
#include "mg_library.h"
#include "mg_hash.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * Theory lineages, ordered admission and atomic commits.
 *
 * NativeAdmission.admit / SourceAdmission.admit decide each item against an
 * immutable snapshot.  A commit reserves every allocation first (the
 * declaration record, its index slot, its dependency footprint), then
 * re-validates the captured revision and the current permission, and only
 * then mutates: the live state after any non-OK outcome equals the live
 * state before (NativePublication.failed_commit_unchanged).
 *
 * Callers hold t->lock around every function taking a live theory.
 */

static _Atomic uint64_t g_theory_identity = 1u;

static char *dup_text(const char *text) {
    if (!text)
        return NULL;
    size_t n = strlen(text);
    char *copy = mg_sys_alloc(n + 1u);
    if (copy)
        memcpy(copy, text, n + 1u);
    return copy;
}

void mg_known_deps_free(MgKnownDeps *deps) {
    if (!deps)
        return;
    mg_sys_free(deps->axioms);
    mg_sys_free(deps->holes);
    deps->axioms = NULL;
    deps->axiom_count = 0u;
    deps->holes = NULL;
    deps->hole_count = 0u;
}

static void decl_free(MgDecl *d) {
    if (!d)
        return;
    mg_evidence_destroy(d->evidence);
    mg_footprint_free(&d->deps);
    mg_sys_free(d->known_axioms);
    mg_sys_free(d->known_holes);
    mg_sys_free(d->fill_axioms);
    mg_sys_free(d->fill_holes);
    mg_sys_free(d->source_name);
    for (uint32_t i = 0; i < d->also_len; ++i)
        mg_sys_free(d->also_named[i]);
    mg_sys_free(d->also_named);
    mg_sys_free(d->origin);
    mg_sys_free(d);
}

bool mg_decl_named(const MgDecl *d, const char *source_name) {
    if (!source_name)
        return false;
    if (d->source_name && strcmp(d->source_name, source_name) == 0)
        return true;
    for (uint32_t i = 0; i < d->also_len; ++i)
        if (strcmp(d->also_named[i], source_name) == 0)
            return true;
    return false;
}

bool mg_decl_also_named(const MgDecl *d, const char *source_name) {
    MgDecl *w = (MgDecl *)d;
    if (!source_name || mg_decl_named(d, source_name))
        return true;
    char *copy = dup_text(source_name);
    char **grown = copy ? mg_sys_realloc(w->also_named, sizeof(char *) * ((size_t)w->also_len + 1u)) : NULL;
    if (!grown) {
        mg_sys_free(copy);
        return false;
    }
    grown[w->also_len++] = copy;
    w->also_named = grown;
    return true;
}

static void theory_free(MgTheory *t) {
    cetta_proof_programs_close(&t->programs);
    mg_ck_free(t->ck);
    t->ck = NULL;
    mg_bk_free(t->bk);
    t->bk = NULL;
    mg_pk_free(t->pk);
    t->pk = NULL;
    for (uint64_t i = 0; i < t->decl_len; ++i)
        decl_free(t->decls[i]);
    mg_sys_free(t->decls);
    mg_sys_free(t->fills);
    mg_sys_free(t->withdrawals);
    mg_sys_free(t->assoc);
    mg_sys_free(t->prims);
    mg_sys_free(t->prim_names);
    mg_sys_free(t->revision_label);
    mg_store_free(&t->store);
    pthread_mutex_destroy(&t->lock);
    mg_sys_free(t);
}

/* A document can return a live theory. Move the procedures with it so
 * subsequent theorem operations observe the same choice of engines. */
void mg_theory_take_programs(MgTheory *t, CettaProofPrograms *programs) {
    if (!programs || !programs->primary.engine) return;
    t->programs = *programs;
    *programs = (CettaProofPrograms){0};
    t->kernel_mode = MG_KERNEL_NATIVE_ORACLE;
    t->procedure = t->programs.primary.terms ? &t->programs.primary : NULL;
    t->peer = t->programs.peer.terms ? &t->programs.peer : NULL;
    t->compare_proofs = t->programs.peer.engine != CETTA_ENGINE_AUTO;
}

MgTheory *mg_theory_new(MgProfileTag profile, const char *revision_label,
                        MgStatus *status) {
    MgStatus ignored;
    if (!status)
        status = &ignored;
    const MgProfileSpec *spec = mg_profile_spec(profile);
    if (!spec) {
        *status = MG_MALFORMED;
        return NULL;
    }
    MgTheory *t = mg_sys_alloc(sizeof(*t));
    if (!t) {
        *status = MG_NOMEM;
        return NULL;
    }
    memset(t, 0, sizeof(*t));
    t->kernel_mode = (MgKernelMode)rc_kernel_mode_of(CETTA_CHECK_KERNEL_MG);
    if (pthread_mutex_init(&t->lock, NULL) != 0) {
        mg_sys_free(t);
        *status = MG_NOMEM;
        return NULL;
    }
    if (!mg_store_init(&t->store)) {
        pthread_mutex_destroy(&t->lock);
        mg_sys_free(t);
        *status = MG_NOMEM;
        return NULL;
    }
    atomic_init(&t->holders, 1u);
    t->identity = atomic_fetch_add(&g_theory_identity, 1u);
    t->profile = profile;
    t->publication_permitted = true;
    t->revision_label = dup_text(revision_label ? revision_label : "native");
    uint32_t prim_len = 0;
    for (uint32_t i = 0; i < spec->prim_count; ++i)
        if (spec->prims[i].index + 1u > prim_len)
            prim_len = spec->prims[i].index + 1u;
    if (prim_len) {
        t->prims = mg_sys_alloc(sizeof(MgTp *) * prim_len);
        t->prim_names = mg_sys_alloc(sizeof(char *) * prim_len);
    }
    if (!t->revision_label || (prim_len && (!t->prims || !t->prim_names))) {
        theory_free(t);
        *status = MG_NOMEM;
        return NULL;
    }
    if (prim_len) {
        memset(t->prims, 0, sizeof(MgTp *) * prim_len);
        memset(t->prim_names, 0, sizeof(char *) * prim_len);
    }
    t->prim_len = prim_len;
    for (uint32_t i = 0; i < spec->prim_count; ++i) {
        const MgPrimSpec *p = &spec->prims[i];
        MgTp *type = mg_profile_parse_type(&t->store, p->type, p->type_variables);
        if (!type) {
            theory_free(t);
            *status = MG_NOMEM;
            return NULL;
        }
        t->prims[p->index] = type;
        t->prim_names[p->index] = (char *)p->name;
    }
    t->reserved = spec->reserved;
    t->reserved_len = spec->reserved_count;
    *status = MG_OK;
    return t;
}

void mg_theory_retain(MgTheory *t) {
    if (t)
        atomic_fetch_add(&t->holders, 1u);
}

void mg_theory_release(MgTheory *t) {
    if (t && atomic_fetch_sub(&t->holders, 1u) == 1u)
        theory_free(t);
}

MgEnv mg_theory_snapshot(MgTheory *t) {
    return (MgEnv){t, t->rev};
}

bool mg_theory_withdrawn_between(const MgTheory *t, uint64_t after,
                                 uint64_t upto) {
    for (uint32_t i = 0; i < t->withdrawal_len; ++i)
        if (t->withdrawals[i] > after && t->withdrawals[i] <= upto)
            return true;
    return false;
}

static bool name_reserved(const MgTheory *t, uint32_t name) {
    const MgName *n = mg_name_get(&t->store, name);
    for (uint32_t i = 0; n && i < t->reserved_len; ++i)
        if (strcmp(n->text, t->reserved[i]) == 0)
            return true;
    return false;
}

bool mg_theory_name_fresh(const MgTheory *t, uint32_t name, MgNamespace ns) {
    const MgName *n = mg_name_get(&t->store, name);
    return n && !n->decl[ns] && !name_reserved(t, name);
}

uint64_t mg_theory_live_decls(const MgTheory *t, MgEnv env) {
    uint64_t live = 0;
    for (uint64_t i = 0; i < t->decl_len; ++i)
        live += mg_env_decl_visible(env, t->decls[i]) ? 1u : 0u;
    return live;
}

/* ── associations (the selected authority) ────────────────────────────── */

static MgStatus add_association(MgTheory *t, uint32_t name, MgNamespace ns,
                                MgTp *type, MgTm *prop) {
    for (uint32_t i = 0; i < t->assoc_len; ++i) {
        MgAssociation *a = &t->assoc[i];
        if (a->name == name && a->ns == ns)
            return (a->type == type && a->prop == prop) ? MG_OK : MG_CONFLICT;
    }
    if (t->assoc_len == t->assoc_cap) {
        uint32_t cap = t->assoc_cap ? t->assoc_cap * 2u : 16u;
        MgAssociation *grown = mg_sys_realloc(t->assoc, sizeof(*grown) * cap);
        if (!grown)
            return MG_NOMEM;
        t->assoc = grown;
        t->assoc_cap = cap;
    }
    t->assoc[t->assoc_len++] = (MgAssociation){name, (uint8_t)ns, type, prop, false};
    return MG_OK;
}

MgStatus mg_theory_associate_parameter(MgTheory *t, uint32_t name, MgTp *type) {
    if (!name || !type || !mg_tp_poly_wf(type, 0))
        return MG_MALFORMED;
    return add_association(t, name, MG_NS_TERM, type, NULL);
}

MgStatus mg_theory_associate_known(MgTheory *t, uint32_t name, MgTm *prop) {
    if (!name || !prop)
        return MG_MALFORMED;
    return add_association(t, name, MG_NS_KNOWN, NULL, prop);
}

static bool associated(const MgTheory *t, uint32_t name, MgNamespace ns,
                       const MgTp *type, const MgTm *prop) {
    for (uint32_t i = 0; i < t->assoc_len; ++i) {
        const MgAssociation *a = &t->assoc[i];
        if (a->name == name && a->ns == ns && a->type == type && a->prop == prop)
            return true;
    }
    return false;
}

/* ── proof footprints ─────────────────────────────────────────────────── */

typedef struct {
    const MgPf **slots;
    uint32_t cap, len;
} PfSet;

static bool pfset_insert(PfSet *s, const MgPf *pf, bool *fresh) {
    if ((s->len + 1u) * 2u > s->cap) {
        uint32_t cap = s->cap ? s->cap * 2u : 64u;
        const MgPf **slots = mg_sys_alloc(sizeof(*slots) * cap);
        if (!slots)
            return false;
        memset(slots, 0, sizeof(*slots) * cap);
        for (uint32_t i = 0; i < s->cap; ++i) {
            const MgPf *x = s->slots[i];
            if (!x)
                continue;
            uint32_t j = (uint32_t)((uintptr_t)x >> 4) & (cap - 1u);
            while (slots[j])
                j = (j + 1u) & (cap - 1u);
            slots[j] = x;
        }
        mg_sys_free(s->slots);
        s->slots = slots;
        s->cap = cap;
    }
    uint32_t j = (uint32_t)((uintptr_t)pf >> 4) & (s->cap - 1u);
    while (s->slots[j]) {
        if (s->slots[j] == pf) {
            *fresh = false;
            return true;
        }
        j = (j + 1u) & (s->cap - 1u);
    }
    s->slots[j] = pf;
    ++s->len;
    *fresh = true;
    return true;
}

bool mg_footprint_add_proof(MgFootprint *f, const MgPf *root) {
    PfSet seen = {0};
    const MgPf **stack = NULL;
    uint32_t len = 0, cap = 0;
    bool ok = true;
#define PUSH(x) do { \
        if (len == cap) { \
            uint32_t nc = cap ? cap * 2u : 64u; \
            const MgPf **ns = mg_sys_realloc(stack, sizeof(*ns) * nc); \
            if (!ns) { ok = false; break; } \
            stack = ns; cap = nc; \
        } \
        stack[len++] = (x); \
    } while (0)
    PUSH(root);
    while (ok && len) {
        const MgPf *pf = stack[--len];
        bool fresh = false;
        if (!pfset_insert(&seen, pf, &fresh)) {
            ok = false;
            break;
        }
        if (!fresh)
            continue;
        if (pf->tag == MG_PF_KNOWN && !mg_footprint_add(f, pf->n, MG_NS_KNOWN))
            ok = false;
        if (pf->t && !mg_footprint_add_term(f, pf->t))
            ok = false;
        if (pf->p)
            PUSH(pf->p);
        if (pf->q)
            PUSH(pf->q);
    }
#undef PUSH
    mg_sys_free(stack);
    mg_sys_free(seen.slots);
    return ok && !f->nomem;
}

/* ── native transitive dependency computation (oracle + diff check) ───── */

typedef struct {
    uint32_t *v;
    uint32_t len, cap;
    bool nomem;
} U32Buf;

static int u32_cmp(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static bool u32buf_push(U32Buf *b, uint32_t id) {
    if (b->nomem)
        return false;
    if (b->len == b->cap) {
        uint32_t ncap = b->cap ? b->cap * 2u : 8u;
        uint32_t *nv = mg_sys_realloc(b->v, (size_t)ncap * sizeof(uint32_t));
        if (!nv) {
            b->nomem = true;
            return false;
        }
        b->v = nv;
        b->cap = ncap;
    }
    b->v[b->len++] = id;
    return true;
}

static void u32buf_sort_unique(U32Buf *b) {
    if (b->len <= 1u)
        return;
    qsort(b->v, b->len, sizeof(uint32_t), u32_cmp);
    uint32_t w = 1u;
    for (uint32_t r = 1u; r < b->len; ++r)
        if (b->v[r] != b->v[w - 1u])
            b->v[w++] = b->v[r];
    b->len = w;
}

static bool u32_sorted_has(const uint32_t *v, uint32_t len, uint32_t x) {
    uint32_t lo = 0u, hi = len;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        if (v[mid] == x)
            return true;
        if (v[mid] < x)
            lo = mid + 1u;
        else
            hi = mid;
    }
    return false;
}

static bool deps_equal(const MgKnownDeps *a, const MgKnownDeps *b) {
    if (a->axiom_count != b->axiom_count || a->hole_count != b->hole_count)
        return false;
    if (a->axiom_count &&
        memcmp(a->axioms, b->axioms, (size_t)a->axiom_count * sizeof(uint32_t)) != 0)
        return false;
    if (a->hole_count &&
        memcmp(a->holes, b->holes, (size_t)a->hole_count * sizeof(uint32_t)) != 0)
        return false;
    return true;
}

/* kernel.mg checked (src/checked.h) runs each check on the compiled kernel and on the native one,
 * which answers.  An undecided outcome on either side (a budget, an interruption, memory,
 * capacity) says nothing of the other's acceptance: the check is not covered. */
static bool mg_diff_covered(CettaCheckPoint point, MgStatus st_ck, MgStatus st_nat) {
    if (!mg_status_undecided(st_ck) && !mg_status_undecided(st_nat))
        return true;
    cetta_check_uncovered(CETTA_CHECK_KERNEL_MG, point, CETTA_CHECK_CAUSE_RESOURCE);
    return false;
}

static bool deps_copy(const MgKnownDeps *src, MgKnownDeps *dst) {
    memset(dst, 0, sizeof(*dst));
    if (src->axiom_count) {
        dst->axioms = mg_sys_alloc((size_t)src->axiom_count * sizeof(uint32_t));
        if (!dst->axioms)
            return false;
        memcpy(dst->axioms, src->axioms, (size_t)src->axiom_count * sizeof(uint32_t));
        dst->axiom_count = src->axiom_count;
    }
    if (src->hole_count) {
        dst->holes = mg_sys_alloc((size_t)src->hole_count * sizeof(uint32_t));
        if (!dst->holes) {
            mg_known_deps_free(dst);
            return false;
        }
        memcpy(dst->holes, src->holes, (size_t)src->hole_count * sizeof(uint32_t));
        dst->hole_count = src->hole_count;
    }
    return true;
}

/* Resolve known citations at the receiving snapshot. Following a filled
 * hole can expose further filled holes earlier or later in admission order. */
static MgStatus resolve_known_support(MgEnv env, const uint32_t *names, uint32_t count,
                                     MgKnownDeps *out) {
    *out = (MgKnownDeps){0};
    MgFootprint visited;
    mg_footprint_init(&visited);
    U32Buf pending = {0}, axioms = {0}, holes = {0};
    MgStatus status = MG_NOMEM;
    for (uint32_t i = 0; i < count; ++i) {
        if (!mg_env_lookup_quiet(env, names[i], MG_NS_KNOWN)) {
            status = MG_REFUSED;
            goto done;
        }
        if (!u32buf_push(&pending, names[i])) goto done;
    }
    while (pending.len) {
        uint32_t name = pending.v[--pending.len];
        if (mg_footprint_has(&visited, name, MG_NS_KNOWN)) continue;
        if (!mg_footprint_add(&visited, name, MG_NS_KNOWN)) goto done;
        const MgDecl *d = mg_env_lookup_quiet(env, name, MG_NS_KNOWN);
        if (!d || (d->kind == MG_DECL_HOLE && d->filled_rev > env.rev)) {
            if (!u32buf_push(&holes, name)) goto done;
        } else if (d->kind == MG_DECL_AXIOM) {
            if (!u32buf_push(&axioms, name)) goto done;
        } else {
            const bool filled = d->filled_rev <= env.rev;
            const uint32_t *ax = filled ? d->fill_axioms : d->known_axioms;
            const uint32_t *hs = filled ? d->fill_holes : d->known_holes;
            uint32_t nax = filled ? d->fill_axiom_count : d->known_axiom_count;
            uint32_t nhs = filled ? d->fill_hole_count : d->known_hole_count;
            for (uint32_t i = 0; i < nax; ++i)
                if (!u32buf_push(&axioms, ax[i])) goto done;
            for (uint32_t i = 0; i < nhs; ++i)
                if (!u32buf_push(&pending, hs[i])) goto done;
        }
    }
    u32buf_sort_unique(&axioms);
    u32buf_sort_unique(&holes);
    *out = (MgKnownDeps){
        .axioms = axioms.v, .axiom_count = axioms.len,
        .holes = holes.v, .hole_count = holes.len,
    };
    status = MG_OK;
done:
    if (status != MG_OK) {
        mg_sys_free(axioms.v);
        mg_sys_free(holes.v);
    }
    mg_sys_free(pending.v);
    mg_footprint_free(&visited);
    return status;
}

static MgStatus compute_proof_deps_native(MgEnv env, const MgPf *root, MgKnownDeps *out) {
    memset(out, 0, sizeof(*out));
    PfSet seen = {0};
    U32Buf citations = {0};
    const MgPf **stack = NULL;
    uint32_t len = 0u, cap = 0u;
    bool ok = true;
#define DPUSH(x) do { \
        if (len == cap) { \
            uint32_t nc = cap ? cap * 2u : 64u; \
            const MgPf **ns = mg_sys_realloc(stack, sizeof(*ns) * nc); \
            if (!ns) { ok = false; break; } \
            stack = ns; cap = nc; \
        } \
        stack[len++] = (x); \
    } while (0)
    DPUSH(root);
    while (ok && len) {
        const MgPf *pf = stack[--len];
        bool fresh = false;
        if (!pfset_insert(&seen, pf, &fresh)) {
            ok = false;
            break;
        }
        if (!fresh)
            continue;
        if (pf->tag == MG_PF_KNOWN && !u32buf_push(&citations, pf->n)) ok = false;
        if (pf->p)
            DPUSH(pf->p);
        if (pf->q)
            DPUSH(pf->q);
    }
#undef DPUSH
    mg_sys_free(stack);
    mg_sys_free(seen.slots);
    MgStatus status = ok ? resolve_known_support(env, citations.v, citations.len, out) : MG_NOMEM;
    mg_sys_free(citations.v);
    return status;
}

static MgStatus known_meta_native(MgEnv env, uint32_t name,
                                  MgKnownAuth *out_auth, MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    const MgDecl *d = mg_env_lookup_quiet(env, name, MG_NS_KNOWN);
    if (!d)
        return MG_REFUSED;
    if (out_auth) {
        if (d->kind == MG_DECL_AXIOM)
            *out_auth = MG_AUTH_AXIOM;
        else if (d->kind == MG_DECL_HOLE && d->filled_rev > env.rev)
            *out_auth = MG_AUTH_HOLE;
        else
            *out_auth = MG_AUTH_THM;
    }
    return out_deps ? resolve_known_support(env, &name, 1, out_deps) : MG_OK;
}

/* ── item checks ──────────────────────────────────────────────────────── */

/* SourceAdmission.ItemSafe, decided before any native admission check
 * (SourceAdmission.admit). */
static bool item_safe(const MgItem *item) {
    switch (item->kind) {
    case MG_ITEM_PARAMETER: return true;
    case MG_ITEM_DEFINITION: return item->body && mg_tm_protected(item->body);
    case MG_ITEM_KNOWN:
    case MG_ITEM_HOLE:
    case MG_ITEM_CONJECTURE: return item->prop && mg_tm_protected(item->prop);
    case MG_ITEM_FILL_HOLE: return item->proof && item->proof->payload_protected;
    case MG_ITEM_THEOREM:
        return item->prop && item->proof && mg_tm_protected(item->prop) &&
               item->proof->payload_protected;
    }
    return false;
}

static MgCkState *theory_ck(MgTheory *t) {
    return mg_ck_for_theory(t);
}

static MgStatus check_theorem_proof_native(MgCheck *c, MgTm *claim, MgPf *proof) {
    MgStore *s = &c->env.theory->store;
    if (c->env.theory->reference_conversion && !c->env.theory->authored) {
        MgTm *normal = mg_tm_normalize(c, claim);
        if (!normal)
            return c->status;
        MgJudgment j;
        MgStatus st = mg_infer_proof(c, s->ctx_empty, proof, &j);
        if (st != MG_OK)
            return st;
        if (j.prop != normal)
            return mg_fail(c, MG_REFUSED, "proof does not prove the stated proposition"),
                   MG_REFUSED;
        return MG_OK;
    }
    MgTm *proved = NULL;
    MgStatus st = mg_infer_proof_lazy(c, s->ctx_empty, proof, &proved);
    if (st != MG_OK)
        return st;
    bool same = false;
    st = mg_conv_scoped(c, s->ctx_empty, proved, claim, &same);
    if (st != MG_OK)
        return st;
    if (!same)
        return mg_fail(c, MG_REFUSED, "proof does not prove the stated proposition"),
               MG_REFUSED;
    return MG_OK;
}

/* A proof procedure records its actual uses of known propositions. The
 * native traversal supplies an independent comparison by visiting the
 * proof graph. Both resolve authority at the same theory revision. */
static MgStatus prove_with_support(MgCheck *c, MgTm *claim, MgPf *proof, MgKnownDeps *out) {
    if (!out || !c->procedure) {
        MgStatus st = check_theorem_proof_native(c, claim, proof);
        return st == MG_OK && out ? compute_proof_deps_native(c->env, proof, out) : st;
    }
    MgFootprint reads;
    mg_footprint_init(&reads);
    MgFootprint *saved = c->citations;
    c->citations = &reads;
    MgStatus st = check_theorem_proof_native(c, claim, proof);
    c->citations = saved;
    if (st == MG_OK) {
        U32Buf names = {0};
        for (uint32_t j = 0; j < reads.len; ++j)
            if (!u32buf_push(&names, (uint32_t)(reads.items[j] >> 1))) { st = MG_NOMEM; break; }
        if (st == MG_OK) st = resolve_known_support(c->env, names.v, names.len, out);
        mg_sys_free(names.v);
    }
    mg_footprint_free(&reads);
    return st;
}

static MgStatus paired_judgment(MgCheck *, const MgItem *, MgTm *, MgPf *, MgKnownDeps *);

MgStatus mg_check_theorem_proof_deps(MgCheck *c, MgTm *claim, MgPf *proof,
                                     MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    MgTheory *t = c->env.theory;
    if (t->compare_proofs) return paired_judgment(c, NULL, claim, proof, out_deps);
    if (t->kernel_mode == MG_KERNEL_COMPILED) {
        MgCkState *ck = theory_ck(t);
        if (!ck)
            return mg_fail(c, MG_NOMEM, "compiled kernel state"), MG_NOMEM;
        return mg_ck_check_theorem_proof_deps(ck, c, claim, proof, out_deps);
    }
    if (t->kernel_mode == MG_KERNEL_TCALC_BINDER) {
        MgBkState *bk = mg_bk_for_theory(t);
        if (!bk)
            return mg_fail(c, MG_NOMEM, "binder kernel state"), MG_NOMEM;
        return mg_bk_check_theorem_proof_deps(bk, c, claim, proof, out_deps);
    }
    if (t->kernel_mode == MG_KERNEL_PAPER) {
        MgPkState *pk = mg_pk_for_theory(t);
        if (!pk)
            return mg_fail(c, MG_NOMEM, "paper kernel state"), MG_NOMEM;
        return mg_pk_check_theorem_proof_deps(pk, c, claim, proof, out_deps);
    }
    if (t->kernel_mode == MG_KERNEL_DIFF) {
        MgCkState *ck = theory_ck(t);
        if (!ck) {
            cetta_check_uncovered(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_THEOREM,
                                  CETTA_CHECK_CAUSE_RESOURCE);
            return mg_fail(c, MG_NOMEM, "compiled kernel state"), MG_NOMEM;
        }
        MgCheck c_ck = *c;
        MgBudget b_ck;
        mg_budget_init(&b_ck, 0);
        c_ck.budget = &b_ck;
        if (t->authored) c_ck.footprint = NULL;
        MgKnownDeps deps_ck = {0}, deps_nat = {0};
        MgStatus st_ck = mg_ck_check_theorem_proof_deps(ck, &c_ck, claim, proof,
                                                        out_deps ? &deps_ck : NULL);
        MgStatus st_nat = check_theorem_proof_native(c, claim, proof);
        if (st_nat == MG_OK && out_deps)
            st_nat = compute_proof_deps_native(c->env, proof, &deps_nat);
        bool covered = mg_diff_covered(CETTA_CHECK_POINT_KERNEL_MG_THEOREM, st_ck, st_nat);
        if (covered && (st_ck == MG_OK) != (st_nat == MG_OK)) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_THEOREM);
            fprintf(stderr, "DIFF MISMATCH thm_check: compiled=%s (%s) native=%s (%s)\n",
                    mg_status_name(st_ck), c_ck.reason ? c_ck.reason : "",
                    mg_status_name(st_nat), c->reason ? c->reason : "");
            mg_known_deps_free(&deps_ck);
            mg_known_deps_free(&deps_nat);
            return mg_fail(c, MG_REFUSED, "compiled/native kernel disagreement"), MG_REFUSED;
        }
        if (covered && st_ck == MG_OK && st_nat == MG_OK && out_deps && !deps_equal(&deps_ck, &deps_nat)) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_THEOREM);
            fprintf(stderr, "DIFF MISMATCH thm_check deps: compiled=(ax=%u,h=%u) native=(ax=%u,h=%u)\n",
                    deps_ck.axiom_count, deps_ck.hole_count,
                    deps_nat.axiom_count, deps_nat.hole_count);
            mg_known_deps_free(&deps_ck);
            mg_known_deps_free(&deps_nat);
            return mg_fail(c, MG_REFUSED, "compiled/native kernel dependency disagreement"), MG_REFUSED;
        }
        if (covered)
            cetta_check_agree(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_THEOREM);
        mg_known_deps_free(&deps_ck);
        if (out_deps && st_nat == MG_OK)
            *out_deps = deps_nat;
        else
            mg_known_deps_free(&deps_nat);
        return st_nat;
    }
    return prove_with_support(c, claim, proof, out_deps);
}

MgStatus mg_check_theorem_proof(MgCheck *c, MgTm *claim, MgPf *proof) {
    return mg_check_theorem_proof_deps(c, claim, proof, NULL);
}

/* True when TARGET is reachable from BODY by zero or more unfoldings of
 * visible term definitions in ENV.  Sets *NOMEM on allocation failure. */
static bool term_reaches_name(MgEnv env, const MgTm *body, uint32_t target, bool *nomem) {
    *nomem = false;
    MgFootprint seen;
    mg_footprint_init(&seen);
    MgFootprint batch;
    mg_footprint_init(&batch);
    uint32_t *stack = NULL;
    size_t sp = 0, cap = 0;
    bool reached = false;

    if (!mg_footprint_add_term(&batch, body)) {
        *nomem = true;
        goto done;
    }
    for (uint32_t i = 0; i < batch.len; ++i) {
        uint32_t sym = (uint32_t)(batch.items[i] >> 1);
        if (sym == target) {
            reached = true;
            goto done;
        }
        if (!mg_footprint_add(&seen, sym, MG_NS_TERM)) {
            *nomem = true;
            goto done;
        }
        if (sp == cap) {
            size_t nc = cap ? cap * 2u : 32u;
            uint32_t *g = mg_sys_realloc(stack, sizeof(*g) * nc);
            if (!g) {
                *nomem = true;
                goto done;
            }
            stack = g;
            cap = nc;
        }
        stack[sp++] = sym;
    }

    while (sp > 0u) {
        uint32_t cur = stack[--sp];
        const MgDecl *d = mg_env_lookup_quiet(env, cur, MG_NS_TERM);
        if (!d || d->kind != MG_DECL_DEFINITION || !d->def)
            continue;
        batch.len = 0;
        batch.nomem = false;
        if (!mg_footprint_add_term(&batch, d->def)) {
            *nomem = true;
            goto done;
        }
        for (uint32_t i = 0; i < batch.len; ++i) {
            uint32_t sym = (uint32_t)(batch.items[i] >> 1);
            if (sym == target) {
                reached = true;
                goto done;
            }
            uint32_t before = seen.len;
            if (!mg_footprint_add(&seen, sym, MG_NS_TERM)) {
                *nomem = true;
                goto done;
            }
            if (seen.len != before) {
                if (sp == cap) {
                    size_t nc = cap ? cap * 2u : 32u;
                    uint32_t *g = mg_sys_realloc(stack, sizeof(*g) * nc);
                    if (!g) {
                        *nomem = true;
                        goto done;
                    }
                    stack = g;
                    cap = nc;
                }
                stack[sp++] = sym;
            }
        }
    }

done:
    mg_sys_free(stack);
    mg_footprint_free(&batch);
    mg_footprint_free(&seen);
    return reached;
}

static MgStatus item_check_native_deps(MgCheck *c, const MgItem *item,
                                       MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    MgTheory *t = c->env.theory;
    MgStore *s = &t->store;
    if (!item)
        return MG_MALFORMED;
    if (!item_safe(item)) {
        mg_fail(c, MG_MALFORMED, "item outside the protected fragment");
        return MG_MALFORMED;
    }
    switch (item->kind) {
    case MG_ITEM_PARAMETER:
        if (!item->type || !mg_theory_name_fresh(t, item->name, MG_NS_TERM))
            return mg_fail(c, MG_REFUSED, "name is not fresh"), MG_REFUSED;
        if (!mg_tp_poly_wf(item->type, 0))
            return mg_fail(c, MG_REFUSED, "ill-formed parameter type"), MG_REFUSED;
        if (!associated(t, item->name, MG_NS_TERM, item->type, NULL))
            return mg_fail(c, MG_REFUSED,
                           "parameter is not in the selected authority"),
                   MG_REFUSED;
        return MG_OK;
    case MG_ITEM_DEFINITION: {
        if (!item->type || !item->body)
            return mg_fail(c, MG_REFUSED, "name is not fresh"), MG_REFUSED;
        bool realizing = false;
        if (!mg_theory_name_fresh(t, item->name, MG_NS_TERM)) {
            /* A content-addressed parameter may be realized by the body it
             * names; nothing else may reuse a term name. */
            const MgName *n = mg_name_get(s, item->name);
            const MgDecl *p = n ? n->decl[MG_NS_TERM] : NULL;
            realizing = p && p->kind == MG_DECL_PARAMETER && !n->realization &&
                        mg_env_decl_visible(c->env, p) && p->type == item->type;
            if (!realizing)
                return mg_fail(c, MG_REFUSED, "name is not fresh"), MG_REFUSED;
        }
        if (!mg_tp_poly_wf(item->type, 0))
            return mg_fail(c, MG_REFUSED, "ill-formed definition type"), MG_REFUSED;
        if (!mg_tm_protected(item->body))
            return mg_fail(c, MG_MALFORMED,
                           "definition outside the protected fragment"),
                   MG_MALFORMED;
        if (!mg_tm_is_beta_eta_normal(c, item->body))
            return c->status != MG_OK ? c->status
                   : (mg_fail(c, MG_REFUSED, "definition is not beta-eta normal"),
                      MG_REFUSED);
        MgTp *type = mg_infer(c, 0, NULL, item->body);
        if (!type)
            return c->status;
        if (type != item->type)
            return mg_fail(c, MG_REFUSED, "definition has another type"), MG_REFUSED;
        if (realizing && !mg_hash_names_definition(c, item->name, item->type, item->body))
            return c->status != MG_OK ? c->status
                   : (mg_fail(c, MG_REFUSED,
                              "the parameter's name is not the identity of this body"),
                      MG_REFUSED);
        if (realizing) {
            /* Definitions stay acyclic: a body reaching the parameter it would
             * realize through definitions would unfold back to that parameter. */
            bool nomem = false;
            bool cyclic = term_reaches_name(c->env, item->body, item->name, &nomem);
            if (nomem)
                return mg_fail(c, MG_NOMEM, "allocation"), MG_NOMEM;
            if (cyclic)
                return mg_fail(c, MG_REFUSED,
                               "the body reaches the parameter it would realize"),
                       MG_REFUSED;
        }
        return MG_OK;
    }
    case MG_ITEM_KNOWN:
        if (!item->prop || !mg_theory_name_fresh(t, item->name, MG_NS_KNOWN))
            return mg_fail(c, MG_REFUSED, "name is not fresh"), MG_REFUSED;
        if (!mg_tm_protected(item->prop))
            return mg_fail(c, MG_MALFORMED,
                           "proposition outside the protected fragment"),
                   MG_MALFORMED;
        if (!mg_check_proposition(c, 0, NULL, item->prop))
            return c->status;
        if (!associated(t, item->name, MG_NS_KNOWN, NULL, item->prop))
            return mg_fail(c, MG_REFUSED,
                           "axiom is not in the selected authority"),
                   MG_REFUSED;
        return MG_OK;
    case MG_ITEM_HOLE:
        if (!item->prop || !mg_theory_name_fresh(t, item->name, MG_NS_KNOWN))
            return mg_fail(c, MG_REFUSED, "name is not fresh"), MG_REFUSED;
        if (!mg_tm_protected(item->prop))
            return mg_fail(c, MG_MALFORMED,
                           "proposition outside the protected fragment"),
                   MG_MALFORMED;
        if (!mg_check_proposition(c, 0, NULL, item->prop))
            return c->status;
        return MG_OK;
    case MG_ITEM_FILL_HOLE: {
        if (!item->name || !item->proof)
            return mg_fail(c, MG_REFUSED, "target is not an open hole"), MG_REFUSED;
        const MgDecl *hd = mg_env_lookup_quiet(c->env, item->name, MG_NS_KNOWN);
        if (!hd || hd->kind != MG_DECL_HOLE || hd->filled_rev <= c->env.rev)
            return mg_fail(c, MG_REFUSED, "target is not an open hole"), MG_REFUSED;
        if (!item->proof->payload_protected)
            return mg_fail(c, MG_MALFORMED, "proof outside the protected fragment"), MG_MALFORMED;
        MgKnownDeps deps = {0};
        MgStatus st = prove_with_support(c, hd->prop, item->proof, &deps);
        if (st != MG_OK)
            return st;
        if (u32_sorted_has(deps.holes, deps.hole_count, item->name)) {
            mg_known_deps_free(&deps);
            return mg_fail(c, MG_REFUSED, "cyclic hole fill"), MG_REFUSED;
        }
        if (out_deps)
            *out_deps = deps;
        else
            mg_known_deps_free(&deps);
        return MG_OK;
    }
    case MG_ITEM_THEOREM: {
        if (!item->prop || !item->proof ||
            !mg_theory_name_fresh(t, item->name, MG_NS_KNOWN))
            return mg_fail(c, MG_REFUSED, "name is not fresh"), MG_REFUSED;
        if (!mg_tm_protected(item->prop) || !item->proof->payload_protected)
            return mg_fail(c, MG_MALFORMED,
                           "theorem outside the protected fragment"),
                   MG_MALFORMED;
        if (!mg_check_proposition(c, 0, NULL, item->prop))
            return c->status;
        return prove_with_support(c, item->prop, item->proof, out_deps);
    }
    case MG_ITEM_CONJECTURE:
        if (!item->prop)
            return MG_MALFORMED;
        if (!mg_tm_protected(item->prop))
            return mg_fail(c, MG_MALFORMED,
                           "proposition outside the protected fragment"),
                   MG_MALFORMED;
        if (!mg_check_proposition(c, 0, NULL, item->prop))
            return c->status;
        return MG_OK;
    }
    return MG_MALFORMED;
}

static MgStatus paired_judgment(MgCheck *c, const MgItem *item, MgTm *claim, MgPf *proof,
                                MgKnownDeps *out) {
    MgTheory *t = c->env.theory;
    MgCheck second = *c;
    MgBudget budget;
    if (c->budget) {
        budget = *c->budget;
        second.budget = &budget;
    }
    second.procedure = t->peer;
    second.footprint = NULL;
    second.citations = NULL;
    MgKnownDeps first_deps = {0}, second_deps = {0};
    MgStatus a = item ? item_check_native_deps(c, item, &first_deps)
                      : prove_with_support(c, claim, proof, &first_deps);
    MgStatus b = item ? item_check_native_deps(&second, item, &second_deps)
                      : prove_with_support(&second, claim, proof, &second_deps);
    CettaCheckPoint point = item ? CETTA_CHECK_POINT_KERNEL_MG_ITEM : CETTA_CHECK_POINT_KERNEL_MG_THEOREM;
    if (!mg_diff_covered(point, a, b)) {
        if (!mg_status_undecided(a)) {
            a = b;
            mg_fail(c, b, second.reason ? second.reason : "comparison stopped");
        }
    } else if (a != b || (a == MG_OK && !deps_equal(&first_deps, &second_deps))) {
        cetta_check_disagree(CETTA_CHECK_KERNEL_MG, point);
        t->disagreement = true;
        mg_fail(c, MG_CONFLICT, "judgment or dependencies differ");
        a = MG_CONFLICT;
    } else cetta_check_agree(CETTA_CHECK_KERNEL_MG, point);
    mg_known_deps_free(&second_deps);
    if (out && a == MG_OK) *out = first_deps;
    else mg_known_deps_free(&first_deps);
    return a;
}

MgStatus mg_item_check_deps(MgCheck *c, const MgItem *item, MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    MgTheory *t = c->env.theory;
    if (t->compare_proofs && item) return paired_judgment(c, item, NULL, NULL, out_deps);
    if (t->kernel_mode == MG_KERNEL_COMPILED) {
        MgCkState *ck = theory_ck(t);
        if (!ck)
            return mg_fail(c, MG_NOMEM, "compiled kernel state"), MG_NOMEM;
        return mg_ck_item_check_deps(ck, c, item, out_deps);
    }
    if (t->kernel_mode == MG_KERNEL_TCALC_BINDER) {
        MgBkState *bk = mg_bk_for_theory(t);
        if (!bk)
            return mg_fail(c, MG_NOMEM, "binder kernel state"), MG_NOMEM;
        return mg_bk_item_check_deps(bk, c, item, out_deps);
    }
    if (t->kernel_mode == MG_KERNEL_PAPER) {
        MgPkState *pk = mg_pk_for_theory(t);
        if (!pk)
            return mg_fail(c, MG_NOMEM, "paper kernel state"), MG_NOMEM;
        return mg_pk_item_check_deps(pk, c, item, out_deps);
    }
    if (t->kernel_mode == MG_KERNEL_DIFF) {
        MgCkState *ck = theory_ck(t);
        if (!ck) {
            cetta_check_uncovered(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_ITEM,
                                  CETTA_CHECK_CAUSE_RESOURCE);
            return mg_fail(c, MG_NOMEM, "compiled kernel state"), MG_NOMEM;
        }
        MgCheck c_ck = *c;
        MgBudget b_ck;
        mg_budget_init(&b_ck, 0);
        c_ck.budget = &b_ck;
        bool want_deps = item && (item->kind == MG_ITEM_THEOREM || item->kind == MG_ITEM_FILL_HOLE);
        MgKnownDeps deps_ck = {0}, deps_nat = {0};
        MgStatus st_ck = mg_ck_item_check_deps(ck, &c_ck, item, want_deps ? &deps_ck : NULL);
        MgStatus st_nat = item_check_native_deps(c, item, want_deps ? &deps_nat : NULL);
        bool covered = mg_diff_covered(CETTA_CHECK_POINT_KERNEL_MG_ITEM, st_ck, st_nat);
        if (covered && (st_ck == MG_OK) != (st_nat == MG_OK)) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_ITEM);
            const MgName *nm = item ? mg_name_get(&t->store, item->name) : NULL;
            fprintf(stderr, "DIFF MISMATCH item kind=%d name=%s: compiled=%s (%s) native=%s (%s)\n",
                    item ? (int)item->kind : -1, nm ? nm->text : "",
                    mg_status_name(st_ck), c_ck.reason ? c_ck.reason : "",
                    mg_status_name(st_nat), c->reason ? c->reason : "");
            mg_known_deps_free(&deps_ck);
            mg_known_deps_free(&deps_nat);
            return mg_fail(c, MG_REFUSED, "compiled/native kernel disagreement"), MG_REFUSED;
        }
        if (covered && want_deps && st_ck == MG_OK && st_nat == MG_OK && !deps_equal(&deps_ck, &deps_nat)) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_ITEM);
            const MgName *nm = item ? mg_name_get(&t->store, item->name) : NULL;
            fprintf(stderr, "DIFF MISMATCH item deps kind=%d name=%s: compiled=(ax=%u,h=%u) native=(ax=%u,h=%u)\n",
                    (int)item->kind, nm ? nm->text : "",
                    deps_ck.axiom_count, deps_ck.hole_count,
                    deps_nat.axiom_count, deps_nat.hole_count);
            mg_known_deps_free(&deps_ck);
            mg_known_deps_free(&deps_nat);
            return mg_fail(c, MG_REFUSED, "compiled/native kernel dependency disagreement"), MG_REFUSED;
        }
        if (covered)
            cetta_check_agree(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_ITEM);
        mg_known_deps_free(&deps_ck);
        if (out_deps && st_nat == MG_OK)
            *out_deps = deps_nat;
        else
            mg_known_deps_free(&deps_nat);
        return st_nat;
    }
    return item_check_native_deps(c, item, out_deps);
}

MgStatus mg_item_check(MgCheck *c, const MgItem *item) {
    return mg_item_check_deps(c, item, NULL);
}

/* ── commits ──────────────────────────────────────────────────────────── */

/* Reserve a declaration and its index slot; nothing is published. */
static MgDecl *reserve_decl(MgTheory *t) {
    if (t->decl_len == t->decl_cap) {
        uint64_t cap = t->decl_cap ? t->decl_cap * 2u : 64u;
        MgDecl **grown = mg_sys_realloc(t->decls, sizeof(MgDecl *) * cap);
        if (!grown)
            return NULL;
        t->decls = grown;
        t->decl_cap = cap;
    }
    MgDecl *d = mg_sys_alloc(sizeof(*d));
    if (d)
        memset(d, 0, sizeof(*d));
    return d;
}

static bool reserve_fill(MgTheory *t) {
    if (t->fill_len < t->fill_cap)
        return true;
    uint32_t cap = t->fill_cap ? t->fill_cap * 2u : 16u;
    MgHoleFill *grown = mg_sys_realloc(t->fills, sizeof(*grown) * cap);
    if (!grown)
        return false;
    t->fills = grown;
    t->fill_cap = cap;
    return true;
}

static bool decl_set_provenance(MgDecl *d, const char *source_name,
                                const char *origin, uint64_t line) {
    d->source_name = dup_text(source_name);
    d->origin = dup_text(origin);
    d->line = line;
    return (!source_name || d->source_name) && (!origin || d->origin);
}

/* Reserve the change-revision slot a realization needs. */
static bool reserve_change(MgTheory *t) {
    if (t->withdrawal_len < t->withdrawal_cap)
        return true;
    uint32_t cap = t->withdrawal_cap ? t->withdrawal_cap * 2u : 8u;
    uint64_t *grown = mg_sys_realloc(t->withdrawals, sizeof(uint64_t) * cap);
    if (!grown)
        return false;
    t->withdrawals = grown;
    t->withdrawal_cap = cap;
    return true;
}

/* Publish a reserved declaration.  Cannot fail (a realization's change slot
 * is reserved by the caller). */
static void commit_decl(MgTheory *t, MgDecl *d) {
    MgName *n = t->store.names[d->name];
    d->seq = t->decl_len;
    d->added_rev = t->rev + 1u;
    d->removed_rev = UINT64_MAX;
    d->filled_rev = UINT64_MAX;
    if (d->ns == MG_NS_TERM && n->decl[MG_NS_TERM]) {
        n->realization = d;
        t->withdrawals[t->withdrawal_len++] = d->added_rev;
    } else {
        n->decl[d->ns] = d;
    }
    t->decls[t->decl_len++] = d;
    t->rev += 1u;
    for (uint32_t i = 0; i < t->assoc_len; ++i)
        if (t->assoc[i].name == d->name && t->assoc[i].ns == d->ns)
            t->assoc[i].admitted = true;
}

MgStatus mg_theory_admit(MgTheory *t, MgBudget *budget, const MgItem *item,
                         uint64_t expected_rev, const MgDecl **out) {
    if (out)
        *out = NULL;
    if (!item)
        return MG_MALFORMED;
    if (item->kind == MG_ITEM_FILL_HOLE) {
        MgStatus st = mg_theory_fill_hole(t, budget, item->name, item->proof,
                                          expected_rev, NULL);
        if (st == MG_OK && out) {
            const MgName *n = mg_name_get(&t->store, item->name);
            *out = n ? n->decl[MG_NS_KNOWN] : NULL;
        }
        return st;
    }
    if (t->closed)
        return MG_DENIED;
    if (expected_rev && expected_rev != t->rev)
        return MG_CONFLICT;
    bool need_deps = (item->kind == MG_ITEM_THEOREM);
    MgFootprint reads;
    mg_footprint_init(&reads);
    MgCheck c;
    bool record_reads = need_deps && (t->authored || t->kernel_mode == MG_KERNEL_PAPER);
    mg_check_init(&c, mg_theory_snapshot(t), budget, record_reads ? &reads : NULL);
    MgKnownDeps deps = {0};
    bool can_publish = t->publication_permitted || item->kind == MG_ITEM_PARAMETER ||
        item->kind == MG_ITEM_DEFINITION || item->kind == MG_ITEM_CONJECTURE;
    MgStatus st = t->kernel_mode == MG_KERNEL_PAPER && can_publish
        ? mg_pk_admit_item_deps(&c, item, need_deps ? &deps : NULL)
        : mg_item_check_deps(&c, item, need_deps ? &deps : NULL);
    if (st != MG_OK) {
        mg_footprint_free(&reads);
        mg_known_deps_free(&deps);
        return st;
    }
    if (item->kind == MG_ITEM_CONJECTURE)
        return MG_OK; /* conjectures add nothing */
    if (item->kind != MG_ITEM_PARAMETER && item->kind != MG_ITEM_DEFINITION &&
        !t->publication_permitted) {
        mg_footprint_free(&reads);
        mg_known_deps_free(&deps);
        return MG_DENIED;
    }
    MgDecl *d = reserve_decl(t);
    if (!d) {
        mg_footprint_free(&reads);
        mg_known_deps_free(&deps);
        return MG_NOMEM;
    }
    d->deps = reads;
    d->name = item->name;
    switch (item->kind) {
    case MG_ITEM_PARAMETER:
        d->ns = MG_NS_TERM;
        d->kind = MG_DECL_PARAMETER;
        d->type = item->type;
        break;
    case MG_ITEM_DEFINITION:
        d->ns = MG_NS_TERM;
        d->kind = MG_DECL_DEFINITION;
        d->type = item->type;
        d->def = item->body;
        if (!mg_footprint_add_term(&d->deps, item->body))
            goto nomem;
        break;
    case MG_ITEM_KNOWN:
        d->ns = MG_NS_KNOWN;
        d->kind = MG_DECL_AXIOM;
        d->prop = item->prop;
        d->known_axioms = mg_sys_alloc(sizeof(uint32_t));
        if (!d->known_axioms)
            goto nomem;
        d->known_axioms[0] = item->name;
        d->known_axiom_count = 1u;
        if (!mg_footprint_add_term(&d->deps, item->prop))
            goto nomem;
        break;
    case MG_ITEM_HOLE:
        d->ns = MG_NS_KNOWN;
        d->kind = MG_DECL_HOLE;
        d->prop = item->prop;
        d->known_holes = mg_sys_alloc(sizeof(uint32_t));
        if (!d->known_holes)
            goto nomem;
        d->known_holes[0] = item->name;
        d->known_hole_count = 1u;
        if (!mg_footprint_add_term(&d->deps, item->prop))
            goto nomem;
        break;
    case MG_ITEM_THEOREM:
        d->ns = MG_NS_KNOWN;
        d->kind = MG_DECL_THEOREM;
        d->prop = item->prop;
        d->proof = item->proof;
        d->known_axioms = deps.axioms;
        d->known_axiom_count = deps.axiom_count;
        d->known_holes = deps.holes;
        d->known_hole_count = deps.hole_count;
        deps = (MgKnownDeps){0};
        if (!mg_footprint_add_term(&d->deps, item->prop) ||
            !mg_footprint_add_proof(&d->deps, item->proof))
            goto nomem;
        break;
    default:
        mg_known_deps_free(&deps);
        decl_free(d);
        return MG_MALFORMED;
    }
    if (!decl_set_provenance(d, item->source_name, item->origin, item->line))
        goto nomem;
    if (item->kind == MG_ITEM_DEFINITION && !mg_theory_name_fresh(t, item->name, MG_NS_TERM) &&
        !reserve_change(t))
        goto nomem;
    commit_decl(t, d);
    if (out)
        *out = d;
    return MG_OK;
nomem:
    mg_known_deps_free(&deps);
    decl_free(d);
    return MG_NOMEM;
}

MgStatus mg_theory_fill_hole(MgTheory *t, MgBudget *budget, uint32_t name,
                             MgPf *proof, uint64_t expected_rev,
                             MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    if (t->closed)
        return MG_DENIED;
    if (expected_rev && expected_rev != t->rev)
        return MG_CONFLICT;
    MgItem item = {.kind = MG_ITEM_FILL_HOLE, .name = name, .proof = proof};
    MgFootprint merged;
    mg_footprint_init(&merged);
    MgCheck c;
    bool record_reads = t->authored || t->kernel_mode == MG_KERNEL_PAPER;
    mg_check_init(&c, mg_theory_snapshot(t), budget, record_reads ? &merged : NULL);
    MgKnownDeps deps = {0};
    MgStatus st = mg_item_check_deps(&c, &item, &deps);
    if (st != MG_OK) {
        mg_footprint_free(&merged);
        mg_known_deps_free(&deps);
        return st;
    }
    if (!t->publication_permitted) {
        mg_footprint_free(&merged);
        mg_known_deps_free(&deps);
        return MG_DENIED;
    }
    const MgName *n = mg_name_get(&t->store, name);
    MgDecl *d = n ? n->decl[MG_NS_KNOWN] : NULL;
    if (!d || d->kind != MG_DECL_HOLE || d->filled_rev != UINT64_MAX ||
        !mg_env_decl_visible(mg_theory_snapshot(t), d)) {
        mg_footprint_free(&merged);
        mg_known_deps_free(&deps);
        return MG_REFUSED;
    }
    /* Reserve all allocations before mutating live state. */
    MgKnownDeps ret_copy = {0};
    if (!reserve_fill(t) ||
        !mg_footprint_union(&merged, &d->deps) ||
        !mg_footprint_add_proof(&merged, proof) ||
        (out_deps && !deps_copy(&deps, &ret_copy))) {
        mg_footprint_free(&merged);
        mg_known_deps_free(&ret_copy);
        mg_known_deps_free(&deps);
        return MG_NOMEM;
    }
    /* Commit atomically. */
    mg_footprint_free(&d->deps);
    d->deps = merged;
    d->fill_proof = proof;
    d->fill_axioms = deps.axioms;
    d->fill_axiom_count = deps.axiom_count;
    d->fill_holes = deps.holes;
    d->fill_hole_count = deps.hole_count;
    d->filled_rev = t->rev + 1u;
    t->fills[t->fill_len++] = (MgHoleFill){d, d->filled_rev};
    t->rev += 1u;
    if (out_deps)
        *out_deps = ret_copy;
    return MG_OK;
}

MgStatus mg_theory_reprove_theorem(MgTheory *t, MgBudget *budget,
                                   uint32_t name, MgTm *prop, MgPf *proof,
                                   MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    if (t->closed)
        return MG_DENIED;
    if (!name || !prop || !proof)
        return MG_MALFORMED;
    if (!mg_tm_protected(prop) || !proof->payload_protected)
        return MG_MALFORMED;
    MgFootprint merged;
    mg_footprint_init(&merged);
    MgCheck c;
    bool record_reads = t->authored || t->kernel_mode == MG_KERNEL_PAPER;
    mg_check_init(&c, mg_theory_snapshot(t), budget, record_reads ? &merged : NULL);
    if (!mg_check_proposition(&c, 0, NULL, prop)) {
        mg_footprint_free(&merged);
        return c.status == MG_OK ? MG_REFUSED : c.status;
    }
    MgKnownDeps deps = {0};
    MgStatus st = mg_check_theorem_proof_deps(&c, prop, proof, &deps);
    if (st != MG_OK) {
        mg_footprint_free(&merged);
        mg_known_deps_free(&deps);
        return st;
    }
    /* If `name` is an existing hole-dependent theorem and this reproof has
     * zero open holes, upgrade its active dependencies atomically. */
    const MgName *n = mg_name_get(&t->store, name);
    MgDecl *d = n ? n->decl[MG_NS_KNOWN] : NULL;
    if (d && d->kind == MG_DECL_THEOREM && d->filled_rev == UINT64_MAX &&
        d->known_hole_count > 0u && deps.hole_count == 0u &&
        mg_env_decl_visible(mg_theory_snapshot(t), d) &&
        t->publication_permitted) {
        MgKnownDeps fill_copy = {0};
        if (!reserve_fill(t) ||
            !deps_copy(&deps, &fill_copy) ||
            !mg_footprint_union(&merged, &d->deps) ||
            !mg_footprint_add_proof(&merged, proof)) {
            mg_footprint_free(&merged);
            mg_known_deps_free(&fill_copy);
            mg_known_deps_free(&deps);
            return MG_NOMEM;
        }
        mg_footprint_free(&d->deps);
        d->deps = merged;
        mg_footprint_init(&merged);
        d->fill_proof = proof;
        d->fill_axioms = fill_copy.axioms;
        d->fill_axiom_count = fill_copy.axiom_count;
        d->fill_holes = fill_copy.holes;
        d->fill_hole_count = fill_copy.hole_count;
        d->filled_rev = t->rev + 1u;
        t->fills[t->fill_len++] = (MgHoleFill){d, d->filled_rev};
        t->rev += 1u;
    }
    mg_footprint_free(&merged);
    if (out_deps)
        *out_deps = deps;
    else
        mg_known_deps_free(&deps);
    return MG_OK;
}

MgStatus mg_theory_known_meta(MgTheory *t, uint32_t name,
                              MgKnownAuth *out_auth, MgKnownDeps *out_deps) {
    if (out_deps)
        memset(out_deps, 0, sizeof(*out_deps));
    if (!t || t->closed)
        return MG_DENIED;
    MgCheck c;
    mg_check_init(&c, mg_theory_snapshot(t), NULL, NULL);
    if (t->kernel_mode == MG_KERNEL_COMPILED) {
        MgCkState *ck = theory_ck(t);
        if (!ck)
            return MG_NOMEM;
        return mg_ck_known_meta(ck, &c, name, out_auth, out_deps);
    }
    if (t->kernel_mode == MG_KERNEL_TCALC_BINDER) {
        MgBkState *bk = mg_bk_for_theory(t);
        if (!bk)
            return MG_NOMEM;
        return mg_bk_known_meta(bk, &c, name, out_auth, out_deps);
    }
    if (t->kernel_mode == MG_KERNEL_PAPER) {
        MgPkState *pk = mg_pk_for_theory(t);
        if (!pk)
            return MG_NOMEM;
        return mg_pk_known_meta(pk, &c, name, out_auth, out_deps);
    }
    if (t->kernel_mode == MG_KERNEL_DIFF) {
        MgCkState *ck = theory_ck(t);
        if (!ck) {
            cetta_check_uncovered(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_KNOWN,
                                  CETTA_CHECK_CAUSE_RESOURCE);
            return MG_NOMEM;
        }
        MgCheck c_ck = c;
        MgKnownAuth auth_ck = MG_AUTH_THM, auth_nat = MG_AUTH_THM;
        MgKnownDeps deps_ck = {0}, deps_nat = {0};
        MgStatus st_ck = mg_ck_known_meta(ck, &c_ck, name, &auth_ck, &deps_ck);
        MgStatus st_nat = known_meta_native(c.env, name, &auth_nat, &deps_nat);
        bool covered = mg_diff_covered(CETTA_CHECK_POINT_KERNEL_MG_KNOWN, st_ck, st_nat);
        if (covered && ((st_ck == MG_OK) != (st_nat == MG_OK) ||
                        (st_ck == MG_OK && (auth_ck != auth_nat || !deps_equal(&deps_ck, &deps_nat))))) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_KNOWN);
            fprintf(stderr, "DIFF MISMATCH known_meta name=%u: compiled=%s(auth=%d,ax=%u,h=%u) native=%s(auth=%d,ax=%u,h=%u)\n",
                    name, mg_status_name(st_ck), (int)auth_ck, deps_ck.axiom_count, deps_ck.hole_count,
                    mg_status_name(st_nat), (int)auth_nat, deps_nat.axiom_count, deps_nat.hole_count);
            mg_known_deps_free(&deps_ck);
            mg_known_deps_free(&deps_nat);
            return MG_REFUSED;
        }
        if (covered)
            cetta_check_agree(CETTA_CHECK_KERNEL_MG, CETTA_CHECK_POINT_KERNEL_MG_KNOWN);
        mg_known_deps_free(&deps_ck);
        if (st_nat == MG_OK) {
            if (out_auth)
                *out_auth = auth_nat;
            if (out_deps)
                *out_deps = deps_nat;
            else
                mg_known_deps_free(&deps_nat);
        } else {
            mg_known_deps_free(&deps_nat);
        }
        return st_nat;
    }
    return known_meta_native(c.env, name, out_auth, out_deps);
}

MgStatus mg_theory_publish_known(MgTheory *t, uint64_t captured_rev,
                                 uint32_t name, MgTm *prop,
                                 const MgFootprint *deps, MgEvidence *evidence,
                                 const char *source_name, const char *origin,
                                 const MgDecl **out) {
    if (out)
        *out = NULL;
    if (t->closed) {
        mg_evidence_destroy(evidence);
        return MG_DENIED;
    }
    /* Reserve first, so every failure below leaves the theory unchanged. */
    MgDecl *d = reserve_decl(t);
    if (!d) {
        mg_evidence_destroy(evidence);
        return MG_NOMEM;
    }
    mg_footprint_init(&d->deps);
    d->evidence = evidence;
    if (!mg_footprint_union(&d->deps, deps) ||
        !mg_footprint_add_term(&d->deps, prop) ||
        !decl_set_provenance(d, source_name, origin, 0u)) {
        decl_free(d);
        return MG_NOMEM;
    }
    MgStatus st = MG_OK;
    if (!t->publication_permitted)
        st = MG_DENIED;
    else if (captured_rev != t->rev)
        st = MG_CONFLICT;
    else if (!mg_theory_name_fresh(t, name, MG_NS_KNOWN))
        st = MG_REFUSED;
    if (st != MG_OK) {
        decl_free(d);
        return st;
    }
    U32Buf citations = {0};
    for (uint32_t i = 0; i < d->deps.len; ++i) {
        uint64_t key = d->deps.items[i];
        if ((key & 1u) == MG_NS_KNOWN && !u32buf_push(&citations, (uint32_t)(key >> 1))) {
            mg_sys_free(citations.v);
            decl_free(d);
            return MG_NOMEM;
        }
    }
    MgKnownDeps support = {0};
    st = resolve_known_support((MgEnv){t, captured_rev}, citations.v, citations.len, &support);
    mg_sys_free(citations.v);
    if (st != MG_OK) {
        decl_free(d);
        return st;
    }
    d->known_axioms = support.axioms;
    d->known_axiom_count = support.axiom_count;
    d->known_holes = support.holes;
    d->known_hole_count = support.hole_count;
    d->name = name;
    d->ns = MG_NS_KNOWN;
    d->kind = MG_DECL_THEOREM;
    d->prop = prop;
    commit_decl(t, d);
    if (out)
        *out = d;
    return MG_OK;
}

/* Withdraw a declaration and, at the same revision, every live declaration
 * whose admission consulted a withdrawn name (transitively). */
MgStatus mg_theory_withdraw(MgTheory *t, uint32_t name, MgNamespace ns) {
    if (t->closed)
        return MG_DENIED;
    const MgName *n = mg_name_get(&t->store, name);
    MgDecl *target = n ? n->decl[ns] : NULL;
    MgEnv live = mg_theory_snapshot(t);
    if (!target || !mg_env_decl_visible(live, target))
        return MG_REFUSED;
    MgDecl *realization = ns == MG_NS_TERM ? n->realization : NULL;
    if (t->withdrawal_len == t->withdrawal_cap) {
        uint32_t cap = t->withdrawal_cap ? t->withdrawal_cap * 2u : 8u;
        uint64_t *grown = mg_sys_realloc(t->withdrawals, sizeof(uint64_t) * cap);
        if (!grown)
            return MG_NOMEM;
        t->withdrawals = grown;
        t->withdrawal_cap = cap;
    }
    uint64_t rev = t->rev + 1u;
    target->removed_rev = rev;
    if (realization && mg_env_decl_visible(live, realization))
        realization->removed_rev = rev;
    bool changed = true;
    while (changed) {
        changed = false;
        for (uint64_t i = 0; i < t->decl_len; ++i) {
            MgDecl *d = t->decls[i];
            if (d->removed_rev != UINT64_MAX)
                continue;
            uint64_t checked = d->filled_rev == UINT64_MAX ? d->added_rev : d->filled_rev;
            for (uint32_t k = 0; k < d->deps.len; ++k) {
                MgNamespace dep_ns = (MgNamespace)(d->deps.items[k] & 1u);
                const MgName *dn = mg_name_get(&t->store,
                                               (uint32_t)(d->deps.items[k] >> 1));
                const MgDecl *dep = dn ? dn->decl[dep_ns] : NULL;
                const MgDecl *body = dn && dep_ns == MG_NS_TERM ? dn->realization : NULL;
                if ((dep && dep->removed_rev == rev) ||
                    (body && body->removed_rev == rev && body->added_rev < checked)) {
                    d->removed_rev = rev;
                    changed = true;
                    break;
                }
            }
        }
    }
    t->withdrawals[t->withdrawal_len++] = rev;
    t->rev = rev;
    return MG_OK;
}
