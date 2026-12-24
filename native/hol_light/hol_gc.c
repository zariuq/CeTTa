/* hol_gc.c - ownership: references, owners, roots and collection.
 *
 * Objects are never moved.  A collection marks everything reachable from
 * live references, registered roots (replay engines, writers) and the
 * bootstrap, then frees the rest.  It runs only at the start of a public
 * call or between replay records, never while kernel code holds raw
 * pointers, so temporaries of a call stay valid for that call and are
 * reclaimed afterwards.  If the mark stack cannot grow, the collection is
 * abandoned without freeing anything.
 *
 * References encode (kernel tag:16 | kind:4 | generation:12 | slot+1:32).
 * A slot's generation advances on release; a slot whose generation reaches
 * 4095 is retired, so a (slot, generation) pair is issued at most once and
 * a released reference can never alias a later object. */
#include "hol_internal.h"
#include <stdio.h>

enum { MK_TYPE = 0, MK_TERM = 1, MK_THM = 2, MK_DECL = 3, MK_DEPS = 4 };

static bool mark_push(HolKernel *k, void *p, int tag) {
    if (k->nmark == k->capmark) {
        size_t ncap = k->capmark ? k->capmark * 2 : 4096;
        void **ns = (void **)realloc(k->markstack, ncap * sizeof(void *));
        if (!ns) return false;
        k->markstack = ns;
        k->capmark = ncap;
    }
    k->markstack[k->nmark++] = (void *)((uintptr_t)p | (uintptr_t)tag);
    return true;
}

static inline void mk(HolKernel *k, void *p, int tag) {
    if (!p) return;
    uint8_t *m;
    switch (tag) {
    case MK_TYPE: m = &((HolType *)p)->mark; break;
    case MK_TERM: m = &((HolTerm *)p)->mark; break;
    case MK_THM: m = &((HolThm *)p)->mark; break;
    case MK_DECL: m = &((HolDecl *)p)->mark; break;
    default: m = &((HolDeps *)p)->mark; break;
    }
    if (*m) return;
    *m = 1;
    k->marked_count[tag]++;
    if (!mark_push(k, p, tag)) k->mark_failed = true;
}

void hk_mark_type(HolKernel *k, HolType *t) { mk(k, t, MK_TYPE); }
void hk_mark_term(HolKernel *k, HolTerm *t) { mk(k, t, MK_TERM); }
void hk_mark_thm(HolKernel *k, HolThm *t) { mk(k, t, MK_THM); }
void hk_mark_decl(HolKernel *k, HolDecl *d) { mk(k, d, MK_DECL); }

static void mark_drain(HolKernel *k) {
    while (k->nmark && !k->mark_failed) {
        if (k->nmark >= 4u) {
            uintptr_t pv = (uintptr_t)k->markstack[k->nmark - 4u];
            HOL_PREFETCH((const void *)(pv & ~(uintptr_t)7u), 0, 1);
        }
        uintptr_t v = (uintptr_t)k->markstack[--k->nmark];
        int tag = (int)(v & 7u);
        void *p = (void *)(v & ~(uintptr_t)7u);
        switch (tag) {
        case MK_TYPE: {
            HolType *t = (HolType *)p;
            mk(k, t->op, MK_DECL);
            mk(k, t->anchor, MK_DECL);
            for (uint32_t i = 0; i < t->nargs; i++) mk(k, t->args[i], MK_TYPE);
            break;
        }
        case MK_TERM: {
            HolTerm *t = (HolTerm *)p;
            for (;;) {
                mk(k, t->type, MK_TYPE);
                mk(k, t->anchor, MK_DECL);
                if (t->kind == HOL_TM_VAR || t->kind == HOL_TM_CONST) {
                    mk(k, t->u.leaf.decl, MK_DECL);
                    break;
                }
                HolTerm *l = t->u.node.l;
                HolTerm *r = t->u.node.r;
                if (!r->mark) mk(k, r, MK_TERM);
                if (l->mark || k->mark_failed) break;
                l->mark = 1;
                k->marked_count[MK_TERM]++;
                t = l;
            }
            break;
        }
        case MK_THM: {
            HolThm *t = (HolThm *)p;
            mk(k, t->concl, MK_TERM);
            for (uint32_t i = 0; i < t->nhyps; i++) mk(k, t->hyps[i], MK_TERM);
            mk(k, t->deps, MK_DEPS);
            mk(k, t->anchor, MK_DECL);
            break;
        }
        case MK_DEPS: {
            HolDeps *d = (HolDeps *)p;
            for (uint32_t i = 0; i < d->n; i++) mk(k, d->ax[i], MK_DECL);
            break;
        }
        default: {
            HolDecl *d = (HolDecl *)p;
            mk(k, d->parent, MK_DECL);
            mk(k, d->gtype, MK_TYPE);
            mk(k, d->body, MK_TERM);
            mk(k, d->thm, MK_THM);
            mk(k, d->thm2, MK_THM);
            mk(k, d->witness, MK_THM);
            break;
        }
        }
    }
}

static void clear_marks_table(HolTable *t, size_t off) {
    for (size_t bi = 0; bi < t->nbuckets; bi++) {
        if (bi + 2u < t->nbuckets) {
            const HolBucket *pf = &t->buckets[bi + 2u];
            uint8_t pcnt = pf->count;
            for (uint8_t s = 0; s < pcnt; s++) HOL_PREFETCH(pf->slot[s], 0, 0);
        }
        HolBucket *b = &t->buckets[bi];
        for (uint8_t s = 0; s < b->count; s++)
            *((uint8_t *)b->slot[s] + off) = 0;
    }
}

static void clear_marks_slab(HolSlabPool *pool, size_t mark_off) {
    size_t hdr = (sizeof(HolSlabChunk) + 63u) & ~(size_t)63u;
    size_t stride = pool->stride;
    for (HolSlabChunk *c = pool->chunks; c; c = c->next) {
        unsigned char *base = (unsigned char *)c + hdr;
        for (size_t i = 0; i < c->used; i++)
            *(base + i * stride + mark_off) = 0;
    }
}

static void clear_all_marks(HolKernel *k) {
    clear_marks_table(&k->types, offsetof(HolType, mark));
    clear_marks_slab(&k->term_pool, offsetof(HolTerm, mark));
    hk_nursery_clear_pinned_marks(k);
    clear_marks_slab(&k->thm_pool, offsetof(HolThm, mark));
    clear_marks_slab(&k->thm_wide_pool, offsetof(HolThm, mark));
    for (size_t i = 0; i < k->nthm_overflow; i++) k->thm_overflow[i]->mark = 0;
    clear_marks_table(&k->deps, offsetof(HolDeps, mark));
    for (size_t i = 0; i < k->ndecls; i++) k->decls[i]->mark = 0;
    k->nmark = 0;
}

/* ------------------------------------------------------------------------ */
/* DAG-Gen MAM: zero-write-barrier generational copying nursery             */
/* ------------------------------------------------------------------------ */

static inline HolTerm *nursery_get_fwd(const HolKernel *k, const HolTerm *tm) {
    uintptr_t u = (uintptr_t)tm;
    const CettaMamNurseryChunk *c = k->nursery_cur;
    if (HOL_LIKELY(c != NULL)) {
        uintptr_t b = (uintptr_t)c->slots;
        size_t off = (size_t)(u - b);
        if (HOL_LIKELY(u >= b && off < c->cap * sizeof(HolTerm)))
            return (HolTerm *)c->fwd[off / sizeof(HolTerm)];
    }
    for (c = k->nursery_overflow; c; c = c->next) {
        uintptr_t b = (uintptr_t)c->slots;
        size_t off = (size_t)(u - b);
        if (u >= b && off < c->cap * sizeof(HolTerm))
            return (HolTerm *)c->fwd[off / sizeof(HolTerm)];
    }
    return NULL;
}

static inline void nursery_set_fwd(HolKernel *k, const HolTerm *tm, HolTerm *dst) {
    uintptr_t u = (uintptr_t)tm;
    CettaMamNurseryChunk *c = k->nursery_cur;
    if (HOL_LIKELY(c != NULL)) {
        uintptr_t b = (uintptr_t)c->slots;
        size_t off = (size_t)(u - b);
        if (HOL_LIKELY(u >= b && off < c->cap * sizeof(HolTerm))) {
            c->fwd[off / sizeof(HolTerm)] = dst;
            return;
        }
    }
    for (c = k->nursery_overflow; c; c = c->next) {
        uintptr_t b = (uintptr_t)c->slots;
        size_t off = (size_t)(u - b);
        if (u >= b && off < c->cap * sizeof(HolTerm)) {
            c->fwd[off / sizeof(HolTerm)] = dst;
            return;
        }
    }
}

static HolTerm *minor_intern_term(HolKernel *k, HolTerm *t, HolTerm *l_old, HolTerm *r_old) {
    uint32_t h = t->hash;
    uint8_t kind = t->kind;
    uint8_t want = hk_hash_tag(h);
    HolTable *tab = &k->terms;
    size_t ins_bi = 0;
    bool can_intern = ((l_old->flags & r_old->flags) & HOL_TMF_INTERNED) != 0u;
    if (HOL_LIKELY(can_intern && tab->nbuckets != 0)) {
        size_t mask = tab->nbuckets - 1u;
        HolBucket *buckets = tab->buckets;
        for (size_t bi = h & mask;; bi = (bi + 1u) & mask) {
            HolBucket *b = &buckets[bi];
            uint8_t n;
            uint64_t hits = hk_bucket_match_mask(b, want, &n);
            while (hits) {
                unsigned s = hk_ctz64(hits) >> 3;
                hits &= hits - 1ULL;
                HolTerm *o = (HolTerm *)b->slot[s];
                if (o->hash == h && o->kind == kind &&
                    o->u.node.l == l_old && o->u.node.r == r_old) {
                    o->flags |= (uint16_t)(t->flags & (HOL_TMF_HAS_PARENT | HOL_TMF_SHARED));
                    k->intern_hits++;
                    k->minor_deduped++;
                    return o;
                }
            }
            if (HOL_LIKELY(n < HOL_BUCKET_SLOTS)) { ins_bi = bi; break; }
        }
    }
    HolTerm *dst = hk_term_old_alloc_gc(k);
    if (HOL_UNLIKELY(!dst)) {
        k->mark_failed = true;
        return NULL;
    }
    *dst = *t;
    dst->u.node.l = l_old;
    dst->u.node.r = r_old;
    dst->mark = 0;
    dst->flags = (uint16_t)(t->flags & ~HOL_TMF_NURSERY);
    if (HOL_LIKELY(can_intern)) {
        if (HOL_UNLIKELY(hk_table_insert_at_gc(k, tab, dst, h, want, ins_bi) < 0)) {
            dst->flags = 0;
            k->mark_failed = true;
            return NULL;
        }
        dst->flags |= HOL_TMF_INTERNED;
        k->intern_misses++;
    }
    if (HOL_UNLIKELY(!(l_old->flags & HOL_TMF_SHARED))) {
        if (l_old->flags & HOL_TMF_HAS_PARENT) l_old->flags |= HOL_TMF_SHARED;
        else l_old->flags |= HOL_TMF_HAS_PARENT;
    }
    if (HOL_UNLIKELY(!(r_old->flags & HOL_TMF_SHARED))) {
        if (r_old->flags & HOL_TMF_HAS_PARENT) r_old->flags |= HOL_TMF_SHARED;
        else r_old->flags |= HOL_TMF_HAS_PARENT;
    }
    k->minor_promoted++;
    return dst;
}

/* Iterative bottom-up post-order promotion + hash-cons deduplication for
 * CETTA_MAM_HC_ESCAPE_ONLY. Strict DAG height ordering guarantees O(|V|)
 * visits and O(depth) stack without recursion. */
static HolTerm *hk_minor_promote_term_escape(HolKernel *k, HolTerm *root) {
    if (!root || !(root->flags & HOL_TMF_NURSERY)) return root;
    if (root->mark == 2u) return nursery_get_fwd(k, root);
    if (HOL_UNLIKELY(k->mark_failed)) return root;
    size_t base = k->nmark;
    if (HOL_UNLIKELY(!mark_push(k, root, 0))) {
        k->mark_failed = true;
        return root;
    }
    root->mark = 1u;
    while (k->nmark > base && !k->mark_failed) {
        HolTerm *t = (HolTerm *)k->markstack[k->nmark - 1u];
        if (t->mark == 2u) {
            k->nmark--;
            continue;
        }
        HolTerm *l = t->u.node.l;
        if ((l->flags & HOL_TMF_NURSERY) && l->mark != 2u) {
            if (HOL_UNLIKELY(!mark_push(k, l, 0))) {
                k->mark_failed = true;
                break;
            }
            l->mark = 1u;
            continue;
        }
        HolTerm *r = t->u.node.r;
        if ((r->flags & HOL_TMF_NURSERY) && r->mark != 2u) {
            if (HOL_UNLIKELY(!mark_push(k, r, 0))) {
                k->mark_failed = true;
                break;
            }
            r->mark = 1u;
            continue;
        }
        k->nmark--;
        HolTerm *l_old = (l->flags & HOL_TMF_NURSERY) ? nursery_get_fwd(k, l) : l;
        HolTerm *r_old = (r->flags & HOL_TMF_NURSERY) ? nursery_get_fwd(k, r) : r;
        HolTerm *dst = minor_intern_term(k, t, l_old, r_old);
        if (HOL_UNLIKELY(!dst)) break;
        t->mark = 2u;
        nursery_set_fwd(k, t, dst);
    }
    if (HOL_UNLIKELY(k->mark_failed)) {
        k->nmark = base;
        return root;
    }
    return nursery_get_fwd(k, root);
}

HolTerm *hk_minor_promote_term(HolKernel *k, HolTerm *tm) {
    if (!tm || !(tm->flags & HOL_TMF_NURSERY)) return tm;
    if (k->mam.term_hash_scope == CETTA_MAM_HC_ESCAPE_ONLY)
        return hk_minor_promote_term_escape(k, tm);
    if (tm->mark == 1u) return nursery_get_fwd(k, tm);
    if (HOL_UNLIKELY(k->mark_failed)) return tm;
    HolTerm *dst = hk_term_old_alloc_gc(k);
    if (HOL_UNLIKELY(!dst)) {
        k->mark_failed = true;
        return tm;
    }
    *dst = *tm;
    dst->flags = (uint16_t)(tm->flags & ~HOL_TMF_NURSERY);
    dst->mark = 0;
    tm->mark = 1u;
    nursery_set_fwd(k, tm, dst);
    k->minor_promoted++;
    if (HOL_UNLIKELY(!mark_push(k, dst, MK_TERM))) k->mark_failed = true;
    return dst;
}

void hk_minor_promote_thm(HolKernel *k, HolThm *th) {
    if (!th || !(th->flags & HOL_THMF_YOUNG)) return;
    if (HOL_UNLIKELY(k->mark_failed)) return;
    if (th->concl && (th->concl->flags & HOL_TMF_NURSERY))
        th->concl = hk_minor_promote_term(k, th->concl);
    for (uint32_t i = 0; i < th->nhyps; i++) {
        if (th->hyps[i] && (th->hyps[i]->flags & HOL_TMF_NURSERY))
            th->hyps[i] = hk_minor_promote_term(k, th->hyps[i]);
    }
    if (HOL_LIKELY(!k->mark_failed))
        th->flags &= (uint8_t)~HOL_THMF_YOUNG;
}

static void minor_drain(HolKernel *k) {
    while (k->nmark && !k->mark_failed) {
        uintptr_t v = (uintptr_t)k->markstack[--k->nmark];
        HolTerm *t = (HolTerm *)(v & ~(uintptr_t)7u);
        for (;;) {
            HolTerm *l = t->u.node.l;
            if (l->flags & HOL_TMF_NURSERY)
                t->u.node.l = hk_minor_promote_term(k, l);
            HolTerm *r = t->u.node.r;
            if (!(r->flags & HOL_TMF_NURSERY)) break;
            if (r->mark == 1u) {
                t->u.node.r = nursery_get_fwd(k, r);
                break;
            }
            if (HOL_UNLIKELY(k->mark_failed)) break;
            HolTerm *nr = hk_term_old_alloc_gc(k);
            if (HOL_UNLIKELY(!nr)) {
                k->mark_failed = true;
                break;
            }
            *nr = *r;
            nr->flags = (uint16_t)(r->flags & ~HOL_TMF_NURSERY);
            nr->mark = 0;
            r->mark = 1u;
            nursery_set_fwd(k, r, nr);
            k->minor_promoted++;
            t->u.node.r = nr;
            t = nr;
        }
    }
}

static void nursery_clear_chunk_marks(CettaMamNurseryChunk *c) {
    HolTerm *slots = (HolTerm *)c->slots;
    for (size_t i = 0; i < c->used; i++) slots[i].mark = 0;
}

static void nursery_pin_chunk(HolKernel *k, CettaMamNurseryChunk *c) {
    HolTerm *slots = (HolTerm *)c->slots;
    for (size_t i = 0; i < c->used; i++) {
        slots[i].mark = 0;
        slots[i].flags &= (uint16_t)~HOL_TMF_NURSERY;
    }
    c->next = k->nursery_pinned;
    k->nursery_pinned = c;
}

bool hk_minor_gc(HolKernel *k, bool allow_major) {
    if (!k || !k->nursery_cur) return true;
    /* Minor GC must only run at safepoints outside active substitutions so
     * live substitution memo entries and stack pointers are never invalidated. */
    if (HOL_UNLIKELY(k->memo.active_depth > 0u)) return false;
    CettaMamNurseryChunk *cur = k->nursery_cur;
    cur->used = (size_t)(k->nursery_ptr - (HolTerm *)cur->slots);
    size_t total_nursery = cur->used + k->nursery_overflow_used;
    if (total_nursery == 0) return true;

    k->mark_failed = false;
    k->nmark = 0;
    k->minor_promoted = 0;
    k->minor_deduped = 0;

    for (uint32_t i = 0; i < k->nslots && !k->mark_failed; i++) {
        HolSlot *s = &k->slots[i];
        if (s->kind == HOL_KIND_TERM)
            s->obj = hk_minor_promote_term(k, (HolTerm *)s->obj);
        else if (s->kind == HOL_KIND_THM)
            hk_minor_promote_thm(k, (HolThm *)s->obj);
        minor_drain(k);
    }
    for (size_t i = 0; i < k->ndecls && !k->mark_failed; i++) {
        HolDecl *d = k->decls[i];
        if (d->body && (d->body->flags & HOL_TMF_NURSERY))
            d->body = hk_minor_promote_term(k, d->body);
        if (d->thm) hk_minor_promote_thm(k, d->thm);
        if (d->thm2) hk_minor_promote_thm(k, d->thm2);
        if (d->witness) hk_minor_promote_thm(k, d->witness);
        minor_drain(k);
    }
    for (size_t i = 0; i < k->nroots && !k->mark_failed; i++) {
        if (k->roots[i].minor_fn) {
            k->roots[i].minor_fn(k, k->roots[i].ctx, false);
            minor_drain(k);
        }
    }
    minor_drain(k);

    if (HOL_UNLIKELY(k->mark_failed)) {
        /* All-or-nothing OOM fallback: preserve every original nursery slot
         * untouched in nursery_pinned (swept by future major GCs) and disable
         * nursery allocation for the remainder of this kernel's lifetime. */
        nursery_clear_chunk_marks(cur);
        for (CettaMamNurseryChunk *ov = k->nursery_overflow; ov; ov = ov->next)
            nursery_clear_chunk_marks(ov);
        k->nmark = 0;
        k->allocations += total_nursery;
        k->term_count += total_nursery + k->minor_promoted;
        size_t add_bytes = (total_nursery + k->minor_promoted) * sizeof(HolTerm);
        k->bytes_live += add_bytes;
        k->bytes_since_gc += add_bytes;
        if (k->bytes_live > k->bytes_peak) k->bytes_peak = k->bytes_live;
        nursery_pin_chunk(k, cur);
        while (k->nursery_overflow) {
            CettaMamNurseryChunk *ov = k->nursery_overflow;
            k->nursery_overflow = ov->next;
            nursery_pin_chunk(k, ov);
        }
        k->nursery_cur = NULL;
        k->nursery_ptr = k->nursery_soft_end = k->nursery_end = NULL;
        k->nursery_overflow_used = 0;
        k->nursery_enabled = false;
        k->minor_gc_epoch++;
        hk_memo_reset_minor(k);
        return false;
    }

    for (size_t i = 0; i < k->nroots; i++) {
        if (k->roots[i].minor_fn)
            k->roots[i].minor_fn(k, k->roots[i].ctx, true);
    }

    size_t peak_before = k->bytes_live + total_nursery * sizeof(HolTerm);
    if (peak_before > k->bytes_peak) k->bytes_peak = peak_before;
    k->allocations += total_nursery;
    k->term_count += k->minor_promoted;
    size_t promoted_bytes = k->minor_promoted * sizeof(HolTerm);
    k->bytes_live += promoted_bytes;
    k->bytes_since_gc += promoted_bytes;
    if (k->bytes_live > k->bytes_peak) k->bytes_peak = k->bytes_live;

    cetta_mam_nursery_list_free(k->nursery_overflow);
    k->nursery_overflow = NULL;
    k->nursery_overflow_used = 0;

    /* Geometrically grow reusable nursery chunk up to target cache-budgeted cap. */
    size_t cur_soft = (size_t)(k->nursery_soft_end - (HolTerm *)cur->slots);
    if (allow_major && cur->used >= cur_soft && cur_soft < k->nursery_target_cap) {
        size_t nsoft = cur_soft * 2u;
        if (nsoft > k->nursery_target_cap) nsoft = k->nursery_target_cap;
        size_t headroom = nsoft / 4u;
        if (headroom < 4096u) headroom = 4096u;
        if (headroom > 131072u) headroom = 131072u;
        CettaMamNurseryChunk *nc =
            cetta_mam_nursery_chunk_new(nsoft + headroom, sizeof(HolTerm),
                                        k->mam.hugepages != 0u);
        if (nc) {
            cetta_mam_nursery_chunk_free(cur);
            cur = nc;
            k->nursery_cur = cur;
            k->nursery_soft_end = (HolTerm *)cur->slots + nsoft;
            k->nursery_end = (HolTerm *)cur->slots + cur->cap;
        }
    }
    cur->used = 0;
    k->nursery_ptr = (HolTerm *)cur->slots;
    k->minor_gc_epoch++;
    hk_memo_reset_minor(k);
    if (allow_major) {
        k->minor_gc_runs++;
        if (k->mam.diag && (k->minor_gc_runs <= 10u || (k->minor_gc_runs & 31u) == 0u)) {
            fprintf(stderr,
                    "[MAM-MINOR #%llu] promoted=%zu deduped=%zu /%zu (%.1f%%) old_terms=%zu live=%.1fMiB since=%.1fMiB\n",
                    (unsigned long long)k->minor_gc_runs, k->minor_promoted, k->minor_deduped, total_nursery,
                    total_nursery ? (100.0 * (double)k->minor_promoted / (double)total_nursery) : 0.0,
                    k->term_count, (double)k->bytes_live / (1024.0 * 1024.0),
                    (double)k->bytes_since_gc / (1024.0 * 1024.0));
        }
        if (k->bytes_since_gc > k->gc_threshold && k->bytes_since_gc * 3u > k->bytes_live * 2u)
            hol_gc(k);
    }
    return true;
}

void hk_nursery_disable(HolKernel *k) {
    if (!k) return;
    if (k->nursery_cur) (void)hk_minor_gc(k, false);
    if (k->nursery_cur) {
        cetta_mam_nursery_chunk_free(k->nursery_cur);
        k->nursery_cur = NULL;
    }
    k->nursery_ptr = k->nursery_soft_end = k->nursery_end = NULL;
    k->nursery_enabled = false;
}

static size_t deps_size(const HolDeps *d) { return sizeof(HolDeps) + (size_t)d->n * sizeof(HolDecl *); }

/* Sweeping happens in two phases so that it is all-or-nothing: every new
 * bucket array is allocated before any object is freed.  A partial sweep
 * could leave a dead object in a table whose referents were freed, and a
 * later hash-cons lookup could then resurrect it. */
static bool sweep_prepare(HolTable *t, size_t live, bool hugepages,
                          HolBucket **nb_out, size_t *nbuckets_out) {
    size_t nb = 128u; /* 128 * 7 = 896 slots */
    while (nb * (HOL_BUCKET_SLOTS * 3u) < live * 4u + 4u) nb *= 2u;
    /* Hysteresis: keep warm steady-state table capacity unless live dropped
     * sharply, eliminating mid-epoch rehashes while never growing past
     * t->nbuckets during a sweep. */
    if (t->nbuckets > nb) {
        if (live * 24u >= t->nbuckets * HOL_BUCKET_SLOTS) nb = t->nbuckets;
        else if (nb < t->nbuckets / 2u) nb = t->nbuckets / 2u;
    }
    HolBucket *buckets =
        (HolBucket *)cetta_mam_alloc_aligned64(nb * sizeof(HolBucket), hugepages, NULL);
    if (!buckets) return false;
    memset(buckets, 0, nb * sizeof(HolBucket));
    *nb_out = buckets;
    *nbuckets_out = nb;
    return true;
}

static void sweep_commit(HolKernel *k, HolTable *t, size_t mark_off, int kind,
                         HolBucket *nb, size_t nbuckets) {
    size_t mask = nbuckets - 1u;
    size_t live = 0;
    for (size_t bi = 0; bi < t->nbuckets; bi++) {
        if (bi + 2u < t->nbuckets) {
            const HolBucket *pf = &t->buckets[bi + 2u];
            uint8_t pcnt = pf->count;
            for (uint8_t s = 0; s < pcnt; s++) HOL_PREFETCH(pf->slot[s], 0, 0);
        }
        HolBucket *b = &t->buckets[bi];
        uint8_t cnt = b->count;
        for (uint8_t s = 0; s < cnt; s++) {
            void *o = b->slot[s];
            uint8_t *m = (uint8_t *)o + mark_off;
            if (*m) {
                live++;
                /* Slab-pooled objects keep mark=1 for hk_slab_sweep to clear linearly;
                 * heap-allocated overflow objects and HolDeps clear mark right here. */
                if (kind == MK_DEPS ||
                    (kind == MK_TYPE && ((HolType *)o)->nargs > HOL_TYPE_SLAB_MAX_ARGS) ||
                    (kind == MK_THM && ((HolThm *)o)->nhyps > HOL_THM_WIDE_MAX_HYPS))
                    *m = 0;
                if (kind == MK_DEPS) {
                    HolDeps *dp = (HolDeps *)o;
                    if (dp->mask && dp->mask < 64u) k->deps_by_mask[dp->mask] = dp;
                }
                size_t dst = (*(uint32_t *)o) & mask;
                while (nb[dst].count == HOL_BUCKET_SLOTS) dst = (dst + 1u) & mask;
                uint8_t pos = nb[dst].count++;
                nb[dst].tag[pos] = b->tag[s];
                nb[dst].slot[pos] = o;
            } else {
                switch (kind) {
                case MK_TYPE: {
                    HolType *ty = (HolType *)o;
                    size_t sz = sizeof(HolType) + (size_t)ty->nargs * sizeof(HolType *);
                    if (HOL_LIKELY(ty->nargs <= HOL_TYPE_SLAB_MAX_ARGS)) k->bytes_live -= sz;
                    else hk_dealloc(k, ty, sz);
                    break;
                }
                case MK_TERM:
                    /* Live/dead byte & count accounting for all terms (interned leaves
                     * and uninterned Comb/Abs) happens uniformly in hk_slab_sweep_terms. */
                    break;
                case MK_THM: {
                    HolThm *th = (HolThm *)o;
                    size_t sz = sizeof(HolThm) + (size_t)th->nhyps * sizeof(HolTerm *);
                    if (HOL_LIKELY(th->nhyps <= HOL_THM_WIDE_MAX_HYPS)) k->bytes_live -= sz;
                    else hk_dealloc(k, th, sz);
                    break;
                }
                default:
                    hk_dealloc(k, o, deps_size((HolDeps *)o));
                    break;
                }
            }
        }
    }
    k->bytes_live -= t->nbuckets * sizeof(HolBucket);
    free(t->buckets);
    t->buckets = nb;
    t->nbuckets = nbuckets;
    t->count = live;
    k->bytes_live += nbuckets * sizeof(HolBucket);
}

static void sweep_decls(HolKernel *k) {
    /* Live events are closed under ancestors, so the dead events of a
     * branch are a suffix of it: move each tip back to its last live event. */
    for (size_t i = 0; i < k->ndecls; i++) {
        HolDecl *d = k->decls[i];
        if (d->mark || !d->committed || d->branch->tip != d) continue;
        HolDecl *p = d->parent;
        while (p && p->branch == d->branch && !p->mark) p = p->parent;
        d->branch->tip = (p && p->branch == d->branch) ? p : NULL;
    }
    /* Remove dead events from the name chains (all still allocated). */
    for (size_t i = 0; i < k->ndecls; i++) {
        HolDecl *d = k->decls[i];
        if (d->mark || !d->committed || !d->name) continue;
        HolNameRec *nr = &k->names[d->name];
        HolDecl **heads[2] = {&nr->types, &nr->consts};
        for (int h = 0; h < 2; h++) {
            HolDecl **pp = heads[h];
            while (*pp) {
                if (!(*pp)->mark) *pp = (*pp)->next_same;
                else pp = &(*pp)->next_same;
            }
        }
    }
    size_t o = 0;
    for (size_t i = 0; i < k->ndecls; i++) {
        HolDecl *d = k->decls[i];
        if (d->mark) {
            d->mark = 0;
            d->index = (uint32_t)o;
            k->decls[o++] = d;
            continue;
        }
        if (--d->branch->refs == 0) hk_dealloc(k, d->branch, sizeof(HolBranch));
        hk_dealloc(k, d, sizeof(HolDecl));
    }
    k->ndecls = o;
}

void hol_gc(HolKernel *k) {
    if (!k) return;
    if (k->nursery_cur &&
        (k->nursery_ptr > (HolTerm *)k->nursery_cur->slots || k->nursery_overflow)) {
        (void)hk_minor_gc(k, false);
    }
    k->mark_failed = false;
    k->nmark = 0;
    memset(k->marked_count, 0, sizeof k->marked_count);
    mk(k, k->d_fun, MK_DECL);
    mk(k, k->d_bool, MK_DECL);
    mk(k, k->d_eq, MK_DECL);
    mk(k, k->bool_ty, MK_TYPE);
    mk(k, k->aty, MK_TYPE);
    for (uint32_t i = 0; i < k->nslots; i++) {
        HolSlot *s = &k->slots[i];
        switch (s->kind) {
        case HOL_KIND_TYPE: mk(k, s->obj, MK_TYPE); break;
        case HOL_KIND_TERM: mk(k, s->obj, MK_TERM); break;
        case HOL_KIND_THM: mk(k, s->obj, MK_THM); break;
        case HOL_KIND_ENV: mk(k, s->obj, MK_DECL); break;
        default: break;
        }
        mark_drain(k);
    }
    for (size_t i = 0; i < k->nroots; i++) {
        k->roots[i].fn(k, k->roots[i].ctx);
        mark_drain(k);
    }
    hk_journal_mark(k);
    mark_drain(k);
    mark_drain(k);
    if (k->mark_failed) {
        clear_all_marks(k);
        return;
    }
    size_t terms_before = k->term_count;
    size_t types_before = k->types.count;
    size_t thms_before = k->thm_count;
    HolTable *tabs[3] = {&k->terms, &k->types, &k->deps};
    size_t offs[3] = {offsetof(HolTerm, mark), offsetof(HolType, mark), offsetof(HolDeps, mark)};
    int kinds[3] = {MK_TERM, MK_TYPE, MK_DEPS};
    HolBucket *nb[3] = {0};
    size_t nbuckets[3];
    bool hp = k->mam.hugepages != 0u;
    for (int i = 0; i < 3; i++) {
        size_t est_live = k->marked_count[kinds[i]];
        if (i == 0 && est_live > k->terms.count) est_live = k->terms.count;
        if (!sweep_prepare(tabs[i], est_live, hp, &nb[i], &nbuckets[i])) {
            for (int j = 0; j < i; j++) free(nb[j]);
            clear_all_marks(k);
            return;
        }
    }
    memset(k->deps_by_mask, 0, sizeof k->deps_by_mask);
    for (int i = 0; i < 3; i++)
        sweep_commit(k, tabs[i], offs[i], kinds[i], nb[i], nbuckets[i]);
    hk_slab_sweep_terms(k, &k->term_pool);
    hk_nursery_sweep_pinned(k);
    hk_slab_sweep_thms(k, &k->thm_pool);
    hk_slab_sweep_thms(k, &k->thm_wide_pool);
    {
        size_t nlive_ov = 0;
        for (size_t i = 0; i < k->nthm_overflow; i++) {
            HolThm *th = k->thm_overflow[i];
            if (th->mark) {
                th->mark = 0;
                th->flags &= (uint8_t)~HOL_THMF_YOUNG;
                k->thm_overflow[nlive_ov++] = th;
            } else {
                k->thm_count--;
                hk_dealloc(k, th, sizeof(HolThm) + (size_t)th->nhyps * sizeof(HolTerm *));
            }
        }
        k->nthm_overflow = nlive_ov;
    }
    hk_slab_sweep(&k->type_pool, offsetof(HolType, mark));
    sweep_decls(k);
    for (size_t i = 0; i < k->nroots; i++) {
        if (k->roots[i].minor_fn) k->roots[i].minor_fn(k, k->roots[i].ctx, true);
    }
    k->gc_runs++;
    k->gc_epoch++;
    k->minor_gc_epoch++;
    memset(k->eq_cache, 0, sizeof k->eq_cache);
    memset(k->fun_cache, 0, sizeof k->fun_cache);
    if (k->mam.diag) {
        fprintf(stderr,
                "[MAM-GC #%llu] terms=%zu/%zu (int=%zu nb=%zu tbl=%.1fMiB) types=%zu/%zu "
                "thms=%zu/%zu live=%.1fMiB since=%.1fMiB\n",
                (unsigned long long)k->gc_runs, k->term_count, terms_before,
                k->terms.count, k->terms.nbuckets,
                (double)(k->terms.nbuckets * sizeof(HolBucket)) / (1024.0 * 1024.0),
                k->types.count, types_before, k->thm_count, thms_before,
                (double)k->bytes_live / (1024.0 * 1024.0),
                (double)k->bytes_since_gc / (1024.0 * 1024.0));
    }
    k->bytes_since_gc = 0;
    hk_memo_reset_major(k);
}

void hk_maybe_gc(HolKernel *k) {
    if (k->nursery_cur && (k->nursery_ptr >= k->nursery_soft_end || k->nursery_overflow))
        (void)hk_minor_gc(k, true);
    else if (k->bytes_since_gc > k->gc_threshold && k->bytes_since_gc * 3u > k->bytes_live * 2u)
        hol_gc(k);
}

int hk_root_add_minor(HolKernel *k, HolRootFn fn, HolMinorRootFn minor_fn, void *ctx) {
    if (!minor_fn) hk_nursery_disable(k);
    if (k->nroots == k->caproots) {
        size_t ncap = k->caproots ? k->caproots * 2 : 8;
        HolRootRec *nr = (HolRootRec *)realloc(k->roots, ncap * sizeof(HolRootRec));
        if (!nr) { hk_fail(k, HOL_NOMEM, HOL_R_NOMEM); return -1; }
        k->roots = nr;
        k->caproots = ncap;
    }
    k->roots[k->nroots].fn = fn;
    k->roots[k->nroots].minor_fn = minor_fn;
    k->roots[k->nroots].ctx = ctx;
    k->nroots++;
    return 0;
}

int hk_root_add(HolKernel *k, HolRootFn fn, void *ctx) {
    return hk_root_add_minor(k, fn, NULL, ctx);
}

void hk_root_remove(HolKernel *k, HolRootFn fn, void *ctx) {
    for (size_t i = 0; i < k->nroots; i++)
        if (k->roots[i].fn == fn && k->roots[i].ctx == ctx) {
            k->roots[i] = k->roots[--k->nroots];
            return;
        }
}

/* ------------------------------------------------------------------------ */
/* References and owners                                                     */
/* ------------------------------------------------------------------------ */

#define REF_INDEX(r) ((uint32_t)((r) & 0xffffffffu))
#define REF_GEN(r) ((uint32_t)(((r) >> 32) & 0xfffu))
#define REF_KIND(r) ((uint32_t)(((r) >> 44) & 0xfu))
#define REF_TAG(r) ((uint16_t)((r) >> 48))
#define GEN_RETIRE 0xfffu

#define OWNER_MASK UINT32_C(0xffffff)
#define OWNER_INDEX(o) ((uint32_t)((o) & OWNER_MASK))
#define OWNER_GENERATION(o) ((uint32_t)(((o) >> 24) & OWNER_MASK))

static bool owner_index(HolKernel *k, HolOwner owner, uint32_t *out) {
    if (owner == HOL_OWNER_KERNEL) { *out = 0; return true; }
    if ((uint16_t)(owner >> 48) != k->tag) {
        hk_fail(k, HOL_FOREIGN, HOL_R_FOREIGN_KERNEL);
        return false;
    }
    uint32_t index = OWNER_INDEX(owner);
    if (!index || index >= k->nowners || !k->owners[index].live ||
        k->owners[index].generation != OWNER_GENERATION(owner)) {
        hk_fail(k, HOL_STALE, HOL_R_BAD_HANDLE);
        return false;
    }
    *out = index;
    return true;
}

static void owner_link(HolKernel *k, uint32_t idx, uint32_t o) {
    HolSlot *s = &k->slots[idx];
    s->owner = o;
    s->prev = 0;
    s->next = k->owners[o].head;
    if (s->next) k->slots[s->next - 1].prev = idx + 1;
    k->owners[o].head = idx + 1;
}

static void owner_unlink(HolKernel *k, uint32_t idx) {
    HolSlot *s = &k->slots[idx];
    if (s->prev) k->slots[s->prev - 1].next = s->next;
    else k->owners[s->owner].head = s->next;
    if (s->next) k->slots[s->next - 1].prev = s->prev;
    s->next = s->prev = 0;
}

HolRef hk_ref_new(HolKernel *k, HolKind kind, void *obj, uint64_t event) {
    uint32_t idx;
    if (k->free_slot) {
        idx = k->free_slot - 1;
        k->free_slot = k->slots[idx].next;
    } else {
        if (k->nslots == UINT32_MAX - 1) { hk_fail(k, HOL_LIMIT, HOL_R_BAD_HANDLE); return 0; }
        if (k->nslots == k->capslots) {
            uint32_t ncap = k->capslots ? k->capslots * 2 : 256;
            HolSlot *ns = (HolSlot *)hk_realloc(k, k->slots, k->capslots * sizeof(HolSlot),
                                                 (size_t)ncap * sizeof(HolSlot));
            if (!ns) return 0;
            k->slots = ns;
            k->capslots = ncap;
        }
        idx = k->nslots++;
        memset(&k->slots[idx], 0, sizeof(HolSlot));
    }
    HolSlot *s = &k->slots[idx];
    if (kind == HOL_KIND_THM && obj)
        ((HolThm *)obj)->flags &= (uint8_t)~HOL_THMF_LINEAR;
    s->obj = obj;
    s->event = event;
    s->kind = (uint8_t)kind;
    s->next = s->prev = 0;
    uint32_t o = OWNER_INDEX(k->cur_owner);
    owner_link(k, idx, o);
    k->live_refs++;
    return ((uint64_t)k->tag << 48) | ((uint64_t)kind << 44) |
           ((uint64_t)(s->gen & 0xfffu) << 32) | (uint64_t)(idx + 1);
}

static HolSlot *ref_slot(HolKernel *k, HolRef r, uint32_t *idx_out) {
    if (!r) { hk_fail(k, HOL_MALFORMED, HOL_R_NULL_ARG); return NULL; }
    if (REF_TAG(r) != k->tag) { hk_fail(k, HOL_FOREIGN, HOL_R_FOREIGN_KERNEL); return NULL; }
    uint32_t idx = REF_INDEX(r);
    if (idx == 0 || idx > k->nslots) { hk_fail(k, HOL_STALE, HOL_R_FUTURE_HANDLE); return NULL; }
    idx--;
    HolSlot *s = &k->slots[idx];
    uint32_t g = REF_GEN(r), sg = s->gen & 0xfffu;
    if (s->kind == HOL_KIND_NONE || g != sg) {
        if (g < sg || (g == sg && s->kind == HOL_KIND_NONE))
            hk_fail(k, HOL_STALE, HOL_R_STALE_HANDLE);
        else hk_fail(k, HOL_STALE, HOL_R_FUTURE_HANDLE);
        return NULL;
    }
    if (REF_KIND(r) != s->kind) { hk_fail(k, HOL_MALFORMED, HOL_R_BAD_HANDLE); return NULL; }
    *idx_out = idx;
    return s;
}

void *hk_ref_get(HolKernel *k, HolRef r, HolKind kind, uint64_t *event) {
    uint32_t idx;
    HolSlot *s = ref_slot(k, r, &idx);
    if (!s) return NULL;
    if (s->kind != kind) return hk_fail(k, HOL_MALFORMED, HOL_R_WRONG_KIND);
    if (event) *event = s->event;
    return s->obj;
}

static void slot_release(HolKernel *k, uint32_t idx) {
    HolSlot *s = &k->slots[idx];
    owner_unlink(k, idx);
    s->kind = HOL_KIND_NONE;
    s->obj = NULL;
    s->gen++;
    k->live_refs--;
    if ((s->gen & 0xfffu) >= GEN_RETIRE) {
        s->retired = 1; /* never reissued */
        return;
    }
    s->next = k->free_slot;
    k->free_slot = idx + 1;
}

/* Internal: release without touching the call status (error paths). */
void hk_ref_drop(HolKernel *k, HolRef ref) {
    HolStatus saved = k->status;
    HolReason saved_r = k->reason;
    uint32_t idx;
    if (ref_slot(k, ref, &idx)) slot_release(k, idx);
    k->status = saved;
    k->reason = saved_r;
}

/* Internal: kind of a valid reference, NONE otherwise; status untouched. */
HolKind hk_ref_kind(HolKernel *k, HolRef ref) {
    HolStatus saved = k->status;
    HolReason saved_r = k->reason;
    uint32_t idx;
    HolSlot *s = ref_slot(k, ref, &idx);
    k->status = saved;
    k->reason = saved_r;
    return s ? (HolKind)s->kind : HOL_KIND_NONE;
}

HolStatus hol_ref_release(HolKernel *k, HolRef ref) {
    if (!k) return HOL_MALFORMED;
    hk_begin_call(k);
    uint32_t idx;
    if (!ref_slot(k, ref, &idx)) return k->status;
    slot_release(k, idx);
    return HOL_OK;
}

HolKind hol_ref_kind(HolKernel *k, HolRef ref) {
    if (!k) return HOL_KIND_NONE;
    hk_begin_call(k);
    uint32_t idx;
    HolSlot *s = ref_slot(k, ref, &idx);
    return s ? (HolKind)s->kind : HOL_KIND_NONE;
}

HolStatus hol_ref_dup(HolKernel *k, HolRef ref, HolRef *out) {
    if (!k || !out) return HOL_MALFORMED;
    hk_begin_call(k);
    uint32_t idx;
    HolSlot *s = ref_slot(k, ref, &idx);
    if (!s) return k->status;
    HolRef r = hk_ref_new(k, (HolKind)s->kind, s->obj, s->event);
    if (!r) return k->status;
    *out = r;
    return HOL_OK;
}

HolStatus hol_ref_move(HolKernel *k, HolRef ref, HolOwner owner) {
    if (!k) return HOL_MALFORMED;
    hk_begin_call(k);
    uint32_t idx;
    if (!ref_slot(k, ref, &idx)) return k->status;
    uint32_t owner_idx;
    if (!owner_index(k, owner, &owner_idx)) return k->status;
    owner_unlink(k, idx);
    owner_link(k, idx, owner_idx);
    return HOL_OK;
}

HolOwner hol_owner_new(HolKernel *k) {
    if (!k) return 0;
    hk_begin_call(k);
    uint32_t index;
    if (k->free_owner) {
        index = k->free_owner;
        k->free_owner = k->owners[index].next_free;
    } else {
      if (k->nowners > OWNER_MASK) {
        hk_fail(k, HOL_LIMIT, HOL_R_BAD_HANDLE);
        return 0;
      }
      if (k->nowners == k->capowners) {
        uint32_t ncap = k->capowners < (OWNER_MASK + 1u) / 2u
            ? k->capowners * 2u : OWNER_MASK + 1u;
        HolOwnerRec *no = (HolOwnerRec *)hk_realloc(k, k->owners, k->capowners * sizeof(HolOwnerRec),
                                                     (size_t)ncap * sizeof(HolOwnerRec));
        if (!no) return 0;
        k->owners = no;
        k->capowners = ncap;
      }
      index = k->nowners++;
      memset(&k->owners[index], 0, sizeof k->owners[index]);
    }
    k->owners[index].head = 0;
    k->owners[index].next_free = 0;
    k->owners[index].live = 1;
    return ((uint64_t)k->tag << 48) |
           ((uint64_t)k->owners[index].generation << 24) | index;
}

HolOwner hol_owner_set_current(HolKernel *k, HolOwner owner) {
    if (!k) return HOL_OWNER_KERNEL;
    hk_begin_call(k);
    HolOwner prev = k->cur_owner;
    uint32_t index;
    if (owner_index(k, owner, &index)) k->cur_owner = owner;
    return prev;
}

HolStatus hol_owner_release(HolKernel *k, HolOwner owner) {
    if (!k) return HOL_MALFORMED;
    hk_begin_call(k);
    if (owner == HOL_OWNER_KERNEL) {
        hk_fail(k, HOL_STALE, HOL_R_BAD_HANDLE);
        return k->status;
    }
    uint32_t index;
    if (!owner_index(k, owner, &index)) return k->status;
    HolOwnerRec *record = &k->owners[index];
    while (record->head) slot_release(k, record->head - 1);
    record->live = 0;
    if (record->generation < OWNER_MASK) {
        record->generation++;
        record->next_free = k->free_owner;
        k->free_owner = index;
    } /* Exhausted generations are retired, never wrapped. */
    if (k->cur_owner == owner) k->cur_owner = HOL_OWNER_KERNEL;
    return HOL_OK;
}

void hk_handles_free(HolKernel *k) {
    hk_dealloc(k, k->slots, k->capslots * sizeof(HolSlot));
    hk_dealloc(k, k->owners, k->capowners * sizeof(HolOwnerRec));
    k->slots = NULL;
    k->owners = NULL;
    k->nslots = k->capslots = k->nowners = k->capowners = k->free_owner = 0;
}
