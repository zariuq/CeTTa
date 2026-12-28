/* tcalc_rendezvous.c - standalone keyed reflective rendezvous engine.
 *
 * Uses CettaShardedRendezvous (with CETTA_SHARDED_RENDEZVOUS_NO_ARENA,
 * shard_count = 1 in Phase 1) and SpaceObserverKind with zero dependency
 * on host atom arenas or language-specific constructors. */
#include "tcalc_rendezvous.h"
#include "tcalc_term_memo.h"

#define CETTA_SHARDED_RENDEZVOUS_NO_ARENA
#include "../../src/sharded_rendezvous.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

/* ======================================================================
 * Internal types
 * ====================================================================== */

typedef struct TcBucketKey {
    TcTerm msg_head;
    uint8_t msg_arity;
    uint8_t key_count;
    uint16_t key_mask;
    TcTerm keys[TC_REND_MAX_KEYS];
} TcBucketKey;

typedef struct TcWaiterNode TcWaiterNode;
typedef struct TcMsgLive TcMsgLive;
typedef struct TcMsgSlot TcMsgSlot;
typedef struct TcRelEntry TcRelEntry;
typedef struct TcBucketMeta TcBucketMeta;

struct TcBucketMeta {
    TcBucketKey key;
    CettaRendezvousBucket *bucket;
    TcBucketMeta *all_next;
    TcBucketMeta *active_prev;
    TcBucketMeta *active_next;
    TcBucketMeta *dirty_next;
    bool in_active;
    bool dirty;
    bool in_dirty;
    bool has_cached;
    uint32_t heap_idx; /* UINT32_MAX when not in canonical-min heap */
    /* Cached delta_pure_cmp-best firing inside this bucket */
    TcWaiterNode *best_waiter;
    TcMsgLive *best_msg;
    TcTerm best_t[2];
    uint32_t best_nt;
    TcTerm *best_m;
    uint32_t best_nm;
    uint32_t best_m_cap;
};

struct TcWaiterNode {
    CettaRendezvousNode link;
    TcBucketMeta *meta;
    const TcKeyedAction *act;
    uint32_t copies;
    TcWaiterNode *free_next;
};

struct TcMsgSlot {
    CettaRendezvousNode link;
    TcBucketMeta *meta;
    TcMsgLive *owner;
    TcMsgSlot *next_slot;
    TcMsgSlot *free_next;
};

struct TcMsgLive {
    TcTerm msg;
    uint32_t copies;
    TcRelEntry *rel;
    TcMsgLive *rel_prev;
    TcMsgLive *rel_next;
    TcMsgSlot inline_slot;
    bool inline_used;
    TcMsgSlot *extra_slots;
    TcMsgLive *free_next;
};

struct TcRelEntry {
    TcTerm head;
    uint8_t arity;
    TcMsgLive *live_head;
    TcMsgLive *live_tail;
    uint16_t *schemas;
    uint32_t schema_count;
    uint32_t schema_cap;
};

enum {
    TC_ROLE_DATA = 0,
    TC_ROLE_WAITER = 1
};

enum {
    TC_ATOM_TOMBSTONE = UINT32_MAX
};

typedef struct TcLiveAtom {
    TcTerm atom; /* 0 = empty, TC_ATOM_TOMBSTONE = deleted */
    uint32_t copies;
    uint8_t role;
    TcWaiterNode *waiter;
    TcMsgLive *msg;
} TcLiveAtom;

typedef struct TcActionSlot {
    TcTerm code; /* 0 = empty */
    bool declined;
    TcKeyedAction *act;
} TcActionSlot;

typedef struct TcRelSlot {
    uint64_t key; /* 0 = empty; ((uint64_t)head << 8) | arity */
    TcRelEntry *entry;
} TcRelSlot;

typedef struct TcDeltaScratch {
    TcTerm raw_t[2];
    uint32_t raw_nt;
    TcTerm *raw_m;
    uint32_t raw_nm;
    uint32_t raw_m_cap;
    TcTerm t[2];
    uint32_t nt;
    TcTerm *m;
    uint32_t nm;
    uint32_t m_cap;
} TcDeltaScratch;

struct TcRendezvousIndex {
    TcTerms *terms;
    ProgramView view;
    TcBinder *binder;
    TcNormSnapshot norm_saved;
    bool norm_pushed;

    CettaShardedRendezvous table;
    TcBucketMeta *all_buckets;
    TcBucketMeta *active_head;
    TcBucketMeta *active_tail;
    uint64_t active_count;

    /* Live multiset open-addressed map */
    TcLiveAtom *atoms;
    size_t atom_cap;
    size_t atom_used;
    size_t atom_tombstones;
    uint64_t total_atoms;

    /* Memoized action classifier table */
    TcActionSlot *actions;
    size_t action_cap;
    size_t action_used;
    uint64_t action_hits;
    uint64_t action_misses;

    /* Relation (head, arity) -> live message list + active key masks */
    TcRelSlot *rels;
    size_t rel_cap;
    size_t rel_used;

    /* Canonical-min heap & top-3 state summary */
    TcBucketMeta **heap;
    size_t heap_len;
    size_t heap_cap;
    TcBucketMeta *dirty_head;
    bool heap_initialized;
    TcTerm top_atom[3];
    uint32_t top_cnt[3];
    size_t top_len;
    bool top_valid;

    /* Reusable scratch buffers */
    TcTerm *buf_atoms;
    size_t buf_atoms_cap;
    size_t *dfs_stack;
    size_t dfs_cap;
    TcDeltaScratch scratch_a;
    TcDeltaScratch scratch_b;

    /* Freelists */
    TcWaiterNode *free_waiters;
    TcMsgLive *free_msgs;
    TcMsgSlot *free_slots;

    uint64_t steps_fired;
};

/* ======================================================================
 * Small helpers: hashing, term words, sorting
 * ====================================================================== */

static inline uint64_t splitmix64(uint64_t x) {
    x += UINT64_C(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static uint64_t bucket_key_hash(const TcBucketKey *k) {
    uint64_t h = ((uint64_t)k->msg_head << 32) ^
                 ((uint64_t)k->msg_arity << 16) ^
                 (uint64_t)k->key_mask;
    h = splitmix64(h);
    for (uint8_t i = 0; i < k->key_count; ++i) {
        h = splitmix64(h ^ ((uint64_t)k->keys[i] * UINT64_C(0x9e3779b97f4a7c15)));
    }
    return h;
}

static bool bucket_key_eq(const void *stored_key, const void *lookup_key, void *ctx) {
    (void)ctx;
    const TcBucketMeta *meta = (const TcBucketMeta *)stored_key;
    const TcBucketKey *a = &meta->key;
    const TcBucketKey *b = (const TcBucketKey *)lookup_key;
    if (a->msg_head != b->msg_head || a->msg_arity != b->msg_arity ||
        a->key_mask != b->key_mask || a->key_count != b->key_count)
        return false;
    for (uint8_t i = 0; i < a->key_count; ++i) {
        if (a->keys[i] != b->keys[i]) return false;
    }
    return true;
}

static void *bucket_key_copy(void *unused_alloc, const void *lookup_key, void *ctx) {
    (void)unused_alloc;
    TcRendezvousIndex *idx = (TcRendezvousIndex *)ctx;
    TcBucketMeta *meta = calloc(1u, sizeof(*meta));
    if (!meta) return NULL;
    meta->key = *(const TcBucketKey *)lookup_key;
    meta->heap_idx = UINT32_MAX;
    meta->all_next = idx->all_buckets;
    idx->all_buckets = meta;
    return meta;
}

static bool is_word(const TcTerms *t, TcTerm id, const char *name) {
    if (tc_kind(t, id) != TC_SYMBOL) return false;
    size_t n = 0;
    const char *s = tc_bytes(t, id, &n);
    size_t want = strlen(name);
    return n == want && memcmp(s, name, want) == 0;
}

static bool is_norm_active_head(const TcTerms *t, TcTerm head) {
    for (uint32_t i = 0; i < t->norm_count; ++i) {
        TcNormEntry e = tc_norm_entry_at(t, i);
        if (e.head == head) return true;
    }
    return false;
}

static bool is_any_norm_ctor(const TcTerms *t, TcTerm head) {
    for (uint32_t i = 0; i < t->norm_count; ++i) {
        TcNormEntry e = tc_norm_entry_at(t, i);
        if (e.head == head) return true;
        if (e.norm_kind == TC_NORM_CANCEL && e.aux == head) return true;
    }
    return false;
}

static bool reserve_terms_u32(TcTerm **buf, uint32_t *cap, uint32_t need) {
    if (need <= *cap) return true;
    size_t ncap = *cap ? (size_t)*cap : 8u;
    while (ncap < (size_t)need) {
        if (ncap > UINT32_MAX / 2u || ncap > SIZE_MAX / 2u / sizeof(**buf)) return false;
        ncap *= 2u;
    }
    TcTerm *grown = realloc(*buf, ncap * sizeof(**buf));
    if (!grown) return false;
    *buf = grown;
    *cap = (uint32_t)ncap;
    return true;
}

static bool sort_terms(const TcTerms *t, TcTerm *a, size_t n) {
    if (n <= 1u) return true;
    if (n <= 16u) {
        for (size_t i = 1u; i < n; ++i) {
            TcTerm v = a[i];
            size_t j = i;
            while (j > 0u && tc_term_order(t, a[j - 1u], v) > 0) {
                a[j] = a[j - 1u];
                --j;
            }
            a[j] = v;
        }
        return true;
    }
    TcTerm *tmp = malloc(n * sizeof(*tmp));
    if (!tmp) return false;
    for (size_t width = 1u; width < n; width *= 2u) {
        for (size_t lo = 0u; lo < n; lo += 2u * width) {
            size_t mid = lo + width < n ? lo + width : n;
            size_t hi = lo + 2u * width < n ? lo + 2u * width : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                if (tc_term_order(t, a[i], a[j]) <= 0) tmp[k++] = a[i++];
                else tmp[k++] = a[j++];
            }
            while (i < mid) tmp[k++] = a[i++];
            while (j < hi) tmp[k++] = a[j++];
        }
        memcpy(a, tmp, n * sizeof(*a));
    }
    free(tmp);
    return true;
}

static bool sort_term_ids(TcTerm *a, size_t n) {
    if (n <= 1u) return true;
    if (n <= 16u) {
        for (size_t i = 1u; i < n; ++i) {
            TcTerm v = a[i];
            size_t j = i;
            while (j > 0u && a[j - 1u] > v) {
                a[j] = a[j - 1u];
                --j;
            }
            a[j] = v;
        }
        return true;
    }
    TcTerm *tmp = malloc(n * sizeof(*tmp));
    if (!tmp) return false;
    for (size_t width = 1u; width < n; width *= 2u) {
        for (size_t lo = 0u; lo < n; lo += 2u * width) {
            size_t mid = lo + width < n ? lo + width : n;
            size_t hi = lo + 2u * width < n ? lo + 2u * width : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                if (a[i] <= a[j]) tmp[k++] = a[i++];
                else tmp[k++] = a[j++];
            }
            while (i < mid) tmp[k++] = a[i++];
            while (j < hi) tmp[k++] = a[j++];
        }
        memcpy(a, tmp, n * sizeof(*a));
    }
    free(tmp);
    return true;
}

/* ======================================================================
 * Normalization law push/pop & iterative bottom-up normalizer
 * ====================================================================== */

static bool activate_norms(TcTerms *t,
                           const TcNormCancel *cancels, size_t ncancels,
                           const TcNormCarrier *carriers, size_t ncarriers) {
    size_t total = ncancels + ncarriers;
    if (total > UINT32_MAX) { t->failed = true; return false; }
    if (total > TC_NORM_INLINE) {
        size_t need = total - TC_NORM_INLINE;
        if (need > t->norm_extra_cap) {
            TcNormEntry *grown = realloc(t->norm_extra, need * sizeof(*grown));
            if (!grown) { t->failed = true; return false; }
            t->norm_extra = grown;
            t->norm_extra_cap = need;
        }
    }
    uint32_t idx = 0u;
    uint32_t open_idx = UINT32_MAX;
    for (size_t i = 0u; i < ncancels; ++i) {
        TcNormEntry e = {
            .head = cancels[i].outer,
            .aux = cancels[i].inner,
            .norm_kind = TC_NORM_CANCEL,
            .coll_kind = TC_NOT_COLLECTION,
            .flatten = false,
            .open = false,
        };
        if (idx < TC_NORM_INLINE) t->norm_inline[idx] = e;
        else t->norm_extra[idx - TC_NORM_INLINE] = e;
        ++idx;
    }
    for (size_t i = 0u; i < ncarriers; ++i) {
        TcNormEntry e = {
            .head = carriers[i].head,
            .aux = carriers[i].unit,
            .norm_kind = TC_NORM_CARRIER,
            .coll_kind = (uint8_t)carriers[i].kind,
            .flatten = carriers[i].flatten,
            .open = carriers[i].open,
        };
        if (carriers[i].open) open_idx = idx;
        if (idx < TC_NORM_INLINE) t->norm_inline[idx] = e;
        else t->norm_extra[idx - TC_NORM_INLINE] = e;
        ++idx;
    }
    t->norm_count = idx;
    t->norm_open_idx = open_idx;
    return true;
}

static bool push_norms(TcTerms *t, TcNormSnapshot *saved,
                       const TcNormCancel *cancels, size_t ncancels,
                       const TcNormCarrier *carriers, size_t ncarriers) {
    uint32_t old_count = t->norm_count;
    uint32_t old_open = t->norm_open_idx;
    TcNormEntry old_inline[TC_NORM_INLINE];
    uint32_t inl = old_count < TC_NORM_INLINE ? old_count : TC_NORM_INLINE;
    for (uint32_t i = 0u; i < inl; ++i) old_inline[i] = t->norm_inline[i];
    TcNormEntry *copy = NULL;
    size_t extra_n = 0u;
    if (old_count > TC_NORM_INLINE) {
        extra_n = (size_t)(old_count - TC_NORM_INLINE);
        copy = malloc(extra_n * sizeof(*copy));
        if (!copy) { t->failed = true; return false; }
        if (t->norm_extra) memcpy(copy, t->norm_extra, extra_n * sizeof(*copy));
    }
    if (!activate_norms(t, cancels, ncancels, carriers, ncarriers)) {
        free(copy);
        return false;
    }
    saved->count = old_count;
    saved->open_idx = old_open;
    for (uint32_t i = 0u; i < inl; ++i) saved->inline_entries[i] = old_inline[i];
    free(saved->extra);
    saved->extra = copy;
    saved->extra_len = extra_n;
    tc_terms_reset_binder(t);
    return true;
}

static void pop_norms(TcTerms *t, const TcNormSnapshot *saved) {
    bool changed = t->norm_count != saved->count ||
                   t->norm_open_idx != saved->open_idx ||
                   t->norm_count != 0u;
    t->norm_count = saved->count;
    t->norm_open_idx = saved->open_idx;
    uint32_t inl = saved->count < TC_NORM_INLINE ? saved->count : TC_NORM_INLINE;
    for (uint32_t i = 0u; i < inl; ++i) t->norm_inline[i] = saved->inline_entries[i];
    if (saved->extra_len && saved->extra && t->norm_extra &&
        saved->extra_len <= t->norm_extra_cap) {
        memcpy(t->norm_extra, saved->extra, saved->extra_len * sizeof(*saved->extra));
    }
    if (changed) tc_terms_reset_binder(t);
}

typedef struct NormFrame {
    TcTerm orig;
    uint32_t next;
    uint32_t len;
    size_t base;
    bool changed;
} NormFrame;

/* Bottom-up normalization reusing `tc_expression` under active `t->norm_count`. */
static TcTerm normalize_term_bottom_up(TcTerms *t, TcTerm root) {
    if (!root || !t->norm_count) return root;
    if (tc_kind(t, root) != TC_EXPRESSION || tc_length(t, root) == 0u || tc_is_number(t, root))
        return root;

    TcTermMemo memo = {0};
    NormFrame *frames = NULL;
    size_t f_len = 0u, f_cap = 0u;
    TcTerm *out = NULL;
    size_t o_len = 0u, o_cap = 0u;
    TcTerm cur = root;
    TcTerm res = 0u;
    bool ok = true;

    for (;;) {
        if (cur) {
            if (tc_kind(t, cur) != TC_EXPRESSION || tc_length(t, cur) == 0u || tc_is_number(t, cur)) {
                res = cur;
            } else {
                TcTerm cached = tc_memo_get(&memo, cur);
                if (cached) {
                    res = cached;
                } else {
                    if (f_len == f_cap) {
                        size_t nc = f_cap ? f_cap * 2u : 16u;
                        NormFrame *nf = realloc(frames, nc * sizeof(*nf));
                        if (!nf) { ok = false; break; }
                        frames = nf;
                        f_cap = nc;
                    }
                    uint32_t len = tc_length(t, cur);
                    frames[f_len++] = (NormFrame){cur, 0u, len, o_len, false};
                    cur = tc_item(t, cur, 0u);
                    continue;
                }
            }
        }
        if (f_len == 0u) break;
        NormFrame *f = &frames[f_len - 1u];
        if (o_len == o_cap) {
            size_t nc = o_cap ? o_cap * 2u : 32u;
            TcTerm *no = realloc(out, nc * sizeof(*no));
            if (!no) { ok = false; break; }
            out = no;
            o_cap = nc;
        }
        out[o_len++] = res;
        if (res != tc_item(t, f->orig, f->next)) f->changed = true;
        ++f->next;
        if (f->next < f->len) {
            cur = tc_item(t, f->orig, f->next);
            continue;
        }
        TcTerm head = out[f->base];
        if (f->changed || is_norm_active_head(t, head)) {
            res = tc_expression(t, out + f->base, f->len);
            if (!res || t->failed) { ok = false; break; }
        } else {
            res = f->orig;
        }
        if (!tc_memo_put(&memo, f->orig, res)) { ok = false; break; }
        o_len = f->base;
        --f_len;
        cur = 0u;
    }

    free(frames);
    free(out);
    free(memo.slots);
    return ok && !t->failed ? res : 0u;
}

/* ======================================================================
 * Eligibility & head blocking
 * ====================================================================== */

bool tc_rendezvous_head_blocked(const TcTerms *t, const ProgramView *v, TcTerm head) {
    if (!t || !v || !head) return true;
    if (v->rules == 0u) return false;
    for (size_t ri = 0u; ri < v->rules; ++ri) {
        TcStoredRule r = v->rule[ri];
        for (uint32_t k = 0u; k < r.takes + r.reads; ++k) {
            TcTerm pat = v->term[r.terms + k];
            if (tc_kind(t, pat) != TC_EXPRESSION || tc_length(t, pat) == 0u)
                return true;
            TcTerm ph = tc_item(t, pat, 0u);
            if (tc_kind(t, ph) != TC_SYMBOL || ph == head)
                return true;
        }
        for (uint32_t ci = 0u; ci < r.check_count; ++ci) {
            const uint64_t *w = v->check + 4u * ((size_t)r.checks + ci);
            TcCheckKind ck = (TcCheckKind)w[0];
            if (tc_check_reads_space(ck)) {
                TcTerm pat = (TcTerm)w[1];
                if (tc_kind(t, pat) != TC_EXPRESSION || tc_length(t, pat) == 0u)
                    return true;
                TcTerm ph = tc_item(t, pat, 0u);
                if (tc_kind(t, ph) != TC_SYMBOL || ph == head)
                    return true;
            }
        }
    }
    return false;
}

/* Strict whitelist for TC_BINDING marks admitted by the keyed reflective
 * engine: only lambda, de Bruijn index, and application.  Unrecognized
 * marks (including TC_BINDER_QUOTE, TC_BINDER_DROP, TC_BINDER_NAME, TC_BINDER_TEXT,
 * builder marks, or future marks) and open clause `@rest` markers decline
 * cleanly so the standard engine handles them. */
static bool binding_mark_allowed(int64_t op, bool allow_apply) {
    if (op == TC_BINDER_LAMBDA || op == TC_BINDER_INDEX) return true;
    if (allow_apply && op == TC_BINDER_APPLY) return true;
    return false;
}

static bool term_has_unsupported_syntax(const TcTerms *t, TcTerm root, bool allow_apply) {
    TcTerm small[32];
    TcTerm *stack = small;
    size_t len = 0u, cap = 32u;
    bool heap = false;
    TcTermMemo seen = {0};
    size_t visits = 0u;
    bool bad = false;

    stack[len++] = root;
    while (len > 0u) {
        TcTerm cur = stack[--len];
        if (!cur) continue;
        TcKind k = tc_kind(t, cur);
        if (k == TC_BINDING) {
            if (!binding_mark_allowed(tc_value(t, cur), allow_apply)) {
                bad = true;
                break;
            }
            continue;
        }
        if (k == TC_SYMBOL) {
            if ((t->rest_head && cur == t->rest_head) || is_word(t, cur, "@rest")) {
                bad = true;
                break;
            }
            continue;
        }
        if (k != TC_EXPRESSION || tc_is_number(t, cur)) continue;
        if (visits >= 64u) {
            if (tc_memo_get(&seen, cur)) continue;
            if (!tc_memo_put(&seen, cur, cur)) { bad = true; break; }
        }
        ++visits;
        uint32_t n = tc_length(t, cur);
        if (len + n > cap) {
            size_t ncap = cap;
            while (ncap < len + n) ncap *= 2u;
            TcTerm *grown = heap ? realloc(stack, ncap * sizeof(*grown))
                                 : malloc(ncap * sizeof(*grown));
            if (!grown) { bad = true; break; }
            if (!heap) memcpy(grown, stack, len * sizeof(*grown));
            stack = grown;
            cap = ncap;
            heap = true;
        }
        for (uint32_t i = 0u; i < n; ++i) {
            stack[len++] = tc_item(t, cur, i);
        }
    }

    free(seen.slots);
    if (heap) free(stack);
    return bad;
}

static bool view_has_norm_head(const ProgramView *v, TcTerm head) {
    for (size_t i = 0u; i < v->norm_cancels; ++i) {
        if (v->norm_cancel[i].outer == head) return true;
    }
    for (size_t i = 0u; i < v->norm_carriers; ++i) {
        if (v->norm_carrier[i].head == head) return true;
    }
    return false;
}

static bool is_builtin_coll_head(const TcTerms *t, TcTerm head) {
    if (is_word(t, head, "vec") || is_word(t, head, "bag") || is_word(t, head, "set"))
        return true;
    if (tc_kind(t, head) == TC_EXPRESSION && tc_length(t, head) == 2u) {
        TcTerm ctor = tc_item(t, head, 0u);
        if (is_word(t, ctor, "Vec") || is_word(t, ctor, "HashBag") || is_word(t, ctor, "HashSet"))
            return true;
    }
    return false;
}

static bool norm_head_valid(const TcTerms *t, TcTerm head) {
    if (!head || head >= t->nodes) return false;
    TcKind k = tc_kind(t, head);
    if (k != TC_SYMBOL && k != TC_STRING) return false;
    if (is_builtin_coll_head(t, head)) return false;
    if ((t->quote_head && head == t->quote_head) ||
        (t->drop_head && head == t->drop_head))
        return false;
    if (k == TC_SYMBOL) {
        if (is_word(t, head, "@apply") || is_word(t, head, "@text") ||
            is_word(t, head, "lam") || is_word(t, head, "arguments") ||
            is_word(t, head, "sequent") || is_word(t, head, "given"))
            return false;
    }
    return true;
}

static bool norm_check_subterms_view(const TcTerms *t, const ProgramView *v,
                                     TcTerm root, bool check_var_head,
                                     bool forbid_bare_law_head) {
    TcTerm small[32];
    TcTerm *stack = small;
    size_t len = 0u, cap = 32u;
    bool heap = false;
    TcTermMemo seen = {0};
    size_t visits = 0u;
    bool ok = true;

    stack[len++] = root;
    while (len > 0u) {
        TcTerm cur = stack[--len];
        if (!cur) continue;
        TcKind k = tc_kind(t, cur);
        if (forbid_bare_law_head && (k == TC_SYMBOL || k == TC_STRING) &&
            view_has_norm_head(v, cur)) {
            ok = false;
            break;
        }
        if (k != TC_EXPRESSION || tc_length(t, cur) == 0u || tc_is_number(t, cur))
            continue;
        if (visits >= 64u) {
            if (tc_memo_get(&seen, cur)) continue;
            if (!tc_memo_put(&seen, cur, cur)) { ok = false; break; }
        }
        ++visits;
        TcTerm head = tc_item(t, cur, 0u);
        TcKind hk = tc_kind(t, head);
        if (check_var_head && (hk == TC_LOCAL || hk == TC_UNKNOWN)) {
            ok = false;
            break;
        }
        if (check_var_head && is_builtin_coll_head(t, head)) {
            ok = false;
            break;
        }
        if (view_has_norm_head(v, head)) {
            ok = false;
            break;
        }
        uint32_t n = tc_length(t, cur);
        if (len + n > cap) {
            size_t ncap = cap;
            while (ncap < len + n) ncap *= 2u;
            TcTerm *grown = heap ? realloc(stack, ncap * sizeof(*grown))
                                 : malloc(ncap * sizeof(*grown));
            if (!grown) { ok = false; break; }
            if (!heap) memcpy(grown, stack, len * sizeof(*grown));
            stack = grown;
            cap = ncap;
            heap = true;
        }
        for (uint32_t i = 0u; i < n; ++i) {
            stack[len++] = tc_item(t, cur, i);
        }
    }

    free(seen.slots);
    if (heap) free(stack);
    return ok;
}

static bool locals_bound_view(const TcTerms *t, TcTerm root,
                              bool *bound, uint32_t locals, bool mark) {
    TcTerm small[32];
    TcTerm *stack = small;
    size_t len = 0u, cap = 32u;
    bool heap = false;
    TcTermMemo seen = {0};
    size_t visits = 0u;
    bool ok = true;

    stack[len++] = root;
    while (len > 0u) {
        TcTerm cur = stack[--len];
        if (!cur) continue;
        TcKind k = tc_kind(t, cur);
        if (k == TC_LOCAL) {
            uint32_t lidx = tc_index(t, cur);
            if (lidx >= locals) { ok = false; break; }
            if (mark) bound[lidx] = true;
            else if (!bound[lidx]) { ok = false; break; }
            continue;
        }
        if (k != TC_EXPRESSION || tc_is_number(t, cur)) continue;
        if (visits >= 64u) {
            if (tc_memo_get(&seen, cur)) continue;
            if (!tc_memo_put(&seen, cur, cur)) { ok = false; break; }
        }
        ++visits;
        uint32_t n = tc_length(t, cur);
        if (len + n > cap) {
            size_t ncap = cap;
            while (ncap < len + n) ncap *= 2u;
            TcTerm *grown = heap ? realloc(stack, ncap * sizeof(*grown))
                                 : malloc(ncap * sizeof(*grown));
            if (!grown) { ok = false; break; }
            if (!heap) memcpy(grown, stack, len * sizeof(*grown));
            stack = grown;
            cap = ncap;
            heap = true;
        }
        for (uint32_t i = 0u; i < n; ++i) {
            stack[len++] = tc_item(t, cur, i);
        }
    }

    free(seen.slots);
    if (heap) free(stack);
    return ok;
}

/* Matches `tc_program_check_normals` in tcalc_store.c strictly on ProgramView. */
static bool view_check_normals(const TcTerms *t, const ProgramView *v, TcStore store) {
    if (!v->norm_cancels && !v->norm_carriers) return true;
    if ((v->norm_cancels && !v->norm_cancel) || (v->norm_carriers && !v->norm_carrier))
        return false;
    if (t->digits != NULL) return false;
    if (v->contextual || v->collections || v->cancellation.outer || v->ports || v->relations)
        return false;

    size_t open_idx = SIZE_MAX;
    for (size_t i = 0u; i < v->norm_cancels; ++i) {
        TcNormCancel a = v->norm_cancel[i];
        if (!norm_head_valid(t, a.outer) || !norm_head_valid(t, a.inner) || a.outer == a.inner)
            return false;
        for (size_t j = i + 1u; j < v->norm_cancels; ++j) {
            if (v->norm_cancel[j].outer == a.outer) return false;
        }
    }
    for (size_t i = 0u; i < v->norm_carriers; ++i) {
        TcNormCarrier c = v->norm_carrier[i];
        if (!norm_head_valid(t, c.head) ||
            (c.kind != TC_BAG && c.kind != TC_SET && c.kind != TC_VECTOR))
            return false;
        for (size_t j = 0u; j < v->norm_cancels; ++j) {
            if (v->norm_cancel[j].outer == c.head || v->norm_cancel[j].inner == c.head)
                return false;
        }
        for (size_t j = i + 1u; j < v->norm_carriers; ++j) {
            if (v->norm_carrier[j].head == c.head) return false;
        }
        if (c.open) {
            if (open_idx != SIZE_MAX) return false;
            if (!c.flatten) return false;
            if (c.kind == TC_VECTOR) return false;
            if ((c.kind == TC_BAG && store != TC_STORE_MULTISET) ||
                (c.kind == TC_SET && store != TC_STORE_SET))
                return false;
            open_idx = i;
        }
    }
    /* Three-constructor overlap check */
    for (size_t i = 0u; i < v->norm_cancels; ++i) {
        TcNormCancel a = v->norm_cancel[i];
        for (size_t j = 0u; j < v->norm_cancels; ++j) {
            TcNormCancel b = v->norm_cancel[j];
            if (a.inner == b.outer && a.outer != b.inner) return false;
        }
    }
    /* Carrier unit validation */
    for (size_t i = 0u; i < v->norm_carriers; ++i) {
        TcTerm unit = v->norm_carrier[i].unit;
        if (!unit) continue;
        if (!tc_ground(t, unit) || tc_has_binding(t, unit)) return false;
        if (!norm_check_subterms_view(t, v, unit, false, true)) return false;
        if (tc_kind(t, unit) == TC_EXPRESSION && tc_length(t, unit) == 2u) {
            TcTerm uhead = tc_item(t, unit, 0u);
            for (size_t j = 0u; j < v->norm_cancels; ++j) {
                if (v->norm_cancel[j].inner == uhead) return false;
            }
        }
    }
    TcNormCarrier open_c = open_idx != SIZE_MAX ? v->norm_carrier[open_idx] : (TcNormCarrier){0};
    /* Fixed rule validation under active normalization laws */
    for (size_t ri = 0u; ri < v->rules; ++ri) {
        TcStoredRule r = v->rule[ri];
        if (r.tells > 0u) return false;
        bool *bound = calloc(r.locals ? r.locals : 1u, sizeof(*bound));
        if (!bound) return false;
        bool ok = true;
        for (uint32_t k = 0u; ok && k < r.takes + r.reads; ++k) {
            TcTerm pat = v->term[r.terms + k];
            if (open_c.open && open_c.unit && pat == open_c.unit) {
                ok = false;
                break;
            }
            if (!norm_check_subterms_view(t, v, pat, true, false) ||
                !locals_bound_view(t, pat, bound, r.locals, true)) {
                ok = false;
                break;
            }
        }
        for (uint32_t k = 0u; ok && k < r.check_count; ++k) {
            const uint64_t *w = v->check + 4u * ((size_t)r.checks + k);
            TcCheckKind ck = (TcCheckKind)w[0];
            TcTerm left = (TcTerm)w[1];
            TcTerm right = (TcTerm)w[2];
            if (tc_check_binds(ck) && !locals_bound_view(t, ck == TC_CHECK_PROJECT ? right : left, bound, r.locals, true))
                ok = false;
            if (tc_check_reads_space(ck)) {
                if (open_c.open && open_c.unit && left == open_c.unit) {
                    ok = false;
                    break;
                }
                if (!norm_check_subterms_view(t, v, left, true, false)) {
                    ok = false;
                    break;
                }
            } else if (ck == TC_CHECK_EQUAL) {
                if (!locals_bound_view(t, left, bound, r.locals, false) ||
                    !locals_bound_view(t, right, bound, r.locals, false)) {
                    ok = false;
                    break;
                }
            }
        }
        for (uint32_t k = 0u; ok && k < r.makes; ++k) {
            TcTerm made = v->term[r.terms + r.takes + r.reads + 2u * r.tells + k];
            if (!locals_bound_view(t, made, bound, r.locals, false)) {
                ok = false;
                break;
            }
        }
        free(bound);
        if (!ok) return false;
    }
    return true;
}

bool tc_rendezvous_program_eligible(const TcTerms *t,
                                    const ProgramView *v,
                                    const TcInterpretation *how,
                                    bool canonical_min,
                                    SpaceObserverKind requested) {
    if (!t || !v || !how) return false;
    if (how->step != TC_STEP_ONE || how->store != TC_STORE_MULTISET ||
        how->backend != TC_BACKEND_C)
        return false;
    if (how->observe != TC_OBSERVE_RUN && how->observe != TC_OBSERVE_FINAL)
        return false;
    if (!canonical_min && how->observe != TC_OBSERVE_FINAL)
        return false;
    if (how->schedule != RUN_SCHEDULE_CANONICAL)
        return false;
    if (how->view != NULL || how->conditions != NULL) return false;
    if (v->contextual || v->ports || v->collections || v->relations ||
        v->judgments || v->equations || v->cancellation.outer || v->halts ||
        v->object_signature != 0u || v->stored_contexts)
        return false;
    if (t->inverse_patterns || t->clause_patterns || t->digits != NULL) return false;
    SpaceObserverKind proved = canonical_min ? SPACE_OBSERVER_TIMED : SPACE_OBSERVER_BAG;
    if (!space_observer_licenses(proved, requested)) return false;
    if (!view_check_normals(t, v, how->store)) return false;

    for (size_t ri = 0u; ri < v->rules; ++ri) {
        TcStoredRule r = v->rule[ri];
        if (r.takes + r.reads == 0u) return false;
        for (uint32_t k = 0u; k < r.takes + r.reads; ++k) {
            TcTerm pat = v->term[r.terms + k];
            if (tc_kind(t, pat) != TC_EXPRESSION || tc_length(t, pat) == 0u)
                return false;
            TcTerm ph = tc_item(t, pat, 0u);
            if (tc_kind(t, ph) != TC_SYMBOL) return false;
            if ((t->await_head && ph == t->await_head) ||
                (t->whenever_head && ph == t->whenever_head))
                return false;
            if (term_has_unsupported_syntax(t, pat, true)) return false;
        }
    }
    return true;
}

/* ======================================================================
 * Action classification & memoization
 * ====================================================================== */

static bool is_rewrite_atom(const TcTerms *t, const ProgramView *v, TcTerm atom) {
    TcTerm body = atom;
    while (tc_binder_tag(t, body) == TC_BINDER_LAMBDA && tc_length(t, body) == 2u) {
        body = tc_item(t, body, 1u);
    }
    if (tc_kind(t, body) == TC_EXPRESSION && tc_length(t, body) >= 1u) {
        TcTerm h = tc_item(t, body, 0u);
        if ((t->rewrite_head && h == t->rewrite_head) ||
            (t->rewrite_label && h == t->rewrite_label))
            return true;
        if (v->equations) return true;
    }
    return false;
}

static bool make_template_valid(const TcTerms *t, TcTerm root, uint32_t locals) {
    TcTerm small[32];
    TcTerm *stack = small;
    size_t len = 0u, cap = 32u;
    bool heap = false;
    TcTermMemo seen = {0};
    size_t visits = 0u;
    stack[len++] = root;
    bool ok = true;
    while (len > 0u) {
        TcTerm cur = stack[--len];
        if (!cur) continue;
        TcKind k = tc_kind(t, cur);
        if (k == TC_UNKNOWN) { ok = false; break; }
        if (k == TC_LOCAL) {
            if (tc_index(t, cur) >= locals) { ok = false; break; }
            continue;
        }
        if (k == TC_BINDING) {
            if (!binding_mark_allowed(tc_value(t, cur), true)) { ok = false; break; }
            continue;
        }
        if (k == TC_SYMBOL) {
            if ((t->rest_head && cur == t->rest_head) || is_word(t, cur, "@rest")) { ok = false; break; }
            continue;
        }
        if (k == TC_EXPRESSION) {
            if (tc_is_number(t, cur)) continue;
            if (visits >= 64u) {
                if (tc_memo_get(&seen, cur)) continue;
                if (!tc_memo_put(&seen, cur, cur)) { ok = false; break; }
            }
            ++visits;
            uint32_t n = tc_length(t, cur);
            if (len + n > cap) {
                size_t ncap = cap;
                while (ncap < len + n) ncap *= 2u;
                TcTerm *grown = heap ? realloc(stack, ncap * sizeof(*grown))
                                     : malloc(ncap * sizeof(*grown));
                if (!grown) { ok = false; break; }
                if (!heap) memcpy(grown, stack, len * sizeof(*grown));
                stack = grown;
                cap = ncap;
                heap = true;
            }
            for (uint32_t i = 0u; i < n; ++i) {
                stack[len++] = tc_item(t, cur, i);
            }
        }
    }
    free(seen.slots);
    if (heap) free(stack);
    return ok;
}

static void action_free(TcKeyedAction *act) {
    if (!act) return;
    free(act->raw_makes);
    free(act);
}

static bool action_cache_grow(TcRendezvousIndex *idx) {
    size_t ncap = idx->action_cap ? idx->action_cap * 2u : 64u;
    TcActionSlot *slots = calloc(ncap, sizeof(*slots));
    if (!slots) return false;
    size_t mask = ncap - 1u;
    for (size_t i = 0u; i < idx->action_cap; ++i) {
        if (!idx->actions[i].code) continue;
        size_t pos = (size_t)splitmix64(idx->actions[i].code) & mask;
        while (slots[pos].code) pos = (pos + 1u) & mask;
        slots[pos] = idx->actions[i];
    }
    free(idx->actions);
    idx->actions = slots;
    idx->action_cap = ncap;
    return true;
}

static TcActionSlot *action_cache_lookup(const TcRendezvousIndex *idx, TcTerm code) {
    if (idx->action_cap == 0u) return NULL;
    size_t mask = idx->action_cap - 1u;
    size_t pos = (size_t)splitmix64(code) & mask;
    while (idx->actions[pos].code) {
        if (idx->actions[pos].code == code) return &idx->actions[pos];
        pos = (pos + 1u) & mask;
    }
    return NULL;
}

static bool action_cache_insert(TcRendezvousIndex *idx, TcTerm code,
                                bool declined, TcKeyedAction *act) {
    if (idx->action_cap == 0u || (idx->action_used + 1u) * 4u > idx->action_cap * 3u) {
        if (!action_cache_grow(idx)) return false;
    }
    size_t mask = idx->action_cap - 1u;
    size_t pos = (size_t)splitmix64(code) & mask;
    while (idx->actions[pos].code) {
        if (idx->actions[pos].code == code) {
            idx->actions[pos].declined = declined;
            idx->actions[pos].act = act;
            return true;
        }
        pos = (pos + 1u) & mask;
    }
    idx->actions[pos] = (TcActionSlot){code, declined, act};
    idx->action_used++;
    return true;
}

static TcRendezvousStatus classify_action_normalized(TcRendezvousIndex *idx,
                                                     TcTerm code,
                                                     const TcKeyedAction **out_action) {
    if (out_action) *out_action = NULL;
    if (!idx || !code) return TC_REND_DECLINED;
    TcTerms *t = idx->terms;
    if (tc_kind(t, code) != TC_EXPRESSION || tc_length(t, code) < 1u)
        return TC_REND_NOT_ACTION;
    TcTerm op = tc_item(t, code, 0u);
    bool is_await = (t->await_head != 0u && op == t->await_head);
    bool is_whenever = (t->whenever_head != 0u && op == t->whenever_head);
    if (!is_await && !is_whenever)
        return TC_REND_NOT_ACTION;

    TcActionSlot *cached = action_cache_lookup(idx, code);
    if (cached) {
        idx->action_hits++;
        if (cached->declined) return TC_REND_DECLINED;
        if (out_action) *out_action = cached->act;
        return TC_REND_OK;
    }
    idx->action_misses++;

    if (t->clause_patterns || !tc_ground(t, code) ||
        tc_locally_closed(t, code) != TC_DECIDED_ADMITTED ||
        term_has_unsupported_syntax(t, code, true)) {
        (void)action_cache_insert(idx, code, true, NULL);
        return TC_REND_DECLINED;
    }

    TcTerm raw_clauses = code;
    TcTerm open_clauses = code;
    uint32_t locals = 0u;
    if (tc_length(t, code) == 2u &&
        tc_binder_tag(t, tc_item(t, code, 1u)) == TC_BINDER_LAMBDA) {
        raw_clauses = tc_item(t, code, 1u);
        while (tc_binder_tag(t, raw_clauses) == TC_BINDER_LAMBDA &&
               tc_length(t, raw_clauses) == 2u) {
            if (locals >= TC_REND_MAX_LOCALS) {
                (void)action_cache_insert(idx, code, true, NULL);
                return TC_REND_DECLINED;
            }
            ++locals;
            raw_clauses = tc_item(t, raw_clauses, 1u);
        }
        if (tc_kind(t, raw_clauses) != TC_EXPRESSION ||
            tc_length(t, raw_clauses) < 2u ||
            !is_word(t, tc_item(t, raw_clauses, 0u), "clauses")) {
            (void)action_cache_insert(idx, code, true, NULL);
            return TC_REND_DECLINED;
        }
        TcTerm local_args[TC_REND_MAX_LOCALS];
        for (uint32_t i = 0u; i < locals; ++i) {
            local_args[i] = tc_local(t, i);
            if (!local_args[i]) return TC_REND_OOM;
        }
        open_clauses = tc_binder_instantiate(idx->binder, raw_clauses, local_args, locals);
        if (!open_clauses || t->failed) return TC_REND_OOM;
        if (tc_kind(t, open_clauses) != TC_EXPRESSION ||
            tc_length(t, open_clauses) != tc_length(t, raw_clauses) ||
            !is_word(t, tc_item(t, open_clauses, 0u), "clauses")) {
            (void)action_cache_insert(idx, code, true, NULL);
            return TC_REND_DECLINED;
        }
    }

    uint32_t clause_len = tc_length(t, open_clauses);
    if (clause_len < 2u) {
        (void)action_cache_insert(idx, code, true, NULL);
        return TC_REND_DECLINED;
    }

    TcTerm pat = 0u;
    uint32_t take_count = 0u;
    uint32_t make_count = 0u;
    for (uint32_t i = 1u; i < clause_len; ++i) {
        TcTerm cl = tc_item(t, open_clauses, i);
        TcTerm rcl = tc_item(t, raw_clauses, i);
        if (tc_kind(t, cl) != TC_EXPRESSION || tc_length(t, cl) < 1u ||
            tc_kind(t, rcl) != TC_EXPRESSION || tc_length(t, rcl) != tc_length(t, cl)) {
            (void)action_cache_insert(idx, code, true, NULL);
            return TC_REND_DECLINED;
        }
        TcTerm ch = tc_item(t, cl, 0u);
        uint32_t cn = tc_length(t, cl);
        if (is_word(t, ch, "take")) {
            for (uint32_t j = 1u; j < cn; ++j) {
                ++take_count;
                if (take_count > 1u) {
                    (void)action_cache_insert(idx, code, true, NULL);
                    return TC_REND_DECLINED;
                }
                pat = tc_item(t, cl, j);
            }
        } else if (is_word(t, ch, "make")) {
            make_count += cn - 1u;
        } else {
            /* read / tell / check / absent / count / query / malformed */
            (void)action_cache_insert(idx, code, true, NULL);
            return TC_REND_DECLINED;
        }
    }

    if (take_count != 1u || !pat) {
        (void)action_cache_insert(idx, code, true, NULL);
        return TC_REND_DECLINED;
    }

    if (tc_kind(t, pat) != TC_EXPRESSION) {
        (void)action_cache_insert(idx, code, true, NULL);
        return TC_REND_DECLINED;
    }
    uint32_t plen = tc_length(t, pat);
    if (plen < 2u || plen > (uint32_t)(TC_REND_MAX_ARGS + 1u)) {
        (void)action_cache_insert(idx, code, true, NULL);
        return TC_REND_DECLINED;
    }
    TcTerm msg_head = tc_item(t, pat, 0u);
    if (tc_kind(t, msg_head) != TC_SYMBOL) {
        (void)action_cache_insert(idx, code, true, NULL);
        return TC_REND_DECLINED;
    }
    if ((t->await_head && msg_head == t->await_head) ||
        (t->whenever_head && msg_head == t->whenever_head) ||
        (t->rewrite_head && msg_head == t->rewrite_head) ||
        (t->rewrite_label && msg_head == t->rewrite_label) ||
        (t->quote_head && msg_head == t->quote_head) ||
        (t->drop_head && msg_head == t->drop_head) ||
        is_any_norm_ctor(t, msg_head) ||
        tc_rendezvous_head_blocked(t, &idx->view, msg_head)) {
        (void)action_cache_insert(idx, code, true, NULL);
        return TC_REND_DECLINED;
    }

    uint8_t msg_arity = (uint8_t)(plen - 1u);
    uint8_t key_count = 0u;
    uint16_t key_mask = 0u;
    TcTerm keys[TC_REND_MAX_KEYS] = {0};
    uint8_t payload_pos[TC_REND_MAX_LOCALS] = {0};
    bool local_seen[TC_REND_MAX_LOCALS] = {false};

    for (uint8_t j = 0u; j < msg_arity; ++j) {
        TcTerm arg = tc_item(t, pat, (uint32_t)j + 1u);
        if (tc_kind(t, arg) == TC_LOCAL) {
            uint32_t lidx = tc_index(t, arg);
            if (lidx >= locals || local_seen[lidx]) {
                (void)action_cache_insert(idx, code, true, NULL);
                return TC_REND_DECLINED;
            }
            local_seen[lidx] = true;
            payload_pos[lidx] = j;
        } else if (tc_ground(t, arg)) {
            if (!tc_fixed_form(t, arg) ||
                term_has_unsupported_syntax(t, arg, false) ||
                key_count >= TC_REND_MAX_KEYS) {
                (void)action_cache_insert(idx, code, true, NULL);
                return TC_REND_DECLINED;
            }
            keys[key_count++] = arg;
            key_mask |= (uint16_t)(1u << j);
        } else {
            /* Non-flat or compound variable pattern -> fallback */
            (void)action_cache_insert(idx, code, true, NULL);
            return TC_REND_DECLINED;
        }
    }

    for (uint32_t l = 0u; l < locals; ++l) {
        if (!local_seen[l]) {
            (void)action_cache_insert(idx, code, true, NULL);
            return TC_REND_DECLINED;
        }
    }

    TcTerm *raw_makes = make_count ? malloc(make_count * sizeof(*raw_makes)) : NULL;
    if (make_count && !raw_makes) {
        return TC_REND_OOM;
    }

    uint32_t mi = 0u;
    for (uint32_t i = 1u; i < clause_len; ++i) {
        TcTerm cl = tc_item(t, open_clauses, i);
        if (!is_word(t, tc_item(t, cl, 0u), "make")) continue;
        TcTerm rcl = tc_item(t, raw_clauses, i);
        uint32_t cn = tc_length(t, cl);
        for (uint32_t j = 1u; j < cn; ++j) {
            TcTerm om = tc_item(t, cl, j);
            TcTerm rm = tc_item(t, rcl, j);
            if (!make_template_valid(t, om, locals)) {
                free(raw_makes);
                (void)action_cache_insert(idx, code, true, NULL);
                return TC_REND_DECLINED;
            }
            raw_makes[mi++] = rm;
        }
    }

    TcKeyedAction *act = calloc(1u, sizeof(*act));
    if (!act) {
        free(raw_makes);
        return TC_REND_OOM;
    }
    act->code = code;
    act->msg_head = msg_head;
    act->msg_arity = msg_arity;
    act->key_count = key_count;
    act->locals = (uint8_t)locals;
    act->persistent = is_whenever;
    act->key_mask = key_mask;
    if (key_count) memcpy(act->keys, keys, key_count * sizeof(*keys));
    if (locals) memcpy(act->payload_pos, payload_pos, locals * sizeof(*payload_pos));
    act->make_count = make_count;
    act->raw_makes = raw_makes;

    if (!action_cache_insert(idx, code, false, act)) {
        action_free(act);
        return TC_REND_OOM;
    }
    if (out_action) *out_action = act;
    return TC_REND_OK;
}

TcRendezvousStatus tc_rendezvous_classify_action(TcRendezvousIndex *idx,
                                                 TcTerm code,
                                                 const TcKeyedAction **out_action) {
    if (out_action) *out_action = NULL;
    if (!idx || !code) return TC_REND_DECLINED;
    TcTerms *t = idx->terms;
    if (t->norm_count) {
        TcActionSlot *cached = action_cache_lookup(idx, code);
        if (cached) {
            idx->action_hits++;
            if (cached->declined) return TC_REND_DECLINED;
            if (out_action) *out_action = cached->act;
            return TC_REND_OK;
        }
        code = normalize_term_bottom_up(t, code);
        if (!code || t->failed) return TC_REND_OOM;
    }
    return classify_action_normalized(idx, code, out_action);
}

/* ======================================================================
 * Delta comparison & canonical-min heap
 * ====================================================================== */

/* Pure delta phase of lexicographic comparison of (S - T_1 + M_1) vs
 * (S - T_2 + M_2).  Returns -1, 0, 1 when decided from deltas alone, or
 * -3 (pos > neg: test S - T_2 > *out_x) / 3 (pos < neg: test S - T_1 > *out_x). */
static int delta_lex_diff(const TcTerms *terms,
                          const TcTerm *t1, uint32_t nt1,
                          const TcTerm *m1, uint32_t nm1,
                          const TcTerm *t2, uint32_t nt2,
                          const TcTerm *m2, uint32_t nm2,
                          TcTerm *out_x) {
    uint32_t im1 = 0u, it2 = 0u, im2 = 0u, it1 = 0u;
    while (im1 < nm1 || it2 < nt2 || im2 < nm2 || it1 < nt1) {
        TcTerm cur = 0u;
        if (im1 < nm1) cur = m1[im1];
        if (it2 < nt2 && (!cur || tc_term_order(terms, t2[it2], cur) < 0)) cur = t2[it2];
        if (im2 < nm2 && (!cur || tc_term_order(terms, m2[im2], cur) < 0)) cur = m2[im2];
        if (it1 < nt1 && (!cur || tc_term_order(terms, t1[it1], cur) < 0)) cur = t1[it1];
        uint32_t pos = 0u, neg = 0u;
        while (im1 < nm1 && m1[im1] == cur) { ++im1; ++pos; }
        while (it2 < nt2 && t2[it2] == cur) { ++it2; ++pos; }
        while (im2 < nm2 && m2[im2] == cur) { ++im2; ++neg; }
        while (it1 < nt1 && t1[it1] == cur) { ++it1; ++neg; }
        if (pos != neg) {
            if (out_x) *out_x = cur;
            if (pos > neg) {
                if (nm2 > 0u && tc_term_order(terms, m2[nm2 - 1u], cur) > 0) return -1;
                return -3;
            }
            if (nm1 > 0u && tc_term_order(terms, m1[nm1 - 1u], cur) > 0) return 1;
            return 3;
        }
    }
    if (out_x) *out_x = 0u;
    return 0;
}

/* S-independent total preorder on reduced deltas: pos > neg -> -1, pos < neg -> +1. */
static int delta_pure_cmp(const TcTerms *terms,
                          const TcTerm *t1, uint32_t nt1,
                          const TcTerm *m1, uint32_t nm1,
                          const TcTerm *t2, uint32_t nt2,
                          const TcTerm *m2, uint32_t nm2) {
    TcTerm x_star = 0u;
    int c = delta_lex_diff(terms, t1, nt1, m1, nm1, t2, nt2, m2, nm2, &x_star);
    if (c == -3) return -1;
    if (c == 3) return 1;
    return c;
}

static bool delta_has_base_gt(const TcRendezvousIndex *idx,
                              const TcTerm *t, uint32_t nt, TcTerm x_star) {
    for (size_t i = 0u; i < idx->top_len; ++i) {
        TcTerm a = idx->top_atom[i];
        if (tc_term_order(idx->terms, a, x_star) <= 0) return false;
        uint32_t taken = 0u;
        for (uint32_t j = 0u; j < nt; ++j) {
            if (t[j] == a) ++taken;
        }
        if (idx->top_cnt[i] > taken) return true;
    }
    return false;
}

static int delta_cmp_state(const TcRendezvousIndex *idx,
                           const TcTerm *t1, uint32_t nt1,
                           const TcTerm *m1, uint32_t nm1,
                           const TcTerm *t2, uint32_t nt2,
                           const TcTerm *m2, uint32_t nm2) {
    TcTerm x_star = 0u;
    int c = delta_lex_diff(idx->terms, t1, nt1, m1, nm1, t2, nt2, m2, nm2, &x_star);
    if (c == -3) return delta_has_base_gt(idx, t2, nt2, x_star) ? -1 : 1;
    if (c == 3) return delta_has_base_gt(idx, t1, nt1, x_star) ? 1 : -1;
    return c;
}

static void refresh_top_atoms(TcRendezvousIndex *idx) {
    if (idx->top_valid) return;
    idx->top_len = 0u;
    uint64_t total = 0u;
    const uint64_t need = 3u; /* max_takes <= 2, so max_takes + 1 == 3 */
    for (size_t s = 0u; s < idx->atom_cap; ++s) {
        TcTerm g = idx->atoms[s].atom;
        uint32_t copies = idx->atoms[s].copies;
        if (!g || g == TC_ATOM_TOMBSTONE || copies == 0u) continue;
        if (total >= need && idx->top_len > 0u &&
            tc_term_order(idx->terms, g, idx->top_atom[idx->top_len - 1u]) <= 0)
            continue;
        size_t pos = idx->top_len;
        if (pos == 3u) {
            total -= idx->top_cnt[2];
            pos = 2u;
        } else {
            idx->top_len++;
        }
        while (pos > 0u && tc_term_order(idx->terms, g, idx->top_atom[pos - 1u]) > 0) {
            idx->top_atom[pos] = idx->top_atom[pos - 1u];
            idx->top_cnt[pos] = idx->top_cnt[pos - 1u];
            --pos;
        }
        idx->top_atom[pos] = g;
        idx->top_cnt[pos] = copies;
        total += copies;
        while (idx->top_len > 1u && total - idx->top_cnt[idx->top_len - 1u] >= need) {
            total -= idx->top_cnt[idx->top_len - 1u];
            idx->top_len--;
        }
    }
    idx->top_valid = true;
}

static void top_note_add(TcRendezvousIndex *idx, TcTerm atom, uint32_t copies) {
    if (!idx->top_valid || copies == 0u) return;
    uint64_t total = 0u;
    for (size_t i = 0u; i < idx->top_len; ++i) {
        if (idx->top_atom[i] == atom) {
            if (copies > UINT32_MAX - idx->top_cnt[i]) {
                idx->top_valid = false;
                return;
            }
            idx->top_cnt[i] += copies;
            total = 0u;
            for (size_t j = 0u; j < idx->top_len; ++j) {
                uint64_t c = (uint64_t)idx->top_cnt[j];
                if (c > UINT64_MAX - total) {
                    idx->top_valid = false;
                    return;
                }
                total += c;
            }
            while (idx->top_len > 1u && total - (uint64_t)idx->top_cnt[idx->top_len - 1u] >= 3u) {
                total -= (uint64_t)idx->top_cnt[idx->top_len - 1u];
                idx->top_len--;
            }
            return;
        }
        total += (uint64_t)idx->top_cnt[i];
    }
    if (total >= 3u && idx->top_len > 0u &&
        tc_term_order(idx->terms, atom, idx->top_atom[idx->top_len - 1u]) <= 0)
        return;
    size_t pos = idx->top_len;
    if (pos == 3u) {
        total -= (uint64_t)idx->top_cnt[2];
        pos = 2u;
    } else {
        idx->top_len++;
    }
    while (pos > 0u && tc_term_order(idx->terms, atom, idx->top_atom[pos - 1u]) > 0) {
        idx->top_atom[pos] = idx->top_atom[pos - 1u];
        idx->top_cnt[pos] = idx->top_cnt[pos - 1u];
        --pos;
    }
    idx->top_atom[pos] = atom;
    idx->top_cnt[pos] = copies;
    total += (uint64_t)copies;
    while (idx->top_len > 1u && total - (uint64_t)idx->top_cnt[idx->top_len - 1u] >= 3u) {
        total -= (uint64_t)idx->top_cnt[idx->top_len - 1u];
        idx->top_len--;
    }
}

static void top_note_remove(TcRendezvousIndex *idx, TcTerm atom, uint32_t copies) {
    if (!idx->top_valid || copies == 0u) return;
    for (size_t i = 0u; i < idx->top_len; ++i) {
        if (idx->top_atom[i] == atom) {
            if (idx->top_cnt[i] > copies) {
                idx->top_cnt[i] -= copies;
            } else {
                idx->top_cnt[i] = 0u;
            }
            uint64_t total = 0u;
            for (size_t j = 0u; j < idx->top_len; ++j) total += idx->top_cnt[j];
            if (total < 3u || idx->top_cnt[i] == 0u) {
                idx->top_valid = false;
            }
            return;
        }
    }
}

static int bucket_heap_cmp(const TcTerms *t, const TcBucketMeta *a, const TcBucketMeta *b) {
    return delta_pure_cmp(t, a->best_t, a->best_nt, a->best_m, a->best_nm,
                          b->best_t, b->best_nt, b->best_m, b->best_nm);
}

static void heap_swap(TcRendezvousIndex *idx, size_t i, size_t j) {
    TcBucketMeta *tmp = idx->heap[i];
    idx->heap[i] = idx->heap[j];
    idx->heap[j] = tmp;
    idx->heap[i]->heap_idx = (uint32_t)i;
    idx->heap[j]->heap_idx = (uint32_t)j;
}

static void heap_sift_up(TcRendezvousIndex *idx, size_t i) {
    while (i > 0u) {
        size_t p = (i - 1u) / 2u;
        if (bucket_heap_cmp(idx->terms, idx->heap[i], idx->heap[p]) < 0) {
            heap_swap(idx, i, p);
            i = p;
        } else {
            break;
        }
    }
}

static void heap_sift_down(TcRendezvousIndex *idx, size_t i) {
    for (;;) {
        size_t l = 2u * i + 1u;
        size_t r = l + 1u;
        size_t best = i;
        if (l < idx->heap_len &&
            bucket_heap_cmp(idx->terms, idx->heap[l], idx->heap[best]) < 0)
            best = l;
        if (r < idx->heap_len &&
            bucket_heap_cmp(idx->terms, idx->heap[r], idx->heap[best]) < 0)
            best = r;
        if (best == i) break;
        heap_swap(idx, i, best);
        i = best;
    }
}

static bool heap_push(TcRendezvousIndex *idx, TcBucketMeta *meta) {
    if (idx->heap_len == idx->heap_cap) {
        size_t ncap = idx->heap_cap ? idx->heap_cap * 2u : 32u;
        TcBucketMeta **grown = realloc(idx->heap, ncap * sizeof(*grown));
        if (!grown) return false;
        idx->heap = grown;
        idx->heap_cap = ncap;
    }
    size_t pos = idx->heap_len++;
    idx->heap[pos] = meta;
    meta->heap_idx = (uint32_t)pos;
    heap_sift_up(idx, pos);
    return true;
}

static void heap_remove(TcRendezvousIndex *idx, TcBucketMeta *meta) {
    if (meta->heap_idx == UINT32_MAX) return;
    size_t pos = (size_t)meta->heap_idx;
    size_t last = --idx->heap_len;
    meta->heap_idx = UINT32_MAX;
    if (pos != last) {
        idx->heap[pos] = idx->heap[last];
        idx->heap[pos]->heap_idx = (uint32_t)pos;
        heap_sift_up(idx, pos);
        heap_sift_down(idx, (size_t)idx->heap[pos]->heap_idx);
    }
}

static void mark_bucket_dirty(TcRendezvousIndex *idx, TcBucketMeta *meta) {
    meta->dirty = true;
    if (!meta->in_dirty && meta->in_active) {
        meta->in_dirty = true;
        meta->dirty_next = idx->dirty_head;
        idx->dirty_head = meta;
    }
}

static void bucket_sync_active(TcRendezvousIndex *idx, TcBucketMeta *meta) {
    CettaRendezvousBucket *b = meta->bucket;
    bool active = (b->side_a.count > 0u && b->side_b.count > 0u);
    if (active && !meta->in_active) {
        meta->in_active = true;
        meta->active_prev = idx->active_tail;
        meta->active_next = NULL;
        if (idx->active_tail) idx->active_tail->active_next = meta;
        else idx->active_head = meta;
        idx->active_tail = meta;
        idx->active_count++;
        if (idx->heap_initialized) mark_bucket_dirty(idx, meta);
    } else if (!active && meta->in_active) {
        meta->in_active = false;
        if (meta->active_prev) meta->active_prev->active_next = meta->active_next;
        else idx->active_head = meta->active_next;
        if (meta->active_next) meta->active_next->active_prev = meta->active_prev;
        else idx->active_tail = meta->active_prev;
        meta->active_prev = NULL;
        meta->active_next = NULL;
        idx->active_count--;
        heap_remove(idx, meta);
        meta->has_cached = false;
    } else if (active && idx->heap_initialized) {
        mark_bucket_dirty(idx, meta);
    }
}

/* ======================================================================
 * Instantiating & reducing a firing
 * ====================================================================== */

static TcRendezvousStatus unpack_open_atom(TcTerms *t, TcTerm made,
                                           TcTerm **buf, uint32_t *len, uint32_t *cap) {
    if (t->norm_open_idx != UINT32_MAX) {
        TcNormEntry op = tc_norm_entry_at(t, t->norm_open_idx);
        if (op.aux && made == op.aux) return TC_REND_OK;
        if (tc_kind(t, made) == TC_EXPRESSION && tc_length(t, made) >= 1u &&
            tc_item(t, made, 0u) == op.head) {
            uint32_t n = tc_length(t, made);
            for (uint32_t j = 1u; j < n; ++j) {
                TcRendezvousStatus st = unpack_open_atom(t, tc_item(t, made, j), buf, len, cap);
                if (st != TC_REND_OK) return st;
            }
            return TC_REND_OK;
        }
    }
    if (!reserve_terms_u32(buf, cap, *len + 1u)) return TC_REND_OOM;
    (*buf)[(*len)++] = made;
    return TC_REND_OK;
}

static TcRendezvousStatus compute_firing_delta(TcRendezvousIndex *idx,
                                               const TcKeyedAction *act,
                                               TcTerm msg,
                                               uint64_t *budget_remaining,
                                               bool compute_reduced,
                                               TcDeltaScratch *out) {
    TcTerms *t = idx->terms;
    TcTerm vals[TC_REND_MAX_LOCALS];
    for (uint8_t l = 0u; l < act->locals; ++l) {
        vals[l] = tc_item(t, msg, (uint32_t)act->payload_pos[l] + 1u);
    }

    out->raw_nt = 0u;
    if (!act->persistent) out->raw_t[out->raw_nt++] = act->code;
    out->raw_t[out->raw_nt++] = msg;
    out->raw_nm = 0u;

    for (uint32_t m = 0u; m < act->make_count; ++m) {
        TcTerm made = act->locals > 0u
            ? tc_binder_instantiate(idx->binder, act->raw_makes[m], vals, act->locals)
            : act->raw_makes[m];
        if (!made || t->failed) return TC_REND_OOM;
        if (tc_has_binding(t, made)) {
            TcDecision lc = tc_locally_closed(t, made);
            if (lc == TC_DECIDED_NO_MEMORY) return TC_REND_OOM;
            if (lc != TC_DECIDED_ADMITTED) return TC_REND_FALLBACK;
            if (t->node[made].binder_flags & TC_INFO_HAS_APPLICATION) {
                uint64_t local_budget = budget_remaining ? *budget_remaining : UINT64_MAX;
                TcTerm computed = 0u;
                TcDecision st = tc_binder_compute(idx->binder, made, &local_budget, &computed);
                if (budget_remaining) *budget_remaining = local_budget;
                if (st == TC_DECIDED_INTERRUPTED) return TC_REND_BUDGET;
                if (st == TC_DECIDED_NO_MEMORY) return TC_REND_OOM;
                if (st != TC_DECIDED_ADMITTED) return TC_REND_FALLBACK;
                made = computed;
            }
        }
        TcRendezvousStatus ust = unpack_open_atom(t, made, &out->raw_m, &out->raw_nm, &out->raw_m_cap);
        if (ust != TC_REND_OK) return ust;
    }

    if (!compute_reduced) {
        out->nt = 0u;
        out->nm = 0u;
        return TC_REND_OK;
    }

    /* Reduce (raw_t, raw_m) to disjoint sorted (t, m) for delta_lex_diff. */
    TcTerm st_buf[2];
    for (uint32_t i = 0u; i < out->raw_nt; ++i) st_buf[i] = out->raw_t[i];
    if (out->raw_nt == 2u && tc_term_order(t, st_buf[0], st_buf[1]) > 0) {
        TcTerm tmp = st_buf[0];
        st_buf[0] = st_buf[1];
        st_buf[1] = tmp;
    }
    if (out->raw_nm > 0u) {
        if (!reserve_terms_u32(&out->m, &out->m_cap, out->raw_nm)) return TC_REND_OOM;
        memcpy(out->m, out->raw_m, out->raw_nm * sizeof(*out->m));
        if (!sort_terms(t, out->m, out->raw_nm)) return TC_REND_OOM;
    }

    uint32_t i = 0u, j = 0u, nt = 0u, nm = 0u;
    while (i < out->raw_nt && j < out->raw_nm) {
        int c = tc_term_order(t, st_buf[i], out->m[j]);
        if (c < 0) out->t[nt++] = st_buf[i++];
        else if (c > 0) out->m[nm++] = out->m[j++];
        else { ++i; ++j; }
    }
    while (i < out->raw_nt) out->t[nt++] = st_buf[i++];
    while (j < out->raw_nm) out->m[nm++] = out->m[j++];
    out->nt = nt;
    out->nm = nm;
    return TC_REND_OK;
}

static TcRendezvousStatus refresh_bucket_best(TcRendezvousIndex *idx,
                                              TcBucketMeta *meta,
                                              const uint64_t *budget_limit) {
    CettaRendezvousBucket *b = meta->bucket;
    bool have = false;
    TcWaiterNode *best_w = NULL;
    TcMsgLive *best_m = NULL;
    TcTerm best_t[2] = {0, 0};
    uint32_t best_nt = 0u;
    uint32_t best_nm = 0u;

    for (CettaRendezvousNode *wn = b->side_b.head; wn; wn = wn->next) {
        TcWaiterNode *w = CETTA_RENDEZVOUS_ENTRY(wn, TcWaiterNode, link);
        for (CettaRendezvousNode *mn = b->side_a.head; mn; mn = mn->next) {
            TcMsgSlot *ms = CETTA_RENDEZVOUS_ENTRY(mn, TcMsgSlot, link);
            TcMsgLive *ml = ms->owner;
            uint64_t probe_budget = budget_limit ? *budget_limit : UINT64_MAX;
            TcRendezvousStatus st = compute_firing_delta(
                idx, w->act, ml->msg, budget_limit ? &probe_budget : NULL, true, &idx->scratch_a);
            if (st != TC_REND_OK) return st;
            if (!have ||
                delta_pure_cmp(idx->terms,
                               idx->scratch_a.t, idx->scratch_a.nt,
                               idx->scratch_a.m, idx->scratch_a.nm,
                               best_t, best_nt, meta->best_m, best_nm) < 0) {
                have = true;
                best_w = w;
                best_m = ml;
                best_nt = idx->scratch_a.nt;
                for (uint32_t k = 0u; k < best_nt; ++k) best_t[k] = idx->scratch_a.t[k];
                best_nm = idx->scratch_a.nm;
                if (best_nm > 0u) {
                    if (!reserve_terms_u32(&meta->best_m, &meta->best_m_cap, best_nm))
                        return TC_REND_OOM;
                    memcpy(meta->best_m, idx->scratch_a.m, best_nm * sizeof(*meta->best_m));
                }
            }
        }
    }

    meta->best_waiter = best_w;
    meta->best_msg = best_m;
    meta->best_nt = best_nt;
    meta->best_t[0] = best_t[0];
    meta->best_t[1] = best_t[1];
    meta->best_nm = best_nm;
    meta->has_cached = have;
    return TC_REND_OK;
}

static TcRendezvousStatus flush_dirty_buckets(TcRendezvousIndex *idx,
                                              const uint64_t *budget_limit) {
    if (!idx->heap_initialized) {
        idx->heap_initialized = true;
        for (TcBucketMeta *m = idx->active_head; m; m = m->active_next) {
            mark_bucket_dirty(idx, m);
        }
    }
    while (idx->dirty_head) {
        TcBucketMeta *meta = idx->dirty_head;
        idx->dirty_head = meta->dirty_next;
        meta->dirty_next = NULL;
        meta->in_dirty = false;
        meta->dirty = false;
        if (!meta->in_active) continue;
        TcRendezvousStatus st = refresh_bucket_best(idx, meta, budget_limit);
        if (st != TC_REND_OK) {
            /* Re-mark dirty so a retry stays consistent */
            mark_bucket_dirty(idx, meta);
            return st;
        }
        if (meta->heap_idx == UINT32_MAX) {
            if (!heap_push(idx, meta)) {
                mark_bucket_dirty(idx, meta);
                return TC_REND_OOM;
            }
        } else {
            heap_sift_up(idx, (size_t)meta->heap_idx);
            heap_sift_down(idx, (size_t)meta->heap_idx);
        }
    }
    return TC_REND_OK;
}

/* ======================================================================
 * Relation table, bucket lookup, live multiset map
 * ====================================================================== */

static uint64_t rel_make_key(TcTerm head, uint8_t arity) {
    return ((uint64_t)head << 8) | (uint64_t)arity;
}

static bool rel_map_grow(TcRendezvousIndex *idx) {
    size_t ncap = idx->rel_cap ? idx->rel_cap * 2u : 32u;
    TcRelSlot *slots = calloc(ncap, sizeof(*slots));
    if (!slots) return false;
    size_t mask = ncap - 1u;
    for (size_t i = 0u; i < idx->rel_cap; ++i) {
        if (!idx->rels[i].key) continue;
        size_t pos = (size_t)splitmix64(idx->rels[i].key) & mask;
        while (slots[pos].key) pos = (pos + 1u) & mask;
        slots[pos] = idx->rels[i];
    }
    free(idx->rels);
    idx->rels = slots;
    idx->rel_cap = ncap;
    return true;
}

static TcRelEntry *rel_get_or_create(TcRendezvousIndex *idx, TcTerm head, uint8_t arity) {
    uint64_t key = rel_make_key(head, arity);
    if (idx->rel_cap > 0u) {
        size_t mask = idx->rel_cap - 1u;
        size_t pos = (size_t)splitmix64(key) & mask;
        while (idx->rels[pos].key) {
            if (idx->rels[pos].key == key) return idx->rels[pos].entry;
            pos = (pos + 1u) & mask;
        }
    }
    if (idx->rel_cap == 0u || (idx->rel_used + 1u) * 4u > idx->rel_cap * 3u) {
        if (!rel_map_grow(idx)) return NULL;
    }
    TcRelEntry *e = calloc(1u, sizeof(*e));
    if (!e) return NULL;
    e->head = head;
    e->arity = arity;
    size_t mask = idx->rel_cap - 1u;
    size_t pos = (size_t)splitmix64(key) & mask;
    while (idx->rels[pos].key) pos = (pos + 1u) & mask;
    idx->rels[pos] = (TcRelSlot){key, e};
    idx->rel_used++;
    return e;
}

static TcBucketMeta *get_or_create_bucket(TcRendezvousIndex *idx, const TcBucketKey *key) {
    uint64_t hash = bucket_key_hash(key);
    CettaShardedRendezvousShard *shard = cetta_sharded_rendezvous_shard(&idx->table, hash);
    CettaRendezvousBucket *bucket = cetta_sharded_rendezvous_get_or_create_locked(
        shard, key, hash, bucket_key_eq, bucket_key_copy, idx);
    if (!bucket) return NULL;
    TcBucketMeta *meta = (TcBucketMeta *)bucket->key;
    if (!meta->bucket) meta->bucket = bucket;
    return meta;
}

static void extract_msg_key(const TcTerms *t, TcTerm msg, TcTerm head,
                            uint8_t arity, uint16_t key_mask, TcBucketKey *out) {
    out->msg_head = head;
    out->msg_arity = arity;
    out->key_mask = key_mask;
    uint8_t kc = 0u;
    uint16_t m = key_mask;
    while (m) {
        unsigned bit = (unsigned)__builtin_ctz(m);
        out->keys[kc++] = tc_item(t, msg, bit + 1u);
        m &= (uint16_t)(m - 1u);
    }
    out->key_count = kc;
}

static TcMsgSlot *alloc_msg_slot(TcRendezvousIndex *idx) {
    if (idx->free_slots) {
        TcMsgSlot *s = idx->free_slots;
        idx->free_slots = s->free_next;
        memset(s, 0, sizeof(*s));
        return s;
    }
    return calloc(1u, sizeof(TcMsgSlot));
}

static void release_msg_slot(TcRendezvousIndex *idx, TcMsgSlot *s) {
    s->free_next = idx->free_slots;
    idx->free_slots = s;
}

static TcMsgLive *alloc_msg_live(TcRendezvousIndex *idx) {
    if (idx->free_msgs) {
        TcMsgLive *m = idx->free_msgs;
        idx->free_msgs = m->free_next;
        memset(m, 0, sizeof(*m));
        return m;
    }
    return calloc(1u, sizeof(TcMsgLive));
}

static void release_msg_live(TcRendezvousIndex *idx, TcMsgLive *m) {
    m->free_next = idx->free_msgs;
    idx->free_msgs = m;
}

static TcWaiterNode *alloc_waiter(TcRendezvousIndex *idx) {
    if (idx->free_waiters) {
        TcWaiterNode *w = idx->free_waiters;
        idx->free_waiters = w->free_next;
        memset(w, 0, sizeof(*w));
        return w;
    }
    return calloc(1u, sizeof(TcWaiterNode));
}

static void release_waiter(TcRendezvousIndex *idx, TcWaiterNode *w) {
    w->free_next = idx->free_waiters;
    idx->free_waiters = w;
}

static bool attach_msg_to_schema(TcRendezvousIndex *idx, TcMsgLive *ml, uint16_t key_mask) {
    TcBucketKey bkey;
    extract_msg_key(idx->terms, ml->msg, ml->rel->head, ml->rel->arity, key_mask, &bkey);
    TcBucketMeta *meta = get_or_create_bucket(idx, &bkey);
    if (!meta) return false;
    TcMsgSlot *slot;
    if (!ml->inline_used) {
        slot = &ml->inline_slot;
        memset(slot, 0, sizeof(*slot));
        ml->inline_used = true;
    } else {
        slot = alloc_msg_slot(idx);
        if (!slot) return false;
        slot->next_slot = ml->extra_slots;
        ml->extra_slots = slot;
    }
    slot->meta = meta;
    slot->owner = ml;
    cetta_rendezvous_queue_append(&meta->bucket->side_a, &slot->link);
    bucket_sync_active(idx, meta);
    return true;
}

static void detach_msg_slots(TcRendezvousIndex *idx, TcMsgLive *ml) {
    if (ml->inline_used) {
        TcBucketMeta *meta = ml->inline_slot.meta;
        cetta_rendezvous_queue_remove(&meta->bucket->side_a, &ml->inline_slot.link);
        bucket_sync_active(idx, meta);
        ml->inline_used = false;
    }
    TcMsgSlot *s = ml->extra_slots;
    ml->extra_slots = NULL;
    while (s) {
        TcMsgSlot *next = s->next_slot;
        TcBucketMeta *meta = s->meta;
        cetta_rendezvous_queue_remove(&meta->bucket->side_a, &s->link);
        bucket_sync_active(idx, meta);
        release_msg_slot(idx, s);
        s = next;
    }
}

static void detach_msg_from_schema(TcRendezvousIndex *idx, TcMsgLive *ml, uint16_t key_mask) {
    if (ml->extra_slots && ml->extra_slots->meta->key.key_mask == key_mask) {
        TcMsgSlot *s = ml->extra_slots;
        ml->extra_slots = s->next_slot;
        TcBucketMeta *meta = s->meta;
        cetta_rendezvous_queue_remove(&meta->bucket->side_a, &s->link);
        bucket_sync_active(idx, meta);
        release_msg_slot(idx, s);
        return;
    }
    if (ml->inline_used && ml->inline_slot.meta->key.key_mask == key_mask) {
        TcBucketMeta *meta = ml->inline_slot.meta;
        cetta_rendezvous_queue_remove(&meta->bucket->side_a, &ml->inline_slot.link);
        bucket_sync_active(idx, meta);
        ml->inline_used = false;
    }
}

static bool register_schema(TcRendezvousIndex *idx, TcTerm head, uint8_t arity, uint16_t key_mask) {
    TcRelEntry *rel = rel_get_or_create(idx, head, arity);
    if (!rel) return false;
    for (uint32_t i = 0u; i < rel->schema_count; ++i) {
        if (rel->schemas[i] == key_mask) return true;
    }
    if (rel->schema_count == rel->schema_cap) {
        uint32_t ncap = rel->schema_cap ? rel->schema_cap * 2u : 4u;
        uint16_t *grown = realloc(rel->schemas, ncap * sizeof(*grown));
        if (!grown) return false;
        rel->schemas = grown;
        rel->schema_cap = ncap;
    }
    rel->schemas[rel->schema_count++] = key_mask;
    /* Backfill existing live messages of (head, arity) so arrival order never matters. */
    for (TcMsgLive *ml = rel->live_head; ml; ml = ml->rel_next) {
        if (!attach_msg_to_schema(idx, ml, key_mask)) {
            for (TcMsgLive *prev = rel->live_head; prev && prev != ml; prev = prev->rel_next) {
                detach_msg_from_schema(idx, prev, key_mask);
            }
            rel->schema_count--;
            return false;
        }
    }
    return true;
}

static bool atom_map_rehash(TcRendezvousIndex *idx, size_t ncap) {
    TcLiveAtom *slots = calloc(ncap, sizeof(*slots));
    if (!slots) return false;
    size_t mask = ncap - 1u;
    for (size_t i = 0u; i < idx->atom_cap; ++i) {
        TcTerm a = idx->atoms[i].atom;
        if (!a || a == TC_ATOM_TOMBSTONE) continue;
        size_t pos = (size_t)splitmix64(a) & mask;
        while (slots[pos].atom) pos = (pos + 1u) & mask;
        slots[pos] = idx->atoms[i];
    }
    free(idx->atoms);
    idx->atoms = slots;
    idx->atom_cap = ncap;
    idx->atom_tombstones = 0u;
    return true;
}

static const TcLiveAtom *atom_map_find_const(const TcRendezvousIndex *idx, TcTerm atom) {
    if (idx->atom_cap == 0u) return NULL;
    size_t mask = idx->atom_cap - 1u;
    size_t pos = (size_t)splitmix64(atom) & mask;
    while (idx->atoms[pos].atom) {
        if (idx->atoms[pos].atom == atom) return &idx->atoms[pos];
        pos = (pos + 1u) & mask;
    }
    return NULL;
}

static TcLiveAtom *atom_map_find(TcRendezvousIndex *idx, TcTerm atom) {
    if (idx->atom_cap == 0u) return NULL;
    size_t mask = idx->atom_cap - 1u;
    size_t pos = (size_t)splitmix64(atom) & mask;
    while (idx->atoms[pos].atom) {
        if (idx->atoms[pos].atom == atom) return &idx->atoms[pos];
        pos = (pos + 1u) & mask;
    }
    return NULL;
}

static TcLiveAtom *atom_map_find_or_insert(TcRendezvousIndex *idx, TcTerm atom, bool *created) {
    if (idx->atom_cap == 0u ||
        (idx->atom_used + idx->atom_tombstones + 1u) * 4u > idx->atom_cap * 3u) {
        size_t ncap = idx->atom_cap ? idx->atom_cap : 64u;
        if ((idx->atom_used + 1u) * 2u > ncap) ncap *= 2u;
        if (!atom_map_rehash(idx, ncap)) return NULL;
    }
    size_t mask = idx->atom_cap - 1u;
    size_t pos = (size_t)splitmix64(atom) & mask;
    size_t first_tomb = SIZE_MAX;
    while (idx->atoms[pos].atom) {
        if (idx->atoms[pos].atom == atom) {
            *created = false;
            return &idx->atoms[pos];
        }
        if (idx->atoms[pos].atom == TC_ATOM_TOMBSTONE && first_tomb == SIZE_MAX)
            first_tomb = pos;
        pos = (pos + 1u) & mask;
    }
    if (first_tomb != SIZE_MAX) {
        pos = first_tomb;
        idx->atom_tombstones--;
    }
    idx->atoms[pos] = (TcLiveAtom){.atom = atom};
    idx->atom_used++;
    *created = true;
    return &idx->atoms[pos];
}

static void atom_map_delete(TcRendezvousIndex *idx, TcLiveAtom *entry) {
    entry->atom = TC_ATOM_TOMBSTONE;
    entry->copies = 0u;
    entry->waiter = NULL;
    entry->msg = NULL;
    idx->atom_used--;
    idx->atom_tombstones++;
}

/* ======================================================================
 * Lifecycle
 * ====================================================================== */

TcRendezvousIndex *tc_rendezvous_new(TcTerms *t, const ProgramView *v) {
    if (!t || !v) return NULL;
    if (!view_check_normals(t, v, TC_STORE_MULTISET)) return NULL;
    TcRendezvousIndex *idx = calloc(1u, sizeof(*idx));
    if (!idx) return NULL;
    idx->terms = t;
    idx->view = *v;
    if (v->norm_cancels || v->norm_carriers || t->norm_count) {
        if (!push_norms(t, &idx->norm_saved, v->norm_cancel, v->norm_cancels,
                        v->norm_carrier, v->norm_carriers)) {
            free(idx->norm_saved.extra);
            free(idx);
            return NULL;
        }
        idx->norm_pushed = true;
    }
    idx->binder = tc_binder_new(t);
    if (!idx->binder) {
        tc_rendezvous_free(idx);
        return NULL;
    }
    /* Phase 1: single shard in CettaShardedRendezvous. */
    if (!cetta_sharded_rendezvous_init(&idx->table, 1u)) {
        tc_rendezvous_free(idx);
        return NULL;
    }
    return idx;
}

void tc_rendezvous_free(TcRendezvousIndex *idx) {
    if (!idx) return;
    if (idx->binder) {
        tc_binder_free(idx->binder);
        idx->binder = NULL;
    }
    if (idx->norm_pushed) {
        pop_norms(idx->terms, &idx->norm_saved);
        idx->norm_pushed = false;
    }
    free(idx->norm_saved.extra);

    /* Free live waiter and message nodes before tearing down buckets. */
    for (size_t i = 0u; i < idx->atom_cap; ++i) {
        TcTerm a = idx->atoms[i].atom;
        if (!a || a == TC_ATOM_TOMBSTONE) continue;
        free(idx->atoms[i].waiter);
        if (idx->atoms[i].msg) {
            TcMsgSlot *s = idx->atoms[i].msg->extra_slots;
            while (s) {
                TcMsgSlot *next = s->next_slot;
                free(s);
                s = next;
            }
            free(idx->atoms[i].msg);
        }
    }
    free(idx->atoms);

    while (idx->free_waiters) {
        TcWaiterNode *next = idx->free_waiters->free_next;
        free(idx->free_waiters);
        idx->free_waiters = next;
    }
    while (idx->free_msgs) {
        TcMsgLive *next = idx->free_msgs->free_next;
        free(idx->free_msgs);
        idx->free_msgs = next;
    }
    while (idx->free_slots) {
        TcMsgSlot *next = idx->free_slots->free_next;
        free(idx->free_slots);
        idx->free_slots = next;
    }

    for (TcBucketMeta *m = idx->all_buckets; m; m = m->all_next) {
        free(m->best_m);
        m->best_m = NULL;
    }
    cetta_sharded_rendezvous_free(&idx->table);

    for (size_t i = 0u; i < idx->action_cap; ++i) {
        if (idx->actions[i].code) action_free(idx->actions[i].act);
    }
    free(idx->actions);

    for (size_t i = 0u; i < idx->rel_cap; ++i) {
        if (idx->rels[i].key && idx->rels[i].entry) {
            free(idx->rels[i].entry->schemas);
            free(idx->rels[i].entry);
        }
    }
    free(idx->rels);

    free(idx->heap);
    free(idx->buf_atoms);
    free(idx->dfs_stack);
    free(idx->scratch_a.raw_m);
    free(idx->scratch_a.m);
    free(idx->scratch_b.raw_m);
    free(idx->scratch_b.m);
    free(idx);
}

/* ======================================================================
 * Incremental multiset add / remove
 * ====================================================================== */

static TcRendezvousStatus validate_atomic_elem(TcRendezvousIndex *idx,
                                               TcTerm atom,
                                               const TcKeyedAction **out_act) {
    *out_act = NULL;
    TcTerms *t = idx->terms;
    if (!atom || t->clause_patterns || !tc_ground(t, atom)) return TC_REND_FALLBACK;
    if (term_has_unsupported_syntax(t, atom, true)) return TC_REND_FALLBACK;
    if (tc_has_binding(t, atom) && tc_locally_closed(t, atom) != TC_DECIDED_ADMITTED)
        return TC_REND_FALLBACK;

    TcRendezvousStatus cst = classify_action_normalized(idx, atom, out_act);
    if (cst == TC_REND_OK) return TC_REND_OK;
    if (cst == TC_REND_DECLINED) return TC_REND_FALLBACK;
    if (cst == TC_REND_OOM) return TC_REND_OOM;

    if (is_rewrite_atom(t, &idx->view, atom)) return TC_REND_FALLBACK;
    if (tc_kind(t, atom) == TC_EXPRESSION && tc_length(t, atom) >= 1u) {
        TcTerm head = tc_item(t, atom, 0u);
        if (tc_kind(t, head) == TC_SYMBOL && tc_rendezvous_head_blocked(t, &idx->view, head))
            return TC_REND_FALLBACK;
    }
    return TC_REND_OK;
}

static TcRendezvousStatus remove_single_atom(TcRendezvousIndex *idx,
                                             TcTerm atom,
                                             uint32_t copies);

static bool check_add_overflow(const TcRendezvousIndex *idx,
                               const TcTerm *elems,
                               uint32_t n_elems,
                               uint32_t copies,
                               TcTerm rem1,
                               TcTerm rem2) {
    if (n_elems == 0u || copies == 0u) return true;
    if ((uint64_t)copies > UINT64_MAX / (uint64_t)n_elems) return false;
    uint64_t total_add = (uint64_t)n_elems * (uint64_t)copies;
    uint64_t base_total = idx->total_atoms;
    if (rem1 && base_total > 0u) base_total--;
    if (rem2 && base_total > 0u) base_total--;
    if (total_add > UINT64_MAX - base_total) return false;

    if (n_elems == 1u) {
        TcTerm a = elems[0];
        const TcLiveAtom *live = atom_map_find_const(idx, a);
        uint64_t cur = live ? (uint64_t)live->copies : 0u;
        if (rem1 == a && cur > 0u) cur--;
        if (rem2 == a && cur > 0u) cur--;
        return (uint64_t)copies <= (uint64_t)UINT32_MAX - cur;
    }

    TcTerm small[32];
    TcTerm *sorted = n_elems <= 32u ? small : malloc(n_elems * sizeof(*sorted));
    if (!sorted) return false;
    memcpy(sorted, elems, n_elems * sizeof(*sorted));
    if (!sort_term_ids(sorted, n_elems)) {
        if (sorted != small) free(sorted);
        return false;
    }

    bool ok = true;
    uint32_t i = 0u;
    while (i < n_elems) {
        TcTerm a = sorted[i];
        uint32_t run = 1u;
        while (i + run < n_elems && sorted[i + run] == a) ++run;
        const TcLiveAtom *live = atom_map_find_const(idx, a);
        uint64_t cur = live ? (uint64_t)live->copies : 0u;
        if (rem1 == a && cur > 0u) cur--;
        if (rem2 == a && cur > 0u) cur--;
        if ((uint64_t)run > ((uint64_t)UINT32_MAX - cur) / (uint64_t)copies) {
            ok = false;
            break;
        }
        i += run;
    }
    if (sorted != small) free(sorted);
    return ok;
}

static TcRendezvousStatus insert_validated_elem(TcRendezvousIndex *idx,
                                                TcTerm atom,
                                                uint32_t copies,
                                                const TcKeyedAction *act) {
    if (copies == 0u) return TC_REND_OK;
    if ((uint64_t)copies > UINT64_MAX - idx->total_atoms) return TC_REND_OOM;

    TcLiveAtom *existing = atom_map_find(idx, atom);
    if (existing) {
        if (copies > UINT32_MAX - existing->copies) return TC_REND_OOM;
        existing->copies += copies;
        if (existing->waiter) existing->waiter->copies += copies;
        if (existing->msg) existing->msg->copies += copies;
        idx->total_atoms += (uint64_t)copies;
        top_note_add(idx, atom, copies);
        return TC_REND_OK;
    }

    if (act) {
        if (!register_schema(idx, act->msg_head, act->msg_arity, act->key_mask))
            return TC_REND_OOM;
        TcBucketKey bkey = {
            .msg_head = act->msg_head,
            .msg_arity = act->msg_arity,
            .key_count = act->key_count,
            .key_mask = act->key_mask,
        };
        if (act->key_count)
            memcpy(bkey.keys, act->keys, act->key_count * sizeof(*bkey.keys));
        TcBucketMeta *meta = get_or_create_bucket(idx, &bkey);
        if (!meta) return TC_REND_OOM;
        TcWaiterNode *w = alloc_waiter(idx);
        if (!w) return TC_REND_OOM;
        bool created = false;
        TcLiveAtom *live = atom_map_find_or_insert(idx, atom, &created);
        if (!live) {
            release_waiter(idx, w);
            return TC_REND_OOM;
        }
        live->copies = copies;
        live->role = TC_ROLE_WAITER;
        w->meta = meta;
        w->act = act;
        w->copies = copies;
        live->waiter = w;
        idx->total_atoms += (uint64_t)copies;
        top_note_add(idx, atom, copies);
        cetta_rendezvous_queue_append(&meta->bucket->side_b, &w->link);
        bucket_sync_active(idx, meta);
        return TC_REND_OK;
    }

    TcTerms *t = idx->terms;
    TcRelEntry *rel = NULL;
    TcMsgLive *ml = NULL;
    if (tc_kind(t, atom) == TC_EXPRESSION) {
        uint32_t len = tc_length(t, atom);
        if (len >= 2u && len <= (uint32_t)(TC_REND_MAX_ARGS + 1u)) {
            TcTerm head = tc_item(t, atom, 0u);
            if (tc_kind(t, head) == TC_SYMBOL && !is_any_norm_ctor(t, head)) {
                uint8_t arity = (uint8_t)(len - 1u);
                rel = rel_get_or_create(idx, head, arity);
                if (!rel) return TC_REND_OOM;
                ml = alloc_msg_live(idx);
                if (!ml) return TC_REND_OOM;
                ml->msg = atom;
                ml->copies = copies;
                ml->rel = rel;
                for (uint32_t si = 0u; si < rel->schema_count; ++si) {
                    if (!attach_msg_to_schema(idx, ml, rel->schemas[si])) {
                        detach_msg_slots(idx, ml);
                        release_msg_live(idx, ml);
                        return TC_REND_OOM;
                    }
                }
            }
        }
    }

    bool created = false;
    TcLiveAtom *live = atom_map_find_or_insert(idx, atom, &created);
    if (!live) {
        if (ml) {
            detach_msg_slots(idx, ml);
            release_msg_live(idx, ml);
        }
        return TC_REND_OOM;
    }

    live->copies = copies;
    live->role = TC_ROLE_DATA;
    if (ml) {
        ml->rel_prev = rel->live_tail;
        ml->rel_next = NULL;
        if (rel->live_tail) rel->live_tail->rel_next = ml;
        else rel->live_head = ml;
        rel->live_tail = ml;
        live->msg = ml;
    }
    idx->total_atoms += (uint64_t)copies;
    top_note_add(idx, atom, copies);
    return TC_REND_OK;
}

static TcRendezvousStatus add_atom_with_budget(TcRendezvousIndex *idx,
                                               TcTerm atom,
                                               uint32_t copies,
                                               uint64_t *budget_remaining) {
    if (!idx || !atom) return TC_REND_DECLINED;
    if (copies == 0u) return TC_REND_OK;
    TcTerms *t = idx->terms;
    if (!tc_ground(t, atom)) return TC_REND_FALLBACK;

    uint64_t local_budget = budget_remaining ? *budget_remaining : UINT64_MAX;
    if (tc_has_binding(t, atom)) {
        TcDecision lc = tc_locally_closed(t, atom);
        if (lc == TC_DECIDED_NO_MEMORY) return TC_REND_OOM;
        if (lc != TC_DECIDED_ADMITTED) return TC_REND_FALLBACK;
        if (t->node[atom].binder_flags & TC_INFO_HAS_APPLICATION) {
            TcTerm computed = 0u;
            TcDecision st = tc_binder_compute(
                idx->binder, atom, budget_remaining ? &local_budget : NULL, &computed);
            if (st == TC_DECIDED_INTERRUPTED) return TC_REND_BUDGET;
            if (st == TC_DECIDED_NO_MEMORY) return TC_REND_OOM;
            if (st != TC_DECIDED_ADMITTED) return TC_REND_FALLBACK;
            atom = computed;
        }
    }

    if (t->norm_count) {
        atom = normalize_term_bottom_up(t, atom);
        if (!atom || t->failed) return TC_REND_OOM;
    }

    uint32_t n_elems = 0u;
    uint32_t cap = (uint32_t)idx->buf_atoms_cap;
    TcRendezvousStatus ust = unpack_open_atom(t, atom, &idx->buf_atoms, &n_elems, &cap);
    idx->buf_atoms_cap = cap;
    if (ust != TC_REND_OK) return ust;
    if (n_elems == 0u) {
        if (budget_remaining) *budget_remaining = local_budget;
        return TC_REND_OK;
    }

    /* Validate all unpacked elements and check copy overflow BEFORE mutating state. */
    const TcKeyedAction *small_acts[16];
    const TcKeyedAction **acts = n_elems <= 16u ? small_acts : malloc(n_elems * sizeof(*acts));
    if (!acts) return TC_REND_OOM;
    for (uint32_t i = 0u; i < n_elems; ++i) {
        TcRendezvousStatus vst = validate_atomic_elem(idx, idx->buf_atoms[i], &acts[i]);
        if (vst != TC_REND_OK) {
            if (acts != small_acts) free(acts);
            return vst;
        }
    }
    if (!check_add_overflow(idx, idx->buf_atoms, n_elems, copies, 0u, 0u)) {
        if (acts != small_acts) free(acts);
        return TC_REND_OOM;
    }
    for (uint32_t i = 0u; i < n_elems; ++i) {
        TcRendezvousStatus ist = insert_validated_elem(idx, idx->buf_atoms[i], copies, acts[i]);
        if (ist != TC_REND_OK) {
            for (uint32_t k = 0u; k < i; ++k) {
                (void)remove_single_atom(idx, idx->buf_atoms[k], copies);
            }
            if (acts != small_acts) free(acts);
            return ist;
        }
    }
    if (acts != small_acts) free(acts);
    if (budget_remaining) *budget_remaining = local_budget;
    return TC_REND_OK;
}

TcRendezvousStatus tc_rendezvous_add_atom(TcRendezvousIndex *idx,
                                          TcTerm atom,
                                          uint32_t copies) {
    return add_atom_with_budget(idx, atom, copies, NULL);
}

TcRendezvousStatus tc_rendezvous_add_atoms(TcRendezvousIndex *idx,
                                           const TcTerm *atoms,
                                           size_t count) {
    if (!idx) return TC_REND_DECLINED;
    for (size_t i = 0u; i < count; ++i) {
        TcRendezvousStatus st = add_atom_with_budget(idx, atoms[i], 1u, NULL);
        if (st != TC_REND_OK) return st;
    }
    return TC_REND_OK;
}

static TcRendezvousStatus remove_single_atom(TcRendezvousIndex *idx,
                                             TcTerm atom,
                                             uint32_t copies) {
    if (copies == 0u) return TC_REND_OK;
    TcLiveAtom *live = atom_map_find(idx, atom);
    if (!live || live->copies < copies) return TC_REND_DECLINED;

    live->copies -= copies;
    idx->total_atoms -= (uint64_t)copies;
    top_note_remove(idx, atom, copies);

    if (live->copies > 0u) {
        if (live->waiter) live->waiter->copies -= copies;
        if (live->msg) live->msg->copies -= copies;
        return TC_REND_OK;
    }

    if (live->waiter) {
        TcWaiterNode *w = live->waiter;
        TcBucketMeta *meta = w->meta;
        cetta_rendezvous_queue_remove(&meta->bucket->side_b, &w->link);
        bucket_sync_active(idx, meta);
        release_waiter(idx, w);
    }

    if (live->msg) {
        TcMsgLive *ml = live->msg;
        TcRelEntry *rel = ml->rel;
        detach_msg_slots(idx, ml);
        if (ml->rel_prev) ml->rel_prev->rel_next = ml->rel_next;
        else rel->live_head = ml->rel_next;
        if (ml->rel_next) ml->rel_next->rel_prev = ml->rel_prev;
        else rel->live_tail = ml->rel_prev;
        release_msg_live(idx, ml);
    }

    atom_map_delete(idx, live);
    return TC_REND_OK;
}

TcRendezvousStatus tc_rendezvous_remove_atom(TcRendezvousIndex *idx,
                                             TcTerm atom,
                                             uint32_t copies) {
    if (!idx || !atom) return TC_REND_DECLINED;
    if (copies == 0u) return TC_REND_OK;
    TcTerms *t = idx->terms;

    /* Fast path when the atom is directly present (already normalized and atomic). */
    TcLiveAtom *direct = atom_map_find(idx, atom);
    if (direct) {
        return remove_single_atom(idx, atom, copies);
    }

    if (t->norm_count) {
        atom = normalize_term_bottom_up(t, atom);
        if (!atom || t->failed) return TC_REND_OOM;
    }

    uint32_t n_elems = 0u;
    uint32_t cap = (uint32_t)idx->buf_atoms_cap;
    TcRendezvousStatus ust = unpack_open_atom(t, atom, &idx->buf_atoms, &n_elems, &cap);
    idx->buf_atoms_cap = cap;
    if (ust != TC_REND_OK) return ust;
    if (n_elems == 0u) return TC_REND_OK;

    if (n_elems == 1u) {
        return remove_single_atom(idx, idx->buf_atoms[0], copies);
    }

    /* Transactional all-or-nothing check across all unpacked open-carrier elements. */
    TcTerm small[32];
    TcTerm *sorted = n_elems <= 32u ? small : malloc(n_elems * sizeof(*sorted));
    if (!sorted) return TC_REND_OOM;
    memcpy(sorted, idx->buf_atoms, n_elems * sizeof(*sorted));
    if (!sort_term_ids(sorted, n_elems)) {
        if (sorted != small) free(sorted);
        return TC_REND_OOM;
    }

    bool enough = true;
    uint32_t i = 0u;
    while (i < n_elems) {
        TcTerm a = sorted[i];
        uint32_t run = 1u;
        while (i + run < n_elems && sorted[i + run] == a) ++run;
        TcLiveAtom *live = atom_map_find(idx, a);
        if (!live || (uint64_t)run > (uint64_t)live->copies / (uint64_t)copies) {
            enough = false;
            break;
        }
        i += run;
    }
    if (sorted != small) free(sorted);
    if (!enough) return TC_REND_DECLINED;

    for (uint32_t k = 0u; k < n_elems; ++k) {
        (void)remove_single_atom(idx, idx->buf_atoms[k], copies);
    }
    return TC_REND_OK;
}

/* ======================================================================
 * Exact canonical-min selection & firing execution
 * ====================================================================== */

typedef struct ChosenFiring {
    const TcKeyedAction *act;
    TcTerm msg;
    TcTerm t[2];
    uint32_t nt;
    TcTerm *m;
    uint32_t nm;
    uint32_t m_cap;
    bool valid;
} ChosenFiring;

static TcRendezvousStatus consider_bucket_exact(TcRendezvousIndex *idx,
                                                TcBucketMeta *meta,
                                                const uint64_t *budget_limit,
                                                ChosenFiring *best) {
    CettaRendezvousBucket *b = meta->bucket;
    if (b->side_a.count == 1u && b->side_b.count == 1u && meta->has_cached) {
        if (!best->valid ||
            delta_cmp_state(idx,
                            meta->best_t, meta->best_nt, meta->best_m, meta->best_nm,
                            best->t, best->nt, best->m, best->nm) < 0) {
            best->valid = true;
            best->act = meta->best_waiter->act;
            best->msg = meta->best_msg->msg;
            best->nt = meta->best_nt;
            best->t[0] = meta->best_t[0];
            best->t[1] = meta->best_t[1];
            best->nm = meta->best_nm;
            if (best->nm > 0u) {
                if (!reserve_terms_u32(&best->m, &best->m_cap, best->nm))
                    return TC_REND_OOM;
                memcpy(best->m, meta->best_m, best->nm * sizeof(*best->m));
            }
        }
        return TC_REND_OK;
    }

    for (CettaRendezvousNode *wn = b->side_b.head; wn; wn = wn->next) {
        TcWaiterNode *w = CETTA_RENDEZVOUS_ENTRY(wn, TcWaiterNode, link);
        for (CettaRendezvousNode *mn = b->side_a.head; mn; mn = mn->next) {
            TcMsgSlot *ms = CETTA_RENDEZVOUS_ENTRY(mn, TcMsgSlot, link);
            TcMsgLive *ml = ms->owner;
            uint64_t probe_budget = budget_limit ? *budget_limit : UINT64_MAX;
            TcRendezvousStatus st = compute_firing_delta(
                idx, w->act, ml->msg, budget_limit ? &probe_budget : NULL, true, &idx->scratch_a);
            if (st != TC_REND_OK) return st;
            if (!best->valid ||
                delta_cmp_state(idx,
                                idx->scratch_a.t, idx->scratch_a.nt,
                                idx->scratch_a.m, idx->scratch_a.nm,
                                best->t, best->nt, best->m, best->nm) < 0) {
                best->valid = true;
                best->act = w->act;
                best->msg = ml->msg;
                best->nt = idx->scratch_a.nt;
                best->t[0] = idx->scratch_a.t[0];
                best->t[1] = idx->scratch_a.t[1];
                best->nm = idx->scratch_a.nm;
                if (best->nm > 0u) {
                    if (!reserve_terms_u32(&best->m, &best->m_cap, best->nm))
                        return TC_REND_OOM;
                    memcpy(best->m, idx->scratch_a.m, best->nm * sizeof(*best->m));
                }
            }
        }
    }
    return TC_REND_OK;
}

static TcRendezvousStatus select_canonical_min(TcRendezvousIndex *idx,
                                               const uint64_t *budget_limit,
                                               const TcKeyedAction **out_act,
                                               TcTerm *out_msg) {
    TcRendezvousStatus st = flush_dirty_buckets(idx, budget_limit);
    if (st != TC_REND_OK) return st;
    if (idx->heap_len == 0u) return TC_REND_DECLINED;

    refresh_top_atoms(idx);
    uint64_t top_total = 0u;
    for (size_t i = 0u; i < idx->top_len; ++i) top_total += (uint64_t)idx->top_cnt[i];
    TcTerm g3 = (top_total >= 3u && idx->top_len > 0u) ? idx->top_atom[idx->top_len - 1u] : 0u;

    TcBucketMeta *root = idx->heap[0];
    ChosenFiring best = {0};
    st = consider_bucket_exact(idx, root, budget_limit, &best);
    if (st != TC_REND_OK) { free(best.m); return st; }

    size_t sp = 0u;
    if (idx->heap_len > 1u) {
        if (idx->dfs_cap < 32u) {
            size_t *grown = realloc(idx->dfs_stack, 32u * sizeof(*grown));
            if (!grown) { free(best.m); return TC_REND_OOM; }
            idx->dfs_stack = grown;
            idx->dfs_cap = 32u;
        }
        if (idx->heap_len > 2u) idx->dfs_stack[sp++] = 2u;
        idx->dfs_stack[sp++] = 1u;
    }

    while (sp > 0u) {
        size_t hi = idx->dfs_stack[--sp];
        TcBucketMeta *m = idx->heap[hi];
        TcTerm x_star = 0u;
        (void)delta_lex_diff(idx->terms,
                             root->best_t, root->best_nt, root->best_m, root->best_nm,
                             m->best_t, m->best_nt, m->best_m, m->best_nm,
                             &x_star);
        /* Prune entire subtree when root strictly beats m at an atom < g3. */
        if (x_star != 0u && g3 != 0u && tc_term_order(idx->terms, x_star, g3) < 0)
            continue;
        st = consider_bucket_exact(idx, m, budget_limit, &best);
        if (st != TC_REND_OK) { free(best.m); return st; }
        size_t l = 2u * hi + 1u;
        size_t r = l + 1u;
        if (sp + 2u > idx->dfs_cap) {
            size_t ncap = idx->dfs_cap * 2u;
            size_t *grown = realloc(idx->dfs_stack, ncap * sizeof(*grown));
            if (!grown) { free(best.m); return TC_REND_OOM; }
            idx->dfs_stack = grown;
            idx->dfs_cap = ncap;
        }
        if (r < idx->heap_len) idx->dfs_stack[sp++] = r;
        if (l < idx->heap_len) idx->dfs_stack[sp++] = l;
    }

    *out_act = best.act;
    *out_msg = best.msg;
    free(best.m);
    return best.valid ? TC_REND_OK : TC_REND_DECLINED;
}

TcRendezvousStatus tc_rendezvous_fire_one(TcRendezvousIndex *idx,
                                          bool canonical_min,
                                          uint64_t *budget_remaining,
                                          bool *out_fired) {
    if (out_fired) *out_fired = false;
    if (!idx) return TC_REND_DECLINED;
    if (idx->active_count == 0u) return TC_REND_OK;
    if (budget_remaining && *budget_remaining == 0u) return TC_REND_BUDGET;

    const TcKeyedAction *act = NULL;
    TcTerm msg = 0u;

    if (!canonical_min) {
        TcBucketMeta *meta = idx->active_head;
        TcWaiterNode *w = CETTA_RENDEZVOUS_ENTRY(meta->bucket->side_b.head, TcWaiterNode, link);
        TcMsgSlot *ms = CETTA_RENDEZVOUS_ENTRY(meta->bucket->side_a.head, TcMsgSlot, link);
        act = w->act;
        msg = ms->owner->msg;
    } else {
        TcRendezvousStatus sst = select_canonical_min(idx, budget_remaining, &act, &msg);
        if (sst != TC_REND_OK) return sst;
    }

    /* Evaluate the winning firing against a local budget copy; *budget_remaining
     * is ONLY updated once on commit so fallback/budget/OOM leave it untouched. */
    uint64_t step_budget = budget_remaining ? *budget_remaining : UINT64_MAX;
    TcRendezvousStatus dst = compute_firing_delta(
        idx, act, msg, budget_remaining ? &step_budget : NULL, false, &idx->scratch_b);
    if (dst != TC_REND_OK) return dst;

    /* Validate every produced atom BEFORE mutating the multiset or budget. */
    uint32_t nm = idx->scratch_b.raw_nm;
    const TcKeyedAction *small_acts[16];
    const TcKeyedAction **acts = nm <= 16u ? small_acts : malloc(nm * sizeof(*acts));
    if (nm && !acts) return TC_REND_OOM;

    for (uint32_t i = 0u; i < nm; ++i) {
        TcRendezvousStatus vst = validate_atomic_elem(idx, idx->scratch_b.raw_m[i], &acts[i]);
        if (vst != TC_REND_OK) {
            if (acts != small_acts) free(acts);
            return vst;
        }
    }

    if (budget_remaining) {
        if (step_budget == 0u) {
            if (acts != small_acts) free(acts);
            return TC_REND_BUDGET;
        }
        step_budget--;
    }

    if (!check_add_overflow(idx, idx->scratch_b.raw_m, nm, 1u,
                            msg, act->persistent ? 0u : act->code)) {
        if (acts != small_acts) free(acts);
        return TC_REND_OOM;
    }

    /* Commit removals and insertions (transactional rollback on OOM). */
    TcRendezvousStatus rst = remove_single_atom(idx, msg, 1u);
    if (rst != TC_REND_OK) {
        if (acts != small_acts) free(acts);
        return rst;
    }
    if (!act->persistent) {
        rst = remove_single_atom(idx, act->code, 1u);
        if (rst != TC_REND_OK) {
            (void)insert_validated_elem(idx, msg, 1u, NULL);
            if (acts != small_acts) free(acts);
            return rst;
        }
    }
    for (uint32_t i = 0u; i < nm; ++i) {
        TcRendezvousStatus ist = insert_validated_elem(idx, idx->scratch_b.raw_m[i], 1u, acts[i]);
        if (ist != TC_REND_OK) {
            for (uint32_t k = 0u; k < i; ++k) {
                (void)remove_single_atom(idx, idx->scratch_b.raw_m[k], 1u);
            }
            if (!act->persistent) (void)insert_validated_elem(idx, act->code, 1u, act);
            (void)insert_validated_elem(idx, msg, 1u, NULL);
            if (acts != small_acts) free(acts);
            return ist;
        }
    }
    if (acts != small_acts) free(acts);

    if (budget_remaining) *budget_remaining = step_budget;
    idx->steps_fired++;
    if (out_fired) *out_fired = true;
    return TC_REND_OK;
}

TcRendezvousStatus tc_rendezvous_run_to_quiescence(TcRendezvousIndex *idx,
                                                   bool canonical_min,
                                                   uint64_t *budget_remaining,
                                                   bool *out_quiescent,
                                                   bool *out_fallback) {
    if (out_quiescent) *out_quiescent = false;
    if (out_fallback) *out_fallback = false;
    if (!idx) return TC_REND_DECLINED;

    for (;;) {
        if (idx->active_count == 0u) {
            if (out_quiescent) *out_quiescent = true;
            return TC_REND_OK;
        }
        bool fired = false;
        TcRendezvousStatus st = tc_rendezvous_fire_one(idx, canonical_min, budget_remaining, &fired);
        if (st == TC_REND_OK) {
            if (!fired) {
                if (out_quiescent) *out_quiescent = true;
                return TC_REND_OK;
            }
            continue;
        }
        if (st == TC_REND_FALLBACK || st == TC_REND_DECLINED) {
            if (out_fallback) *out_fallback = true;
            return TC_REND_FALLBACK;
        }
        return st;
    }
}

/* ======================================================================
 * Snapshot & counters
 * ====================================================================== */

TcTerm *tc_rendezvous_snapshot_atoms(const TcRendezvousIndex *idx, size_t *out_count) {
    if (out_count) *out_count = 0u;
    if (!idx) return NULL;
    size_t total = (size_t)idx->total_atoms;
    TcTerm *arr = malloc((total ? total : 1u) * sizeof(*arr));
    if (!arr) return NULL;
    size_t pos = 0u;
    for (size_t i = 0u; i < idx->atom_cap; ++i) {
        TcTerm a = idx->atoms[i].atom;
        uint32_t copies = idx->atoms[i].copies;
        if (!a || a == TC_ATOM_TOMBSTONE || copies == 0u) continue;
        for (uint32_t c = 0u; c < copies; ++c) {
            arr[pos++] = a;
        }
    }
    if (!sort_terms(idx->terms, arr, pos)) {
        free(arr);
        return NULL;
    }
    if (out_count) *out_count = pos;
    return arr;
}

uint64_t tc_rendezvous_active_buckets(const TcRendezvousIndex *idx) {
    return idx ? idx->active_count : 0u;
}

uint64_t tc_rendezvous_total_buckets(const TcRendezvousIndex *idx) {
    return idx ? cetta_sharded_rendezvous_total_buckets(&idx->table) : 0u;
}

uint64_t tc_rendezvous_total_atoms(const TcRendezvousIndex *idx) {
    return idx ? idx->total_atoms : 0u;
}

uint64_t tc_rendezvous_steps_fired(const TcRendezvousIndex *idx) {
    return idx ? idx->steps_fired : 0u;
}

uint64_t tc_rendezvous_action_cache_hits(const TcRendezvousIndex *idx) {
    return idx ? idx->action_hits : 0u;
}

uint64_t tc_rendezvous_action_cache_misses(const TcRendezvousIndex *idx) {
    return idx ? idx->action_misses : 0u;
}
