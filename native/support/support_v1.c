#include "support_v1.h"

#include <stdlib.h>
#include <string.h>

#define SUPPORT_NONE UINT32_MAX

typedef struct {
    uint32_t *v;
    uint32_t len, cap;
} U32s;

static bool u32_push(U32s *x, uint32_t a) {
    if (x->len == x->cap) {
        if (x->cap > UINT32_MAX / 2u)
            return false;
        uint32_t cap = x->cap ? 2u * x->cap : 4u;
        uint32_t *v = realloc(x->v, sizeof(*v) * cap);
        if (!v)
            return false;
        x->v = v;
        x->cap = cap;
    }
    x->v[x->len++] = a;
    return true;
}

struct SupportGraph {
    uint32_t natoms, capatoms;
    uint32_t *source;      /* per atom: its source justification, or NONE */
    uint8_t *invalid;      /* per atom: without a source */
    uint8_t *in_active;    /* per atom: listed in `active` */
    U32s *heads;           /* per atom: its justifications */
    U32s *occurs;          /* per atom: the justifications with it in the body,
                            * once per occurrence */
    uint32_t njust, capjust;
    uint32_t *jhead;       /* per justification: its head */
    uint32_t *jstart;      /* per justification: its body's start in jbody */
    uint32_t *jlen;
    uint32_t *jbody;
    uint32_t nbody, capbody;
    uint32_t *need;        /* scratch per justification: body atoms without a source */
    uint32_t *queue;       /* scratch: justifications ready to be sources */
    U32s active;           /* atoms without a source a recheck is to look at */
    U32s stack;
};

static bool activate(SupportGraph *g, uint32_t a) {
    if (g->in_active[a])
        return true;
    g->in_active[a] = 1u;
    return u32_push(&g->active, a);
}

bool support_grow(SupportGraph *g, uint32_t natoms) {
    if (natoms <= g->natoms)
        return true;
    if (natoms > g->capatoms) {
        uint32_t cap = g->capatoms ? g->capatoms : 16u;
        while (cap < natoms) {
            if (cap > UINT32_MAX / 2u)
                return false;
            cap *= 2u;
        }
        uint32_t *source = realloc(g->source, sizeof(*source) * cap);
        if (source)
            g->source = source;
        uint8_t *invalid = realloc(g->invalid, cap);
        if (invalid)
            g->invalid = invalid;
        uint8_t *in_active = realloc(g->in_active, cap);
        if (in_active)
            g->in_active = in_active;
        U32s *heads = realloc(g->heads, sizeof(*heads) * cap);
        if (heads)
            g->heads = heads;
        U32s *occurs = realloc(g->occurs, sizeof(*occurs) * cap);
        if (occurs)
            g->occurs = occurs;
        if (!source || !invalid || !in_active || !heads || !occurs)
            return false;
        g->capatoms = cap;
    }
    for (uint32_t a = g->natoms; a < natoms; a++) {
        g->source[a] = SUPPORT_NONE;
        g->invalid[a] = 1u;
        g->in_active[a] = 0u;
        memset(&g->heads[a], 0, sizeof(g->heads[a]));
        memset(&g->occurs[a], 0, sizeof(g->occurs[a]));
    }
    uint32_t from = g->natoms;
    g->natoms = natoms;
    for (uint32_t a = from; a < natoms; a++)
        if (!activate(g, a))
            return false;
    return true;
}

SupportGraph *support_new(uint32_t natoms) {
    SupportGraph *g = calloc(1u, sizeof(*g));
    if (!g)
        return NULL;
    if (!support_grow(g, natoms)) {
        support_free(g);
        return NULL;
    }
    return g;
}

void support_free(SupportGraph *g) {
    if (!g)
        return;
    for (uint32_t a = 0u; a < g->natoms; a++) {
        free(g->heads[a].v);
        free(g->occurs[a].v);
    }
    free(g->source);
    free(g->invalid);
    free(g->in_active);
    free(g->heads);
    free(g->occurs);
    free(g->jhead);
    free(g->jstart);
    free(g->jlen);
    free(g->jbody);
    free(g->need);
    free(g->queue);
    free(g->active.v);
    free(g->stack.v);
    free(g);
}

uint32_t support_atoms(const SupportGraph *g) {
    return g->natoms;
}

uint32_t support_add(SupportGraph *g, uint32_t head, const uint32_t *body,
                     uint32_t nbody) {
    if (head >= g->natoms || nbody > UINT32_MAX - g->nbody)
        return UINT32_MAX;
    for (uint32_t k = 0u; k < nbody; k++)
        if (body[k] >= g->natoms)
            return UINT32_MAX;
    if (g->njust == g->capjust) {
        if (g->capjust > UINT32_MAX / 2u)
            return UINT32_MAX;
        uint32_t cap = g->capjust ? 2u * g->capjust : 16u;
        uint32_t *jhead = realloc(g->jhead, sizeof(*jhead) * cap);
        if (jhead)
            g->jhead = jhead;
        uint32_t *jstart = realloc(g->jstart, sizeof(*jstart) * cap);
        if (jstart)
            g->jstart = jstart;
        uint32_t *jlen = realloc(g->jlen, sizeof(*jlen) * cap);
        if (jlen)
            g->jlen = jlen;
        uint32_t *need = realloc(g->need, sizeof(*need) * cap);
        if (need)
            g->need = need;
        uint32_t *queue = realloc(g->queue, sizeof(*queue) * cap);
        if (queue)
            g->queue = queue;
        if (!jhead || !jstart || !jlen || !need || !queue)
            return UINT32_MAX;
        g->capjust = cap;
    }
    if (g->nbody + nbody > g->capbody) {
        uint32_t cap = g->capbody ? g->capbody : 64u;
        while (cap < g->nbody + nbody) {
            if (cap > UINT32_MAX / 2u)
                return UINT32_MAX;
            cap *= 2u;
        }
        uint32_t *jbody = realloc(g->jbody, sizeof(*jbody) * cap);
        if (!jbody)
            return UINT32_MAX;
        g->jbody = jbody;
        g->capbody = cap;
    }
    uint32_t j = g->njust;
    if (!u32_push(&g->heads[head], j))
        return UINT32_MAX;
    for (uint32_t k = 0u; k < nbody; k++)
        if (!u32_push(&g->occurs[body[k]], j))
            return UINT32_MAX;
    g->jhead[j] = head;
    g->jstart[j] = g->nbody;
    g->jlen[j] = nbody;
    if (nbody)
        memcpy(g->jbody + g->nbody, body, sizeof(*body) * nbody);
    g->nbody += nbody;
    g->njust++;
    if (g->invalid[head] && !activate(g, head))
        return UINT32_MAX;
    return j;
}

/* A comparator of Boolean wires emits their disjunction and conjunction.
 * The padding wire is false. Equal inputs need no new justification. */
static bool compare_wires(SupportGraph *g, uint32_t *high, uint32_t *low) {
    uint32_t a = *high, b = *low;
    if (b == SUPPORT_NONE || a == b)
        return true;
    if (a == SUPPORT_NONE) {
        *high = b;
        *low = SUPPORT_NONE;
        return true;
    }
    uint32_t h = g->natoms;
    if (h > UINT32_MAX - 2 || !support_grow(g, h + 2) ||
        support_add(g, h, &a, 1) == SUPPORT_NONE ||
        support_add(g, h, &b, 1) == SUPPORT_NONE ||
        support_add(g, h + 1, (uint32_t[]){a, b}, 2) == SUPPORT_NONE)
        return false;
    *high = h;
    *low = h + 1;
    return true;
}

/* Bitonic sort, true first. Wire i then states that at least i+1
 * inputs hold. The length of W is a power of two. */
static bool sort_wires(SupportGraph *g, uint32_t *w, size_t n) {
    for (size_t block = 2; block <= n; block *= 2)
        for (size_t step = block / 2; step; step /= 2)
            for (size_t i = 0; i < n; i += step * 2)
                for (size_t j = i; j < i + step; j++) {
                    uint32_t *a = &w[j], *b = &w[j + step];
                    if (!(i & block ? compare_wires(g, b, a) : compare_wires(g, a, b)))
                        return false;
                }
    return true;
}

/* With R the sum above the low bit, C the low bits and incoming carries,
 * 2R+C >= L iff R+floor((C+(L mod 2))/2) >= ceil(L/2). Each second
 * sorted wire is a carry, starting at the first wire for an odd bound.
 * This uses O(n log²(n+1) log(L+1)) rules, independent of the unary size
 * of the weights. All new dependencies between wires are positive. */
bool support_threshold(SupportGraph *g, uint32_t head,
                       const SupportTerm *terms, uint32_t count, uint64_t bound) {
    if (!g || head >= g->natoms || (count && !terms))
        return false;
    uint64_t shortfall = bound;
    for (uint32_t i = 0; i < count; ++i) {
        if (terms[i].atom >= g->natoms)
            return false;
        uint64_t w = terms[i].weight;
        shortfall -= w < shortfall ? w : shortfall;
    }
    if (shortfall)
        return true;
    if (!bound)
        return support_add(g, head, NULL, 0) != SUPPORT_NONE;

    /* At most count carries enter a bit and count more wires join them. */
    size_t capacity = 1;
    while (capacity < (uint64_t)count * 2) {
        if (capacity > SIZE_MAX / 2 / sizeof(uint32_t))
            return false;
        capacity *= 2;
    }
    uint32_t *w = malloc(sizeof(*w) * capacity);
    if (!w)
        return false;
    size_t n = 0;
    unsigned bit = 0;
    bool ok = true;
    while (ok && bound > 1) {
        for (uint32_t i = 0; i < count; ++i)
            if ((terms[i].weight >> bit) & 1u)
                w[n++] = terms[i].atom;
        size_t width = 1;
        while (width < n)
            width *= 2;
        for (size_t i = n; i < width; ++i)
            w[i] = SUPPORT_NONE;
        ok = sort_wires(g, w, width);
        size_t take = 0;
        for (size_t i = 1u - (bound & 1u); i < n; i += 2)
            w[take++] = w[i];
        n = take;
        bound = (bound >> 1) + (bound & 1u);
        bit++;
    }
    /* The final bound is one. Any carry or remaining high bit suffices. */
    for (uint32_t i = 0; bit < 64 && i < count; ++i)
        if (terms[i].weight >> bit)
            w[n++] = terms[i].atom;
    for (size_t i = 0; ok && i < n; ++i)
        ok = support_add(g, head, &w[i], 1) != SUPPORT_NONE;
    free(w);
    return ok;
}

static bool lose_source(SupportGraph *g, uint32_t a) {
    g->source[a] = SUPPORT_NONE;
    g->invalid[a] = 1u;
    return activate(g, a) && u32_push(&g->stack, a);
}

bool support_lose(SupportGraph *g, uint32_t j) {
    if (j >= g->njust)
        return false;
    uint32_t head = g->jhead[j];
    if (g->source[head] != j)
        return true;
    g->stack.len = 0u;
    bool ok = lose_source(g, head);
    while (ok && g->stack.len > 0u) {
        uint32_t a = g->stack.v[--g->stack.len];
        const U32s *occ = &g->occurs[a];
        for (uint32_t k = 0u; ok && k < occ->len; k++) {
            uint32_t q = occ->v[k];
            uint32_t c = g->jhead[q];
            if (g->source[c] == q)
                ok = lose_source(g, c);
        }
    }
    return ok;
}

bool support_reopen(SupportGraph *g, uint32_t a) {
    return a >= g->natoms || !g->invalid[a] || activate(g, a);
}

static int cmp_u32(const void *x, const void *y) {
    uint32_t a = *(const uint32_t *)x, b = *(const uint32_t *)y;
    return (a > b) - (a < b);
}

/* The active set left by repair is exactly the unsupported frontier.
 * Clients that consume it in place need no sorted copy. */
static void repair(SupportGraph *g, support_enabled_fn enabled,
                   support_excluded_fn excluded, void *context) {
    uint32_t head = 0u, tail = 0u;
    uint32_t kept = 0u;
    for (uint32_t i = 0u; i < g->active.len; i++) {
        uint32_t a = g->active.v[i];
        if (!g->invalid[a] || (excluded && excluded(context, a))) {
            g->in_active[a] = 0u;      /* until reopened or a source is lost */
            continue;
        }
        g->active.v[kept++] = a;
        const U32s *hs = &g->heads[a];
        for (uint32_t k = 0u; k < hs->len; k++) {
            uint32_t j = hs->v[k];
            uint32_t need = 0u;
            for (uint32_t b = 0u; b < g->jlen[j]; b++)
                need += g->invalid[g->jbody[g->jstart[j] + b]];
            g->need[j] = need;
            if (need == 0u && (!enabled || enabled(context, j)))
                g->queue[tail++] = j;
        }
    }
    g->active.len = kept;
    while (head < tail) {
        uint32_t j = g->queue[head++];
        uint32_t a = g->jhead[j];
        if (!g->invalid[a])
            continue;
        g->source[a] = j;
        g->invalid[a] = 0u;
        const U32s *occ = &g->occurs[a];
        for (uint32_t k = 0u; k < occ->len; k++) {
            uint32_t q = occ->v[k];
            uint32_t c = g->jhead[q];
            if (g->invalid[c] && g->in_active[c] &&
                !(excluded && excluded(context, c)) &&
                --g->need[q] == 0u && (!enabled || enabled(context, q)))
                g->queue[tail++] = q;
        }
    }
    kept = 0u;
    for (uint32_t i = 0u; i < g->active.len; i++) {
        uint32_t a = g->active.v[i];
        if (!g->invalid[a]) {
            g->in_active[a] = 0u;
            continue;
        }
        g->active.v[kept++] = a;
    }
    g->active.len = kept;
}

bool support_recheck(SupportGraph *g, support_enabled_fn enabled,
                     support_excluded_fn excluded, void *context,
                     uint32_t **unsupported, uint32_t *count) {
    *unsupported = NULL;
    *count = 0u;
    repair(g, enabled, excluded, context);
    uint32_t n = g->active.len;
    if (n == 0u)
        return true;
    uint32_t *out = malloc(sizeof(*out) * n);
    if (!out)
        return false;
    for (uint32_t i = 0u; i < n; i++)
        out[i] = g->active.v[i];
    if (n > 1u)
        qsort(out, n, sizeof(*out), cmp_u32);
    *unsupported = out;
    *count = n;
    return true;
}

bool support_has_source(const SupportGraph *g, uint32_t a) {
    return a < g->natoms && !g->invalid[a];
}

uint32_t support_source(const SupportGraph *g, uint32_t a) {
    return a < g->natoms ? g->source[a] : SUPPORT_NONE;
}

static bool available(void *context, uint32_t j) {
    return !((const uint8_t *)context)[j];
}

/* Certain atoms grow. Possible atoms are the positive closure of the
 * justifications still available. Hence a new certainty can only remove
 * sources. Each newly impossible atom discharges the negative premises
 * that mention it, without inspecting other premises again.
 * See Program.supportedStep_batch and Program.supportedStep_complete. */
bool support_well_founded(const SupportGraph *g, const SupportGuard *guards,
                          uint32_t count, SupportTruth *out) {
    if (!g || (count && !guards) || (g->natoms && !out))
        return false;
    uint32_t n = g->natoms, m = g->njust;
    if (!n)
        return count == 0;
    for (uint32_t i = 0; i < count; ++i)
        if (guards[i].atom >= n || guards[i].justification >= m)
            return false;

    /* Share the incidence lists. The two worklists and every mutable
     * mark belong to this observation, including on early return. */
    SupportGraph w = *g;
    w.source = calloc(n, sizeof(*w.source));
    w.invalid = calloc(n, 1);
    w.in_active = calloc(n, 1);
    w.active = (U32s){.v = calloc(n, sizeof(uint32_t)), .len = n, .cap = n};
    w.stack = (U32s){.v = calloc(n, sizeof(uint32_t)), .cap = n};
    w.need = calloc(m ? m : 1, sizeof(*w.need));
    w.queue = calloc(m ? m : 1, sizeof(*w.queue));
    uint32_t *start = calloc((size_t)n + 1, sizeof(*start));
    uint32_t *negative = calloc(count ? count : 1, sizeof(*negative));
    uint32_t *remaining = calloc(m ? m : 1, sizeof(*remaining));
    uint8_t *disabled = calloc(m ? m : 1, 1);
    uint32_t *ready = calloc(n, sizeof(*ready));
    bool ok = false;
    if (!w.source || !w.invalid || !w.in_active || !w.active.v || !w.stack.v ||
        !w.need || !w.queue || !start || !negative || !remaining || !disabled || !ready)
        goto done;
    for (uint32_t j = 0; j < m; ++j)
        remaining[j] = g->jlen[j];
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t j = guards[i].justification;
        if (remaining[j] == UINT32_MAX)
            goto done;
        remaining[j]++;
        start[guards[i].atom]++;
    }
    for (uint32_t a = 1; a <= n; ++a)
        start[a] += start[a - 1];
    for (uint32_t i = 0; i < count; ++i)
        negative[--start[guards[i].atom]] = guards[i].justification;

    for (uint32_t a = 0; a < n; ++a) {
        w.source[a] = SUPPORT_NONE;
        w.invalid[a] = w.in_active[a] = 1;
        w.active.v[a] = a;
        out[a] = SUPPORT_UNDECIDED;
    }
    uint32_t next = 0, end = 0;
    for (uint32_t j = 0; j < m; ++j) {
        uint32_t h = g->jhead[j];
        if (!remaining[j] && out[h] == SUPPORT_UNDECIDED) {
            out[h] = SUPPORT_TRUE;
            ready[end++] = h;
        }
    }
    for (;;) {
        while (next < end) {
            uint32_t a = ready[next++];
            bool proved = out[a] == SUPPORT_TRUE;
            if (proved)
                for (uint32_t i = start[a]; i < start[a + 1]; ++i) {
                    uint32_t j = negative[i];
                    if (!disabled[j]) {
                        disabled[j] = 1;
                        if (!support_lose(&w, j))
                            goto done;
                    }
                }
            const uint32_t *occ = proved ? g->occurs[a].v : negative + start[a];
            uint32_t len = proved ? g->occurs[a].len : start[a + 1] - start[a];
            for (uint32_t i = 0; i < len; ++i) {
                uint32_t j = occ[i], h = g->jhead[j];
                if (!--remaining[j] && out[h] == SUPPORT_UNDECIDED) {
                    out[h] = SUPPORT_TRUE;
                    ready[end++] = h;
                }
            }
        }
        repair(&w, available, NULL, disabled);
        if (!w.active.len)
            break;
        /* Lost support is permanent. No later batch adds a source. */
        for (uint32_t i = 0; i < w.active.len; ++i) {
            uint32_t a = w.active.v[i];
            w.in_active[a] = 0;
            out[a] = SUPPORT_FALSE;
            ready[end++] = a;
        }
        w.active.len = 0;
    }
    ok = true;
done:
    free(ready);
    free(disabled);
    free(remaining);
    free(negative);
    free(start);
    free(w.queue);
    free(w.need);
    free(w.stack.v);
    free(w.active.v);
    free(w.in_active);
    free(w.invalid);
    free(w.source);
    return ok;
}
