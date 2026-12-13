#include "tcalc_proofs.h"
#include <stdlib.h>
#include <string.h>

/* For each height keep one count per answer class. Alternative
 * producers add, independent uses of premises multiply. Saturation
 * suffices to select every index below SIZE_MAX. It never certifies
 * that the set of proofs has stopped growing. */
struct TcProofFamily {
    const tc_call_report *report;
    size_t *next;
    size_t **counts;
    size_t height, capacity;
    bool complete;
};

static size_t ways(const tc_call_report *r, size_t producer, const size_t *below) {
    const tc_call_evidence *p = &r->evidence[producer - 1];
    size_t n = 1;
    for (size_t j = 0; j < p->nparents; ++j) {
        size_t k = below[r->representative[p->parents[j] - 1] - 1];
        if (!k) return 0;
        n = n > SIZE_MAX / k ? SIZE_MAX : n * k;
    }
    return n;
}

static bool charge(uint64_t *work, size_t n) {
    if (*work < n) { *work = 0; return false; }
    *work -= n;
    return true;
}

static bool reserve(void **array, size_t *capacity, size_t need, size_t width) {
    if (need <= *capacity) return true;
    if (need > SIZE_MAX / width) return false;
    size_t cap = *capacity < 8 ? 8 : *capacity;
    while (cap < need && cap <= SIZE_MAX / width / 2) cap *= 2;
    if (cap < need) cap = need;
    void *larger = realloc(*array, cap * width);
    if (!larger) return false;
    *array = larger;
    *capacity = cap;
    return true;
}

void tc_proofs_close(TcProofFamily *f) {
    if (!f) return;
    if (f->counts) for (size_t i = 0; i <= f->height; ++i) free(f->counts[i]);
    free(f->counts);
    free(f->next);
    free(f);
}

TcProofFamily *tc_proofs_open(const tc_call_report *r, size_t height, uint64_t *work) {
    size_t n = r->nevidence;
    if (!height || !n || !r->representative || !charge(work, n)) return NULL;
    TcProofFamily *f = calloc(1, sizeof *f);
    if (!f) return NULL;
    f->report = r;
    f->next = calloc(n, sizeof *f->next);
    if (!f->next || !reserve((void **)&f->counts, &f->capacity, 1, sizeof *f->counts)) goto fail;
    f->counts[0] = calloc(n, sizeof(size_t));
    if (!f->counts[0]) goto fail;
    for (size_t i = n; i; --i) {
        size_t rep = r->representative[i - 1];
        if (!rep || rep > i || r->representative[rep - 1] != rep) goto fail;
        if (rep < i) {
            f->next[i - 1] = f->next[rep - 1];
            f->next[rep - 1] = i;
        }
        const tc_call_evidence *p = &r->evidence[i - 1];
        if (!charge(work, p->nparents)) goto fail;
        for (size_t j = 0; j < p->nparents; ++j)
            if (!p->parents[j] || p->parents[j] >= i) goto fail;
    }
    for (;;) {
        if (!charge(work, n)) goto fail;
        size_t *prev = f->counts[f->height];
        size_t *current = calloc(n, sizeof(size_t));
        if (!current) goto fail;
        bool exact = true;
        for (size_t i = 0; i < n; ++i) {
            if (!charge(work, r->evidence[i].nparents)) { free(current); goto fail; }
            size_t *total = &current[r->representative[i] - 1];
            size_t k = ways(r, i + 1, prev);
            if (k >= SIZE_MAX - *total) { *total = SIZE_MAX; exact = false; }
            else *total += k;
        }
        /* Equal finite counts suffice because increasing the height
         * retains every earlier tree, including its citations. */
        f->complete = exact && !memcmp(current, prev, n * sizeof *current);
        if (f->complete || f->height == height) { free(current); return f; }
        if (!reserve((void **)&f->counts, &f->capacity, f->height + 2, sizeof *f->counts)) {
            free(current);
            goto fail;
        }
        f->counts[++f->height] = current;
    }
fail:
    tc_proofs_close(f);
    return NULL;
}

bool tc_proofs_complete(const TcProofFamily *f) { return f->complete; }

size_t tc_proofs_count(const TcProofFamily *f, size_t producer) {
    if (!f->height || !producer || producer > f->report->nevidence) return 0;
    return ways(f->report, producer, f->counts[f->height - 1]);
}

void tc_proof_slice_free(TcProofSlice *slice) {
    free(slice->nodes);
    free(slice->parents);
    *slice = (TcProofSlice){0};
}

typedef struct {
    size_t producer, index, offset;
} Selection;

/* Enumerate the requested tree from its root, a level at a time.
 * An equal choice at the same height is a shared node. Reverse the
 * numbering at the end so each node cites only earlier evidence. */
bool tc_proofs_select(const TcProofFamily *f, size_t producer, size_t index, uint64_t *work,
                      TcProofSlice *out) {
    if (index >= tc_proofs_count(f, producer)) return false;
    const tc_call_report *r = f->report;
    size_t depth = f->height, used = 1, allocated = 0, edges = 0, capacity = 0;
    Selection *nodes = NULL;
    size_t *parents = NULL;
    if (!reserve((void **)&nodes, &allocated, 1, sizeof *nodes)) return false;
    nodes[0] = (Selection){producer,index,0};
    for (size_t first = 0; first < used; --depth) {
        if (!depth) goto fail;
        size_t last = used;
        for (size_t i = first; i < last; ++i) {
            const tc_call_evidence *p = &r->evidence[nodes[i].producer - 1];
            if (!charge(work, 1) || !charge(work, p->nparents) || p->nparents > SIZE_MAX - edges ||
                !reserve((void **)&parents, &capacity, edges + p->nparents, sizeof *parents)) goto fail;
            nodes[i].offset = edges;
            size_t ordinal = nodes[i].index;
            for (size_t j = 0; j < p->nparents; ++j) {
                size_t id = r->representative[p->parents[j] - 1];
                size_t total = f->counts[depth - 1][id - 1];
                if (!total || depth < 2) goto fail;
                size_t choice = ordinal % total;
                ordinal /= total;
                while (id) {
                    if (!charge(work, 1) || !charge(work, r->evidence[id-1].nparents)) goto fail;
                    size_t multiplicity = ways(r, id, f->counts[depth - 2]);
                    if (choice < multiplicity) break;
                    choice -= multiplicity;
                    id = f->next[id - 1];
                }
                if (!id) goto fail;
                size_t k = last;
                for (; k < used; ++k) {
                    if (!charge(work, 1)) goto fail;
                    if (nodes[k].producer == id && nodes[k].index == choice) break;
                }
                if (k == used) {
                    if (!reserve((void **)&nodes, &allocated, used + 1, sizeof *nodes)) goto fail;
                    nodes[used++] = (Selection){id,choice,0};
                }
                parents[edges++] = k;
            }
        }
        first = last;
    }
    tc_call_evidence *proof = calloc(used, sizeof *proof);
    if (!proof) goto fail;
    for (size_t i = 0; i < edges; ++i) parents[i] = used - parents[i];
    for (size_t i = 0; i < used; ++i) {
        tc_call_evidence *p = &proof[used - 1 - i];
        *p = r->evidence[nodes[i].producer - 1];
        p->parents = p->nparents ? parents + nodes[i].offset : NULL;
    }
    free(nodes);
    *out = (TcProofSlice){proof,parents,used};
    return true;
fail:
    free(nodes);
    free(parents);
    return false;
}
