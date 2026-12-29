#include "term_blocks.h"

/* Each record contains a length and its operand words. Children
 * precede parents, so expression offsets refer only to complete
 * records. The last word of the block is the root. */
enum { WORDS = CETTA_MAM_BLOCK_WORDS, RECORDS = (WORDS - 1) / 2 };

typedef struct {
    const Atom *node;
    unsigned slot, first, next;
} Pending;

CettaBlockResult cetta_term_block_save(Arena *pool, const Atom *value, CettaMamPlace *chain) {
    if (!value || value->kind != ATOM_EXPR || atom_has_vars(value) ||
        atom_structural_has_rational(value) ||
        (value->structural_facts & ATOM_STRUCTURAL_HAS_HE_EVALUATED))
        return CETTA_BLOCK_DECLINED;
    uint64_t words[WORDS], args[WORDS], positions[WORDS];
    PpnHeap heap = {.words = words, .cap = WORDS - 1};
    /* Each expression costs at least two words. Bound the depth and
     * the number of proposed offsets before visiting the children. */
    const Atom *seen[WORDS] = {0};
    Pending path[RECORDS];
    unsigned depth = 0, used = 0;
    uint64_t word;
    for (const Atom *a = value;;) {
        if (!a)
            return CETTA_BLOCK_DECLINED;
        if (a->kind != ATOM_EXPR) {
            if (!cetta_term_block_word(a, &word))
                return CETTA_BLOCK_DECLINED;
        } else {
            if (!a->expr.len || (a->flags & (ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                                               ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE)))
                return CETTA_BLOCK_DECLINED;
            unsigned slot = ((uintptr_t)a >> 3) % WORDS;
            while (seen[slot] && seen[slot] != a)
                slot = (slot + 1u) % WORDS;
            if (!seen[slot]) {
                if (depth == RECORDS || heap.len + used + depth + 1u > heap.cap ||
                    a->expr.len > heap.cap - heap.len - used - depth - 1u)
                    return CETTA_BLOCK_DECLINED;
                seen[slot] = a;
                positions[slot] = 0;
                path[depth++] = (Pending){a, slot, used, 0};
                used += (unsigned)a->expr.len;
                a = a->expr.elems[0];
                continue;
            }
            word = positions[slot];
            if (!word) /* a back edge */
                return CETTA_BLOCK_DECLINED;
        }
        while (depth) {
            Pending *at = &path[depth - 1];
            args[at->first + at->next++] = word;
            if (at->next < at->node->expr.len) {
                a = at->node->expr.elems[at->next];
                break;
            }
            /* The reservation above includes all pending records.
             * The shared writer therefore never grows this local heap. */
            if (!ppn_heap_expression(&heap, at->next, args + at->first, &word))
                return CETTA_BLOCK_REFUSED;
            positions[at->slot] = word;
            used = at->first;
            --depth;
        }
        if (!depth)
            break;
    }
    words[heap.len] = word;
    return cetta_mam_block_prepend(cetta_term_block_alloc, pool, words, heap.len + 1,
                                    *chain, chain) ? CETTA_BLOCK_SAVED : CETTA_BLOCK_REFUSED;
}

Atom *cetta_term_block_restore(Arena *pool, CettaMamPlace place) {
    const uint64_t *words = cetta_mam_block_words(place);
    uint32_t count = cetta_mam_block_count(place);
    if (!words || count < 3 || count > WORDS)
        return NULL;
    Atom *images[WORDS] = {0}, *parts[WORDS];
    size_t end = count - 1, start = 0;
    while (start < end) {
        uint64_t width = words[start];
        if (!width || width > end - start - 1)
            return NULL;
        for (size_t i = 0; i < width; ++i) {
            uint64_t word = words[start + i + 1];
            if (ppn_word_is_expression(word)) {
                if (word / 8u >= start)
                    return NULL;
                parts[i] = images[word / 8u];
            } else
                parts[i] = cetta_term_block_atom(pool, word);
            if (!parts[i])
                return NULL;
        }
        images[start] = atom_expr(pool, parts, width);
        if (!images[start])
            return NULL;
        start += width + 1u;
    }
    uint64_t root = words[end];
    return ppn_word_is_expression(root) && root / 8u < end ? images[root / 8u] : NULL;
}
