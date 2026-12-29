#include "term_blocks.h"
#include "answer_storage.h"

#include <assert.h>

static bool cell(const Atom *a, CettaTermConstructors c) {
    return a->kind == ATOM_EXPR && a->expr.len == 3 &&
           a->expr.elems[0]->kind == ATOM_SYMBOL && atom_symbol_current_id(a->expr.elems[0]) == c.cell;
}

/* Only detached lists pay for a separate arena handle. The shared
 * descriptor is the first member, so an ordinary list of a few cells
 * keeps the same inline representation. */
typedef struct {
    CettaTermBlocks value;
    CettaAnswerStorage *owner;
} PinnedBlocks;

static CettaAnswerStorage *block_owner(const CettaTermBlocks *blocks) {
    assert(blocks->pinned);
    return ((const PinnedBlocks *)blocks)->owner;
}

static CettaTermBlocks *begin_blocks(void) {
    CettaAnswerStorageAccount *account = NULL;
    CettaAnswerStorage *owner = cetta_answer_storage_new(&account);
    cetta_answer_storage_account_release(account);
    if (!owner)
        return NULL;
    PinnedBlocks *blocks = arena_try_alloc(&owner->arena, sizeof(*blocks));
    if (!blocks) {
        cetta_answer_storage_release(owner);
        return NULL;
    }
    blocks->value = (CettaTermBlocks){.arena_id = owner->arena.identity, .pinned = true};
    blocks->owner = owner;
    return &blocks->value;
}

static void drop_blocks(CettaTermBlocks *blocks) {
    cetta_answer_storage_release(block_owner(blocks));
}

static const CettaTermBlocks *retain_blocks(Arena *pool, const CettaTermBlocks *blocks) {
    CettaAnswerStorage *owner = block_owner(blocks);
    size_t bytes = arena_accounted_live_bytes(&owner->arena);
    if (owner->shares == SIZE_MAX ||
        __builtin_add_overflow(bytes, sizeof(*owner) + sizeof(*owner->account), &bytes) ||
        !arena_retain_owner_sized(pool, owner, cetta_answer_storage_retain,
                                  cetta_answer_storage_release, bytes))
        return NULL;
    return blocks;
}

/* Once the receiver has its own hold, the builder has no further
 * authority over the cells. A refused hold also consumes the builder. */
static const CettaTermBlocks *publish_blocks(Arena *pool, CettaTermBlocks *blocks) {
    const CettaTermBlocks *held = retain_blocks(pool, blocks);
    drop_blocks(blocks);
    return held;
}

static bool fill_blocks(CettaTermBlocks *blocks, Arena *pool, CettaTermConstructors c,
                        const Atom *input) {
    CettaMamBlockBuilder builder = {0};
    uint64_t word;
    for (const Atom *p = input; cell(p, c); p = p->expr.elems[2]) {
        if (!cetta_term_block_word(p->expr.elems[1], &word) ||
            !cetta_mam_block_append(&builder, cetta_term_block_alloc, pool, word))
            return false;
    }
    blocks->length = builder.length;
    blocks->first = cetta_mam_block_finish(&builder, (CettaMamPlace){0});
    return true;
}

static bool build_blocks(CettaTermBlocks *blocks, CettaTermConstructors c, const Atom *input) {
    return fill_blocks(blocks, &block_owner(blocks)->arena, c, input);
}

static const CettaTermBlocks *save_blocks(Arena *pool, CettaTermConstructors c, const Atom *input) {
    CettaTermBlocks *blocks = begin_blocks();
    if (!blocks)
        return NULL;
    if (!build_blocks(blocks, c, input)) {
        drop_blocks(blocks);
        return NULL;
    }
    return publish_blocks(pool, blocks);
}

bool cetta_term_blocks_store(Arena *pool, CettaTermConstructors c, const Atom *input,
                             const CettaTermBlocks **out) {
    *out = NULL;
    if (!input || !c.cell || !c.nil || !cell(input, c) || !cell(input->expr.elems[2], c) ||
        atom_has_vars(input) || atom_structural_has_rational(input) ||
        (input->structural_facts & ATOM_STRUCTURAL_HAS_HE_EVALUATED))
        return true;
    /* Check every leaf before allocating. A non-list tail, a loan or a
     * variable cannot change a partly built representation into a value. */
    const Atom *at = input;
    uint64_t word;
    size_t length = 0;
    while (cell(at, c)) {
        if (!cetta_term_block_word(at->expr.elems[1], &word))
            return true;
        ++length;
        at = at->expr.elems[2];
    }
    if (!cetta_term_is_nil(at, c))
        return true;
    /* A full block amortizes the storage account and one arena hold.
     * Shorter sequences live directly in the receiving arena. */
    if (length >= CETTA_MAM_BLOCK_WORDS) {
        *out = save_blocks(pool, c, input);
        return *out != NULL;
    }
    ArenaMark mark = arena_mark(pool);
    CettaTermBlocks *value = arena_try_alloc(pool, sizeof(*value));
    if (value) {
        *value = (CettaTermBlocks){.arena_id = pool->identity};
        if (fill_blocks(value, pool, c, input)) {
            *out = value;
            return true;
        }
    }
    arena_reset(pool, mark);
    return false;
}

/* Rebuild only the visible slices. The old owner remains the authority
 * until every reachable block has been copied and the new root installed. */
const CettaTermBlocks *cetta_term_blocks_copy(Arena *pool, const CettaTermBlocks *from) {
    if (from->arena_id == pool->identity)
        return from;
    if (from->pinned)
        return retain_blocks(pool, from);
    ArenaMark mark = arena_mark(pool);
    CettaMamPlace first = {0}, *next = &first;
    for (CettaMamPlace p = from->first; p.context; p = cetta_mam_block_tail(p)) {
        if (!cetta_mam_block_prepend(cetta_term_block_alloc, pool, cetta_mam_block_words(p),
                                     cetta_mam_block_count(p), (CettaMamPlace){0}, next))
            goto refused;
        CettaMamBlock *block = (CettaMamBlock *)(uintptr_t)next->context;
        next = &block->tail;
    }
    CettaTermBlocks *result = arena_try_alloc(pool, sizeof(*result));
    if (result) {
        *result = (CettaTermBlocks){.first = first, .length = from->length,
                                   .arena_id = pool->identity};
        return result;
    }
refused:
    arena_reset(pool, mark);
    return NULL;
}

Atom *cetta_term_blocks_fold(Arena *scratch, CettaMamPlace first, Atom *tail,
                             CettaTermBlockStep step, void *context) {
    size_t count = 0;
    for (CettaMamPlace p = first; p.context; p = cetta_mam_block_tail(p))
        ++count;
    if (count > SIZE_MAX / sizeof(CettaMamPlace))
        return NULL;
    ArenaMark before = arena_mark(scratch);
    CettaMamPlace local[8], *positions = count <= 8 ? local :
        arena_try_alloc(scratch, count * sizeof(*positions));
    if (!positions)
        return NULL;
    size_t n = 0;
    for (CettaMamPlace p = first; p.context; p = cetta_mam_block_tail(p))
        positions[n++] = p;
    while (n && tail)
        tail = step(context, positions[--n], tail);
    if (positions != local)
        arena_reset(scratch, before);
    return tail;
}

typedef struct {
    Arena *pool;
    Atom *dot;
    Atom **integers;
} ListContext;

/* During one delivery, equal plain integers can share a leaf. The low
 * byte only suggests a leaf. Check its full signed value before reuse.
 * The cells containing the leaves are always built independently. */
static Atom *prepend(void *context, CettaMamPlace at, Atom *tail) {
    const ListContext *c = context;
    const uint64_t *words = cetta_mam_block_words(at);
    for (size_t i = cetta_mam_block_count(at); i && tail;) {
        uint64_t word = words[--i];
        Atom *value;
        if (c->integers && ppn_word_is_int(word)) {
            int64_t number = ppn_word_int(word);
            Atom **slot = &c->integers[(uint8_t)number];
            if (!*slot || (*slot)->ground.ival != number)
                *slot = atom_int(c->pool, number);
            value = *slot;
        } else
            value = cetta_term_block_atom(c->pool, word);
        tail = value ? atom_expr3(c->pool, c->dot, value, tail) : NULL;
    }
    return tail;
}

Atom *cetta_term_blocks_list(Arena *pool, Arena *scratch, CettaTermConstructors c,
                              CettaMamPlace first, Atom *tail) {
    if (!c.cell || !c.nil || pool == scratch)
        return NULL;
    if (!tail)
        tail = cetta_term_nil(pool, c);
    if (!tail || !first.context)
        return tail;
    ListContext context = {.pool = pool, .dot = atom_symbol_canonical(c.cell)};
    Atom *integers[UINT8_MAX + 1u];
    if (cetta_mam_block_tail(first).context) {
        memset(integers, 0, sizeof(integers));
        context.integers = integers;
    }
    return context.dot ? cetta_term_blocks_fold(scratch, first, tail, prepend, &context) : NULL;
}
