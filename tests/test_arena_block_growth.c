/*
 * An arena whose blocks grow with what it holds.
 *
 * Properties under test:
 *   - the first block has the requested size, and each later block claimed
 *     from the allocator is as large as all the blocks the arena holds, up
 *     to ARENA_BLOCK_SIZE, so what it holds stays within a constant factor
 *     of what it allocated;
 *   - an allocation larger than the current size gets a block of its own
 *     size;
 *   - an arena that gives back every block starts small again;
 *   - without growth an arena keeps its fixed block size: full-size blocks
 *     by default, or the capacity it was given;
 *   - growth to powers of two: each later block brings what the arena
 *     holds to the least power of two that leaves the block at least the
 *     least size, up to ARENA_BLOCK_SIZE, whatever the arena held first --
 *     a lent block of any size among it -- while growth by doubling after
 *     the same lent block holds amounts that are no powers of two; an
 *     allocation larger than that still gets a block of its own size, and
 *     the block after it brings the arena back to a power of two.
 */
#include "atom.h"
#include "answer_index.h"
#include "symbol.h"

#include <stdio.h>
#include <stdlib.h>

static int g_failures;
static int g_checks;

static void check(bool condition, const char *what) {
    g_checks++;
    if (!condition) {
        g_failures++;
        fprintf(stderr, "FAIL: %s\n", what);
    }
}

/* Block capacities from the oldest block to the newest. */
static size_t block_capacities(const Arena *a, size_t *out, size_t cap) {
    size_t len = 0u;
    for (const ArenaBlock *block = a->head; block; block = block->next)
        len++;
    size_t index = len;
    for (const ArenaBlock *block = a->head; block; block = block->next) {
        index--;
        if (index < cap)
            out[index] = block->capacity;
    }
    return len;
}

static void test_geometric_blocks(void) {
    Arena a;
    arena_init(&a);
    arena_set_block_growth(&a, 256u);
    (void)arena_alloc(&a, 16u);
    check(a.reserved_bytes == 256u, "the first block has the first size");
    size_t allocated = 16u;
    while (a.reserved_bytes < 4u * ARENA_BLOCK_SIZE) {
        (void)arena_alloc(&a, 64u);
        allocated += 64u;
    }
    size_t caps[64];
    size_t len = block_capacities(&a, caps, 64u);
    check(len < 64u && caps[0] == 256u, "the oldest block is the first one");
    size_t held = 0u;
    bool geometric = true;
    for (size_t index = 0u; index < len && index < 64u; index++) {
        size_t expected = index == 0u ? 256u
            : held < ARENA_BLOCK_SIZE ? (held > 256u ? held : 256u)
                                      : ARENA_BLOCK_SIZE;
        geometric = geometric && caps[index] == expected;
        held += caps[index];
    }
    check(geometric,
          "each later block is as large as the blocks before it, up to "
          "full size");
    check(held == a.reserved_bytes, "the blocks are all the arena holds");
    /* Each block is claimed only when the one before it is full but for less
     * than one allocation, and is at most as large as all before it. */
    check(a.reserved_bytes <= 2u * allocated + 256u + 64u * len,
          "the arena holds at most about twice what it allocated");
    arena_free(&a);
}

static void test_large_allocation(void) {
    Arena a;
    arena_init(&a);
    arena_set_block_growth(&a, 256u);
    (void)arena_alloc(&a, 10000u);
    check(a.reserved_bytes == 10000u,
          "an allocation larger than the next block gets a block of its size");
    (void)arena_alloc(&a, 8u);
    check(a.reserved_bytes == 20000u,
          "the block after it is as large as what the arena holds");
    arena_free(&a);
}

static void test_starts_small_again(void) {
    Arena a;
    arena_init(&a);
    arena_set_block_growth(&a, 256u);
    ArenaMark empty = arena_mark(&a);
    for (int round = 0; round < 3; round++) {
        for (int index = 0; index < 4000; index++)
            (void)arena_alloc(&a, 64u);
        check(a.reserved_bytes >= ARENA_BLOCK_SIZE,
              "a growing arena reaches full-size blocks");
        arena_reset(&a, empty);
        arena_release_spare(&a, 0u);
        check(a.reserved_bytes == 0u && a.block_count == 0u,
              "an arena that gives back every block holds nothing");
        (void)arena_alloc(&a, 16u);
        check(a.reserved_bytes == 256u,
              "its next block has the first size again");
        arena_reset(&a, empty);
    }
    arena_free(&a);
}

static void test_without_growth(void) {
    Arena full;
    arena_init(&full);
    (void)arena_alloc(&full, 16u);
    check(full.reserved_bytes == ARENA_BLOCK_SIZE,
          "by default a small allocation takes a full-size block");
    arena_free(&full);

    Arena fixed;
    arena_init(&fixed);
    arena_set_block_capacity(&fixed, 1024u);
    for (int index = 0; index < 1000; index++)
        (void)arena_alloc(&fixed, 64u);
    size_t caps[128];
    size_t len = block_capacities(&fixed, caps, 128u);
    bool all_fixed = len > 1u && len <= 128u;
    for (size_t index = 0u; all_fixed && index < len; index++)
        all_fixed = caps[index] == 1024u;
    check(all_fixed, "a fixed capacity keeps every block at that size");
    arena_free(&fixed);

    Arena off;
    arena_init(&off);
    arena_set_block_growth(&off, ARENA_BLOCK_SIZE);
    (void)arena_alloc(&off, 16u);
    check(off.reserved_bytes == ARENA_BLOCK_SIZE && !off.block_growth,
          "growth from a full-size first block is no growth");
    arena_free(&off);
}

/* Whether X is a power of two. */
static bool is_pow2(size_t x) {
    return x != 0u && (x & (x - 1u)) == 0u;
}

/* Allocate 64 bytes at a time until A holds at least LIMIT, and whether
   every block claimed after the first BLOCKS brought A to a power of two,
   no block below LEAST nor above full size. */
static bool grows_to_powers(Arena *a, size_t blocks, size_t least,
                            size_t limit) {
    bool powers = true;
    size_t seen = a->block_count;
    while (a->reserved_bytes < limit) {
        (void)arena_alloc(a, 64u);
        if (a->block_count != seen) {
            seen = a->block_count;
            if (seen > blocks)
                powers = powers && is_pow2(a->reserved_bytes) &&
                         a->head->capacity >= least &&
                         a->head->capacity <= ARENA_BLOCK_SIZE;
        }
    }
    return powers;
}

static void test_pow2_blocks(void) {
    Arena a;
    arena_init(&a);
    arena_set_block_growth_pow2(&a, 256u);
    (void)arena_alloc(&a, 16u);
    check(a.reserved_bytes == 256u && a.block_growth == ARENA_GROWTH_POW2,
          "growth to powers of two takes a first block of the least size");
    check(grows_to_powers(&a, 1u, 256u, ARENA_BLOCK_SIZE),
          "each later block brings the arena to a power of two");
    arena_free(&a);

    /* After a lent block of 704 bytes the blocks are 320, 1024, 2048, ...:
       the arena holds 1024, 2048, 4096, ... as blocks of powers of two
       would. */
    void *lent = malloc(728u);
    Arena b;
    arena_init(&b);
    arena_set_block_growth_pow2(&b, 256u);
    arena_lend_block(&b, lent, 728u);
    check(b.reserved_bytes == 704u, "the lent block holds 704 bytes");
    size_t caps[64];
    bool powers = grows_to_powers(&b, 1u, 256u, 8192u);
    size_t len = block_capacities(&b, caps, 64u);
    check(powers && len == 5u && caps[1] == 320u && caps[2] == 1024u &&
              caps[3] == 2048u && caps[4] == 4096u &&
              b.reserved_bytes == 8192u,
          "after a lent block the blocks bring the arena to powers of two");
    arena_free_lent(&b, lent);

    /* Doubling after the same lent block holds 1432, 2864, ...: no power
       of two. */
    Arena c;
    arena_init(&c);
    arena_set_block_growth(&c, 728u);
    arena_lend_block(&c, lent, 728u);
    bool any_power = false;
    size_t seen = c.block_count;
    while (c.reserved_bytes < 8192u) {
        (void)arena_alloc(&c, 64u);
        if (c.block_count != seen) {
            seen = c.block_count;
            any_power = any_power || is_pow2(c.reserved_bytes);
        }
    }
    check(!any_power,
          "doubling after a lent block of 704 bytes holds no power of two");
    arena_free_lent(&c, lent);
    free(lent);
}

static void test_pow2_least_and_large(void) {
    /* Just below a power of two, the next block still has the least
       size: 1000 bytes lent, then a block of 1048 to 2048, not of 24. */
    void *lent = malloc(1024u);
    Arena a;
    arena_init(&a);
    arena_set_block_growth_pow2(&a, 256u);
    arena_lend_block(&a, lent, 1024u);
    check(a.reserved_bytes == 1000u, "the lent block holds 1000 bytes");
    while (a.block_count == 1u)
        (void)arena_alloc(&a, 64u);
    check(a.head->capacity == 1048u && a.reserved_bytes == 2048u,
          "a block below the least size goes on to the next power of two");
    arena_free_lent(&a, lent);
    free(lent);

    Arena b;
    arena_init(&b);
    arena_set_block_growth_pow2(&b, 256u);
    (void)arena_alloc(&b, 10000u);
    check(b.reserved_bytes == 10000u,
          "an allocation larger than the next block gets a block of its size");
    (void)arena_alloc(&b, 8u);
    check(b.reserved_bytes == 16384u && b.head->capacity == 6384u,
          "the block after it brings the arena back to a power of two");
    while (b.reserved_bytes < 4u * ARENA_BLOCK_SIZE)
        (void)arena_alloc(&b, 64u);
    check(b.head->capacity == ARENA_BLOCK_SIZE &&
              b.reserved_bytes == 4u * ARENA_BLOCK_SIZE,
          "blocks stop at full size");
    arena_free(&b);
}

/* Every cell has an odd payload size so the traversal has to use
 * exactly the same padding as the allocator. */
typedef struct {
    unsigned char payload[13];
} OwnedCell;

typedef struct {
    size_t visited;
    size_t stop_at;
    bool seen[200];
} Inspect;

static bool visit(void *ctx, void *storage) {
    Inspect *v = ctx;
    OwnedCell *c = storage;
    unsigned i = c->payload[0];
    check(i < 200u && !v->seen[i], "each initialized cell is visited once");
    if (i < 200u) v->seen[i] = true;
    ++v->visited;
    return v->visited < v->stop_at;
}

static void test_cell_visitation(void) {
    Arena a;
    arena_init(&a);
    arena_set_block_growth(&a, 256u);
    Inspect v = {.stop_at = 200u};
    check(arena_visit_cells(&a, sizeof(OwnedCell), visit, &v) && !v.visited,
          "an initialized empty arena has no cells");
    ArenaMark keep = arena_mark(&a);
    for (unsigned i = 0u; i < 200u; ++i) {
        OwnedCell *cell = arena_try_alloc(&a, sizeof(*cell));
        check(cell && (uintptr_t)cell % CETTA_ARENA_ALIGNMENT == 0,
              "fallible allocation respects arena alignment");
        if (!cell) break;
        *cell = (OwnedCell){{(unsigned char)i}};
        if (i == 36u) keep = arena_mark(&a);
    }
    check(a.block_count > 1u && a.live_bytes == 200u * 16u,
          "one padded cell per allocation across several blocks");
    check(arena_visit_cells(&a, sizeof(OwnedCell), visit, &v) && v.visited == 200u,
          "the active blocks cover the allocation prefix");
    arena_reset(&a, keep);
    v = (Inspect){.stop_at = 200u};
    check(arena_visit_cells(&a, sizeof(OwnedCell), visit, &v) && v.visited == 37u,
          "rollback removes released and spare cells from the traversal");
    for (unsigned i = 0; i < 200u; ++i)
        check(v.seen[i] == (i < 37u), "the retained identities agree");
    v = (Inspect){.stop_at = 9u};
    check(arena_visit_cells(&a, sizeof(OwnedCell), visit, &v) && v.visited == 9u,
          "a visitor may stop early");
    v = (Inspect){.stop_at = 200u};
    check(!arena_visit_cells(&a, 0, visit, &v) &&
          !arena_visit_cells(&a, SIZE_MAX, visit, &v) && !v.visited,
          "invalid strides have no effects");
    /* Leave a partial cell in an older block and a full block above it. */
    (void)arena_alloc(&a, 1u);
    (void)arena_alloc(&a, 4096u);
    check(!arena_visit_cells(&a, sizeof(OwnedCell), visit, &v) && !v.visited,
          "a partial older block prevents even the first callback");
    arena_free(&a);
    check(!arena_visit_cells(&a, sizeof(OwnedCell), visit, &v) && !v.visited,
          "a released arena cannot be visited");
}

static void test_fallible_allocation(void) {
    Arena a;
    arena_init(&a);
    size_t bytes = 42u;
    check(!arena_allocation_size(SIZE_MAX, &bytes) && bytes == 42u &&
          !arena_allocation_size(8u, NULL), "invalid rounding requests are atomic");
    check(arena_allocation_size(SIZE_MAX - 7u, &bytes) && bytes == SIZE_MAX - 7u,
          "the last representable stride is allowed");
    check(!arena_try_alloc(&a, 0u) && !arena_try_calloc(&a, 0u, 3u) &&
          !arena_try_calloc(&a, 3u, 0u) && !a.head, "empty requests allocate nothing");
    for (size_t size = 1u; size <= 257u; ++size) {
        size_t before = a.live_bytes;
        check(arena_try_reserve(&a, size) && before == a.live_bytes,
              "reservation leaves the cursor fixed");
        void *first = a.head->data + a.head->used;
        void *next = arena_try_alloc(&a, size);
        check(next && next == first && a.live_bytes - before == ((size + 7u) / 8u) * 8u,
              "a reservation and a fallible allocation have the same size");
    }
    ArenaMark mark = arena_mark(&a);
    unsigned char *old = arena_try_alloc(&a, 37u);
    check(old != NULL, "dirty the region before reuse");
    if (old) memset(old, 0xac, 37u);
    arena_reset(&a, mark);
    unsigned char *fresh = arena_try_calloc(&a, 37u, 1u);
    check(fresh && old == fresh, "test the zeroing of a reused allocation");
    if (fresh) {
        for (size_t i = 0; i < 37u; ++i)
            check(fresh[i] == 0u, "array payload starts cleared");
        fresh[0] = 123u;
    }
    size_t used = a.live_bytes, capacity = a.reserved_bytes;
    check(!arena_try_alloc(&a, SIZE_MAX) &&
          !arena_try_calloc(&a, SIZE_MAX / 4u + 1u, 4u) &&
          !arena_try_calloc(&a, SIZE_MAX / 3u, 3u) &&
          a.live_bytes == used && a.reserved_bytes == capacity && fresh && fresh[0] == 123u,
          "product and alignment overflow preserve the old allocations");
    arena_free(&a);
    check(!arena_try_alloc(&a, 1u) && !arena_try_calloc(NULL, 1u, 1u),
          "fallible requests need an initialized owner");
}

static uint32_t collision(void *ctx, Atom *key) {
    (void)ctx;
    (void)key;
    return 3u;
}

static bool same_key(void *ctx, Atom *left, Atom *right) {
    (void)ctx;
    return left == right;
}

static void test_answer_growth(void) {
    Arena a;
    arena_init(&a);
    CettaAnswerIndex index = {0};
    Atom keys[65] = {0};
    for (size_t i = 0u; i < 8u; ++i) {
        CettaAnswerSlot *slot = cetta_answer_index_append(&a, &index, &keys[i], 3u, collision, NULL);
        check(slot && slot->position == i, "collision retains occurrence order");
        if (slot) slot->count += i;
    }
    CettaAnswerIndex before = index;
    check(!cetta_answer_index_append(NULL, &index, &keys[8], 3u, collision, NULL) &&
          index.slots == before.slots && index.capacity == before.capacity &&
          index.positions == 8u && index.keys == 8u,
          "failed growth leaves the entire answer index available");
    for (size_t i = 8u; i < 65u; ++i)
        check(cetta_answer_index_append(&a, &index, &keys[i], 3u, collision, NULL) != NULL,
              "growth resumes from the preserved table");
    for (size_t i = 0u; i < 65u; ++i) {
        CettaAnswerSlot *slot = cetta_answer_index_find(&index, &keys[i], 3u, same_key, NULL);
        check(slot && slot->position == i && slot->count == (i < 8u ? 1u + i : 1u),
              "rehashing preserves both position and multiplicity");
        CettaAnswerSlot *held = cetta_answer_index_find(&before, &keys[i], 3u, same_key, NULL);
        check(i < 8u ? held && held->position == i && held->count == 1u + i : held == NULL,
              "an earlier reader still sees its own table");
    }
    arena_free(&a);
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    test_cell_visitation();
    test_fallible_allocation();
    test_answer_growth();
    test_geometric_blocks();
    test_large_allocation();
    test_starts_small_again();
    test_without_growth();
    test_pow2_blocks();
    test_pow2_least_and_large();
    g_symbols = NULL;
    symbol_table_free(&symbols);
    if (g_failures) {
        fprintf(stderr, "%d of %d checks failed\n", g_failures, g_checks);
        return 1;
    }
    printf("PASS: arena blocks grow with what the arena holds (%d checks)\n",
           g_checks);
    return 0;
}
