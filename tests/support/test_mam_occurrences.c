/* Compare every surviving view with an independent, eager entry list.
 * Values repeat. Each removal and every check uses occurrence identity. */
#include "native/mam/cetta_mam_occurrences.h"

#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <string.h>

enum { CUTS = 13, MAX_LIVE = 127 };
typedef struct {
    CettaMamReadCut cut;
    CettaMamOccurrence expected[MAX_LIVE];
    size_t count;
    bool open;
} Read;

static uint32_t random_state = 67u;
static uint32_t draw(void) {
    random_state = random_state * 1664525u + 1013904223u;
    return random_state;
}

static void check(const CettaMamChain *q, const Read *r) {
    size_t n = 0;
    for (uint32_t i = r->cut.first; i; i = cetta_mam_chain_next(q, &r->cut, i)) {
        assert(n < r->count);
        assert(q->link[i].id == r->expected[n++]);
        assert(q->link[i].position == q->link[i].id % 7);
    }
    assert(n == r->count);
}

static void retired(void *raw, uint32_t row) {
    const CettaMamChain *q = raw;
    assert(q->link[row].id && q->link[row].death);
    assert(!q->oldest || q->link[row].death <= q->oldest->time);
}

static void interleavings(void) {
    Read readers[CUTS] = {0};
    CettaMamChain q = {0};
    uint32_t live[MAX_LIVE];
    size_t count = 0;
    CettaMamOccurrence next = UINT32_MAX;
    for (unsigned step = 0; step < 50000; ++step) {
        uint32_t k = draw() % CUTS;
        Read *r = readers + k;
        switch ((draw() >> 8) % 4) {
        case 0:
            if (r->open) {
                check(&q, r);
                cetta_mam_chain_close(&q, &r->cut, retired, &q);
                r->open = false;
            } else {
                cetta_mam_chain_open(&q, &r->cut);
                r->open = true;
                r->count = count;
                for (size_t j = 0; j < count; ++j)
                    r->expected[j] = q.link[live[j]].id;
                check(&q, r);
            }
            break;
        case 1:
            if (r->open)
                check(&q, r);
            break;
        case 2:
            if (count < MAX_LIVE) {
                assert(cetta_mam_chain_reserve(&q));
                ++next;
                live[count++] = cetta_mam_chain_append(&q, next, next % 7);
            }
            break;
        case 3:
            if (count) {
                size_t at = draw() % count;
                assert(cetta_mam_chain_can_remove(&q));
                cetta_mam_chain_remove(&q, live[at]);
                --count;
                memmove(live + at, live + at + 1, (count - at) * sizeof(*live));
            }
            break;
        }
        assert(q.first_live == (count ? live[0] : 0));
        assert(q.last_live == (count ? live[count - 1] : 0));
    }
    for (size_t j = 0; j < CUTS; ++j) {
        if (!readers[j].open) continue;
        check(&q, &readers[j]);
        cetta_mam_chain_close(&q, &readers[j].cut, retired, &q);
    }
    assert(!q.oldest && !q.newest && !q.pending && !q.tail);
    size_t i = 0;
    for (uint32_t p = q.first; p; p = q.link[p].next)
        assert(i < count && p == live[i++]);
    assert(i == count);
    cetta_mam_chain_free(&q);
}

static void long_prefix(void) {
    CettaMamChain q = {0};
    CettaMamReadCut all, fresh;
    const unsigned size = 100000;
    for (unsigned i = 1; i <= size; ++i) {
        assert(cetta_mam_chain_reserve(&q));
        cetta_mam_chain_append(&q, i, i);
    }
    cetta_mam_chain_open(&q, &all);
    uint32_t row = all.first;
    for (unsigned i = 1; i <= size; ++i) {
        cetta_mam_chain_open(&q, &fresh);
        assert(fresh.first == row && q.link[row].id == i);
        cetta_mam_chain_remove(&q, row);
        assert(fresh.first == row);
        row = cetta_mam_chain_next(&q, &all, row);
        cetta_mam_chain_close(&q, &fresh, NULL, NULL);
    }
    assert(!row && q.first && !q.first_live);
    cetta_mam_chain_open(&q, &fresh);
    assert(!fresh.first && !fresh.last);
    cetta_mam_chain_close(&q, &all, retired, &q);
    assert(!q.first);
    assert(cetta_mam_chain_reserve(&q));
    row = cetta_mam_chain_append(&q, size + 1, 1);
    assert(q.used == size && q.link[row].id == size + 1);
    q.time = UINT64_MAX;
    assert(!cetta_mam_chain_can_remove(&q));
    cetta_mam_chain_close(&q, &fresh, retired, &q);
    assert(cetta_mam_chain_can_remove(&q));
    cetta_mam_chain_free(&q);
}

static void free_bucket(void *raw, uint32_t row) {
    cetta_mam_projection_unlink(raw, row);
}

/* Indexing by one column is an over-approximation. Recheck the
 * key even when every key collides, before and after recycling. */
static void projection(void) {
    enum { ROWS = 8192 };
    CettaMamChain q = {0};
    CettaMamProjection p = {0};
    assert(cetta_mam_projection_init(&p, 16));
    uint32_t old[ROWS];
    for (unsigned j = 0; j < ROWS; ++j) {
        assert(cetta_mam_chain_reserve(&q));
        assert(cetta_mam_projection_reserve(&p, q.capacity));
        old[j] = cetta_mam_chain_append(&q, 1 + j, j % 19);
        cetta_mam_projection_append(&p, old[j], j % 19);
    }
    CettaMamReadCut before, after;
    uint32_t bucket = cetta_mam_bucket(&p, 5);
    CettaMamPosting *b = p.buckets + bucket;
    cetta_mam_chain_open(&q, &before);
    before.first = b->first_live;
    before.last = b->last_live;
    for (unsigned j = 0; j < ROWS; ++j) {
        if (j % 19 != 5) continue;
        cetta_mam_projection_retire(&p, &q, old[j]);
        cetta_mam_chain_remove(&q, old[j]);
    }
    assert(cetta_mam_chain_reserve(&q));
    assert(cetta_mam_projection_reserve(&p, q.capacity));
    uint32_t newer = cetta_mam_chain_append(&q, ROWS + 1, 5);
    cetta_mam_projection_append(&p, newer, 5);
    cetta_mam_chain_open(&q, &after);
    after.first = b->first_live;
    after.last = b->last_live;
    unsigned expected = 5;
    for (uint32_t n = before.first; n; n = cetta_mam_projection_next(&p, &q, &before, n)) {
        if (q.link[n].position != 5) continue;
        assert(q.link[n].id == 1 + expected);
        expected += 19;
    }
    assert(expected >= ROWS);
    cetta_mam_chain_close(&q, &before, free_bucket, &p);
    /* Reuse a physical slot after the second reader's cut. */
    assert(cetta_mam_chain_reserve(&q));
    uint32_t late = cetta_mam_chain_append(&q, ROWS + 2, 5);
    cetta_mam_projection_append(&p, late, 5);
    unsigned found = 0;
    for (uint32_t n = after.first; n; n = cetta_mam_projection_next(&p, &q, &after, n)) {
        if (q.link[n].position != 5) continue;
        assert(n == newer);
        ++found;
    }
    assert(found == 1);
    cetta_mam_chain_close(&q, &after, free_bucket, &p);
    cetta_mam_projection_free(&p);
    cetta_mam_chain_free(&q);
}

static void implicit_prefix(void) {
    CettaMamChain q = {0};
    CettaMamReadCut old, gap, current;
    for (uint32_t i = 0; i < 8192; ++i) {
        assert(cetta_mam_chain_reserve_next(&q, 71u + i));
        assert(cetta_mam_chain_append(&q, 71u + i, i) == i + 1);
    }
    assert(!q.link && !q.numbers);
    cetta_mam_chain_open(&q, &old);
    /* Another producer can interleave and leave a hole in the IDs. */
    assert(cetta_mam_chain_reserve_next(&q, 1000000));
    assert(cetta_mam_chain_append(&q, 1000000, 8192) == 8193);
    assert(!q.link && q.numbers);
    cetta_mam_chain_open(&q, &gap);
    assert(!cetta_mam_chain_next(&q, &old, old.last));
    assert(cetta_mam_chain_next(&q, &gap, old.last) == gap.last);
    assert(cetta_mam_chain_prepare_edit(&q) && q.link && !q.numbers);
    cetta_mam_chain_remove(&q, 3);
    cetta_mam_chain_remove(&q, 8192);
    cetta_mam_chain_open(&q, &current);
    for (uint32_t r = old.first; r; r = cetta_mam_chain_next(&q, &old, r)) {
        assert(cetta_mam_chain_id(&q, r) == 70u + r);
        assert(q.link[r].position == r - 1);
    }
    assert(cetta_mam_chain_next(&q, &current, 2) == 4);
    assert(cetta_mam_chain_next(&q, &current, 8191) == 8193);
    assert(cetta_mam_chain_id(&q, 8193) == 1000000);
    cetta_mam_chain_close(&q, &old, retired, &q);
    assert(cetta_mam_chain_next(&q, &gap, 2) == 3);
    cetta_mam_chain_close(&q, &gap, retired, &q);
    assert(q.free == 8192);
    assert(cetta_mam_chain_reserve_next(&q, 1000001));
    assert(cetta_mam_chain_append(&q, 1000001, 5) == 8192);
    assert(cetta_mam_chain_next(&q, &current, 8193) == 0);
    cetta_mam_chain_close(&q, &current, retired, &q);
    cetta_mam_chain_free(&q);
}

static void sparse_ranks(void) {
    uint64_t erased[16];
    for (unsigned mask = 0; mask < (1u << 16); ++mask) {
        unsigned n = 0, k = 0;
        for (unsigned row = 0; row < 16; ++row)
            if (mask & (1u << row)) erased[n++] = row;
        CettaMamHoles holes = {erased, n};
        for (unsigned row = 0; row < 16; ++row) {
            assert(cetta_mam_holes_before(holes, row) == row - k);
            if (!(mask & (1u << row)))
                assert(cetta_mam_holes_select(holes, k++) == row);
        }
    }
    erased[0] = UINT64_MAX - 4;
    erased[1] = UINT64_MAX - 3;
    CettaMamHoles end = {erased, 2};
    assert(cetta_mam_holes_select(end, UINT64_MAX - 3) == UINT64_MAX - 1);
}

int main(void) {
    sparse_ranks();
    implicit_prefix();
    projection();
    interleavings();
    long_prefix();
    puts("PASS: ordered entry views, duplicate values, retirement and slot reuse");
    return 0;
}
