/* Every key in the collision test has the same full hash. Moving a row
 * or discarding a superseded copy must still preserve the other keys. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

static int fail_alloc;
static void *allocate(size_t count, size_t width) {
    return fail_alloc ? NULL : calloc(count, width);
}
#define calloc allocate
#include "../native/mam/cetta_mam_byte_names.h"
#include "../native/mam/cetta_mam_postings.h"
#undef calloc

#define REQUIRE(p) do { if (!(p)) { fprintf(stderr, "row test %d: %s\n", __LINE__, #p); return 1; } } while (0)

static CettaMamRowKey collision(uint32_t f) {
    uint64_t value = UINT64_C(0x9e3779b97f4a7c15) * f;
    return (CettaMamRowKey){f, (uint32_t)(value >> 32), (uint32_t)value};
}

static CettaMamRowKey key(const void *p, uint32_t id) {
    const CettaMamRowKey *rows = p;
    return rows[id];
}

static bool reserve(void) { return true; }

static int colliding(void) {
    CettaMamRowIndex t = {0};
    CettaMamRowKey items[65];
    CettaMamRowView view = {items,key};
    for (uint32_t i = 1; i <= 30; ++i) {
        items[i] = collision(i - 1);
        REQUIRE(!cetta_mam_row_hash(items[i]));
        REQUIRE(cetta_mam_row_put(&t, view, items[i], i, NULL));
    }
    REQUIRE(t.used == 30 && t.count == 4 && t.overflows == 2);
    REQUIRE(!cetta_mam_row_put(&t, view, items[1], 0, NULL));
    REQUIRE(!cetta_mam_row_rebuild(&t, view, 3));
    REQUIRE(!cetta_mam_row_rebuild(&t, view, 2));
    REQUIRE(!cetta_mam_row_rebuild(&t, view, SIZE_MAX / 2 + 1));
    fail_alloc = 1;
    REQUIRE(!cetta_mam_row_rebuild(&t, view, 8));
    for (uint32_t i = 31; i <= 36; ++i) {
        items[i] = collision(i - 1);
        REQUIRE(cetta_mam_row_put(&t, view, items[i], i, NULL));
    }
    items[37] = collision(36);
    REQUIRE(!cetta_mam_row_put(&t, view, items[37], 37, NULL));
    REQUIRE(!cetta_mam_row_get(&t, view, items[37]));
    REQUIRE(cetta_mam_row_put(&t, view, items[37], 37, reserve));
    REQUIRE(t.used == 37 && t.count == 4 && t.overflows == 3);
    for (uint32_t i = 1; i <= 37; ++i) REQUIRE(cetta_mam_row_get(&t, view, items[i]) == i);
    fail_alloc = 0;
    for (uint32_t i = 1; i <= 10; ++i) REQUIRE(cetta_mam_row_move(&t, items[i], i, 0));
    REQUIRE(t.buckets[0].count == 0);
    items[2] = items[33];
    REQUIRE(cetta_mam_row_put(&t, view, items[2], 2, NULL));
    REQUIRE(!cetta_mam_row_move(&t, items[33], 33, 0));
    REQUIRE(cetta_mam_row_get(&t, view, items[33]) == 2);
    items[1] = items[34];
    REQUIRE(cetta_mam_row_move(&t, items[34], 34, 1));
    REQUIRE(cetta_mam_row_rebuild(&t, view, 8));
    for (uint32_t i = 1; i <= 37; ++i) {
        uint32_t expected = i <= 10 ? 0 : i == 33 ? 2 : i == 34 ? 1 : i;
        REQUIRE(cetta_mam_row_get(&t, view, collision(i - 1)) == expected);
    }
    REQUIRE(t.used == 27);
    CettaMamBucket10 *kept = t.buckets;
    fail_alloc = 1;
    cetta_mam_row_clear(&t);
    cetta_mam_row_clear(&t);
    REQUIRE(!t.used && !t.deletes && !t.overflows && t.count == 8 && t.buckets == kept);
    for (uint32_t i = 1; i <= 37; ++i) {
        REQUIRE(!cetta_mam_row_get(&t, view, collision(i - 1)));
        items[i] = (CettaMamRowKey){0, i, 19};
        REQUIRE(cetta_mam_row_insert(&t, view, items[i], i, NULL));
    }
    for (uint32_t i = 1; i <= 37; ++i) REQUIRE(cetta_mam_row_get(&t, view, items[i]) == i);
    fail_alloc = 0;
    cetta_mam_row_release(&t);
    REQUIRE(!cetta_mam_row_get(&t, view, collision(10)));
    return 0;
}

static uint32_t word = 123456789u;
static uint32_t random_word(void) {
    word ^= word << 13;
    word ^= word >> 17;
    word ^= word << 5;
    return word;
}

/* Model changes between stack and queue owners and repeated movement of
 * both backing arrays. The directory itself contains no key bytes. */
enum { N = 8192, TRIES = 200000 };
static CettaMamRowKey for_slot(uint32_t i) {
    return (CettaMamRowKey){i >> 7, (i >> 3) & 15, i & 7};
}

static int moving(void) {
    uint32_t expected[N] = {0};
    CettaMamRowIndex t = {0};
    CettaMamRowKey *items = calloc(2*N+1, sizeof(*items));
    REQUIRE(items);
    CettaMamRowView view = {items,key};
    for (uint32_t turn = 0; turn < TRIES; ++turn) {
        uint32_t i = random_word() % N, was = expected[i];
        CettaMamRowKey k = for_slot(i);
        REQUIRE(cetta_mam_row_get(&t, view, k) == was);
        uint32_t now = !was || was > N ? i+1 : i+1+N;
        items[now] = k;
        switch (random_word() % 5) {
        case 0:
            REQUIRE(cetta_mam_row_move(&t, k, was, 0) == (was != 0));
            expected[i] = 0;
            break;
        case 1:
            if (was) {
                REQUIRE(cetta_mam_row_move(&t, k, was, now));
                expected[i] = now;
            }
            break;
        default:
            REQUIRE(cetta_mam_row_put(&t, view, k, now, NULL));
            expected[i] = now;
            break;
        }
        if (was && expected[i] != was) items[was] = (CettaMamRowKey){0};
        if (!(turn % 997)) {
            CettaMamRowKey *other = malloc((2*N+1)*sizeof(*other));
            REQUIRE(other);
            memcpy(other, items, (2*N+1)*sizeof(*other));
            free(items);
            items = other;
            view.store = items;
            for (uint32_t j = 0; j < N; ++j)
                REQUIRE(cetta_mam_row_get(&t, view, for_slot(j)) == expected[j]);
        }
    }
    size_t count = 0;
    for (uint32_t i = 0; i < N; ++i) {
        REQUIRE(cetta_mam_row_get(&t, view, for_slot(i)) == expected[i]);
        count += expected[i] != 0;
    }
    REQUIRE(t.used == count);
    cetta_mam_row_release(&t);
    free(items);
    return 0;
}

/* Every row can be outside, a shared read, or private to one of three
 * groups. Copy the cursor independently partway through every input. */
static int grouped(void) {
    CettaMamPostings p = {0};
    size_t owners[7];
    bool shared[7];
    size_t cases = 0;
    for (size_t n = 0, words = 1; n <= 7; ++n, words *= 5) {
        for (size_t code = 0; code < words; ++code) {
            ++cases;
            size_t word = code;
            for (size_t i = 0; i < n; ++i) {
                size_t role = word % 5;
                owners[i] = role < 3 ? role : SIZE_MAX;
                shared[i] = role == 3;
                word /= 5;
            }
            REQUIRE(cetta_mam_postings_build(&p, 3, owners, shared, n));
            for (size_t group = 0; group < 3; ++group) {
                CettaMamPostingCursor a = cetta_mam_postings_open(&p, group);
                CettaMamPostingCursor b = a;
                for (size_t i = 0; i < n; ++i) {
                    if (i == n/2) b = a;
                    if (owners[i] != group && !shared[i]) continue;
                    REQUIRE(cetta_mam_postings_next(&a) == i);
                    if (i >= n/2) REQUIRE(cetta_mam_postings_next(&b) == i);
                }
                REQUIRE(cetta_mam_postings_next(&a) == SIZE_MAX);
                REQUIRE(cetta_mam_postings_next(&b) == SIZE_MAX);
                REQUIRE(cetta_mam_postings_next(&a) == SIZE_MAX);
            }
            CettaMamPostingCursor absent = cetta_mam_postings_open(&p, 3);
            REQUIRE(cetta_mam_postings_next(&absent) == SIZE_MAX);
        }
    }
    REQUIRE(cases == 97656);
    owners[0] = 0;
    REQUIRE(cetta_mam_postings_build(&p, 1, owners, NULL, 1));
    fail_alloc = 1;
    REQUIRE(!cetta_mam_postings_build(&p, 2, owners, NULL, 1));
    fail_alloc = 0;
    shared[0] = true;
    REQUIRE(!cetta_mam_postings_build(&p, 1, owners, shared, 1));
    owners[0] = 1;
    REQUIRE(!cetta_mam_postings_build(&p, 1, owners, NULL, 1));
    REQUIRE(!cetta_mam_postings_build(&p, SIZE_MAX, NULL, NULL, 0));
    REQUIRE(!cetta_mam_postings_build(&p, 0, NULL, NULL, 1));
    CettaMamPostingCursor kept = cetta_mam_postings_open(&p, 0);
    REQUIRE(cetta_mam_postings_next(&kept) == 0);
    REQUIRE(cetta_mam_postings_next(&kept) == SIZE_MAX);
    cetta_mam_postings_free(&p);
    puts("PASS: ordered group projection and shared reads on 97656 source assignments");
    return 0;
}

static int byte_names(void) {
    CettaMamByteNames names = {0};
    fail_alloc = 1;
    REQUIRE(!cetta_mam_byte_name(&names, "abc", 3));
    fail_alloc = 0;
    REQUIRE(!names.index.used);
    enum { LIMIT = 80, SAMPLES = 1024 };
    char value[LIMIT];
    uint32_t zeros[LIMIT + 1u], ids[SAMPLES];
    memset(value, 0, sizeof(value));
    for (unsigned n = 0; n <= LIMIT; ++n) {
        zeros[n] = cetta_mam_byte_name(&names, value, n);
        REQUIRE(zeros[n]);
        for (unsigned j = 0; j < n; ++j) REQUIRE(zeros[j] != zeros[n]);
    }
    REQUIRE(zeros[0] == cetta_mam_byte_name(&names, NULL, 0u));
    /* A complete name can also be the first chunk of a longer one. */
    value[0] = 1;
    REQUIRE(cetta_mam_byte_name(&names, value, 8u) != zeros[0]);
    REQUIRE(cetta_mam_byte_name(&names, "1234567", 7) !=
            cetta_mam_byte_name(&names, "1234567\1", 8));
    for (unsigned pass = 0; pass <= 1u; ++pass) {
        for (unsigned n = 0; n < SAMPLES; ++n) {
            uint32_t u = pass ? SAMPLES - n - 1u : n;
            memcpy(value + 17, &u, sizeof(u));
            uint32_t id = cetta_mam_byte_name(&names, value, 21u + u % 60u);
            REQUIRE(id);
            if (pass) REQUIRE(id == ids[u]);
            else {
                for (uint32_t j = 0; j < u; ++j) REQUIRE(ids[j] != id);
                ids[u] = id;
            }
        }
    }
    cetta_mam_byte_names_free(&names);
    REQUIRE(!names.rows && !names.index.used);
    return 0;
}

int main(void) {
    REQUIRE(byte_names() == 0);
    if (colliding() || moving() || grouped()) return 1;
    puts("PASS: row lookup, overflow holes, replacement, allocation failure and 200000 moving-row operations");
    return 0;
}
