#include "u64_index.h"
#include "record_index.h"
#include <assert.h>
#include <stdio.h>

static void check_record_index(void) {
    CettaRecordIndex ids = {0};
    uint32_t pos;
    assert(!cetta_record_find(&ids, 0, &pos));
    for (uint32_t i = 0; i < 8192; ++i) {
        assert(!cetta_record_find(&ids, 1u+i, &pos));
        assert(cetta_record_append(&ids, 1u+i) == CETTA_GSLT_U32_INDEX_INSERTED_V1);
        assert(cetta_record_find(&ids, 1u+i, &pos) && pos == i);
    }
    assert(ids.count == ids.consecutive && ids.extra.length == 0);
    uint64_t tail[] = {UINT64_MAX, 0, UINT64_C(0x100000001), 8194, 8193, 8195};
    for (uint32_t i = 0; i < sizeof tail / sizeof *tail; ++i) {
        assert(!cetta_record_find(&ids, tail[i], &pos));
        assert(cetta_record_append(&ids, tail[i]) == CETTA_GSLT_U32_INDEX_INSERTED_V1);
        assert(cetta_record_append(&ids, tail[i]) == CETTA_GSLT_U32_INDEX_DUPLICATE_V1);
        assert(cetta_record_append(&ids, 1) == CETTA_GSLT_U32_INDEX_DUPLICATE_V1);
        assert(cetta_record_find(&ids, tail[i], &pos) && pos == 8192+i);
    }
    assert(cetta_record_find(&ids, 1, &pos) && pos == 0);
    assert(cetta_record_find(&ids, 8192, &pos) && pos == 8191);
    /* A caller may still be reading any earlier prefix. In particular
     * the later record with ID zero is younger than the one with MAX. */
    for (uint32_t cut = 0; cut <= ids.count + 1; ++cut) {
        for (uint32_t i = 0; i < sizeof tail / sizeof *tail; ++i) {
            pos = UINT32_MAX;
            bool hit = 8192+i < cut;
            assert(cetta_record_find_before(&ids, tail[i], cut, &pos) == hit);
            assert(pos == (hit ? 8192+i : UINT32_MAX));
        }
        pos = UINT32_MAX;
        assert(cetta_record_find_before(&ids, 8192, cut, &pos) == (cut >= 8192));
        assert(pos == (cut >= 8192 ? 8191u : UINT32_MAX));
    }
    cetta_record_index_free(&ids);
    assert(cetta_record_append(&ids, UINT64_MAX) == CETTA_GSLT_U32_INDEX_INSERTED_V1);
    assert(!cetta_record_find(&ids, 0, &pos));
    assert(cetta_record_append(&ids, 0) == CETTA_GSLT_U32_INDEX_INSERTED_V1);
    assert(ids.consecutive == 1 && cetta_record_find(&ids, 0, &pos) && pos == 1);
    cetta_record_index_free(&ids);
}

int main(void) {
    check_record_index();
    CettaU64Index index;
    cetta_u64_index_init(&index);
    uint64_t keys[] = {0, UINT64_MAX, UINT64_C(0x100000001), UINT64_C(0x200000001),
        UINT64_C(0x100000002), UINT64_C(0xffffffff00000000)};
    for (uint32_t i = 0; i < sizeof(keys) / sizeof(*keys); i++)
        assert(cetta_u64_index_insert(&index, keys[i], i) == CETTA_GSLT_U32_INDEX_INSERTED_V1);
    for (uint32_t i = 0; i < sizeof(keys) / sizeof(*keys); i++) {
        uint32_t value;
        assert(cetta_u64_index_find(&index, keys[i], &value) && value == i);
        assert(cetta_u64_index_insert(&index, keys[i], 99) == CETTA_GSLT_U32_INDEX_DUPLICATE_V1);
        assert(cetta_u64_index_find(&index, keys[i], &value) && value == i);
    }
    for (uint32_t i = 0; i < 4096; i++) {
        uint64_t key = ((uint64_t)(i + 10u) << 32) | (i % 17u);
        assert(cetta_u64_index_insert(&index, key, i) == CETTA_GSLT_U32_INDEX_INSERTED_V1);
    }
    for (uint32_t i = 0; i < 4096; i++) {
        uint32_t value;
        uint64_t key = ((uint64_t)(i + 10u) << 32) | (i % 17u);
        assert(cetta_u64_index_find(&index, key, &value) && value == i);
        assert(!cetta_u64_index_find(&index, key ^ UINT64_C(0x80000000), &value));
    }
    /* A copy has the same entries and shares no storage: growing either one
     * leaves the other as it was, and it outlives the original. */
    CettaU64Index copy;
    uint32_t value;
    assert(cetta_u64_index_copy(&copy, &index));
    assert(copy.slots != index.slots && copy.length == index.length);
    assert(cetta_u64_index_copy(&copy, &copy));
    assert(cetta_u64_index_find(&copy, UINT64_MAX, &value) && value == 1u);
    assert(cetta_u64_index_insert(&copy, UINT64_C(0x500000005), 7) == CETTA_GSLT_U32_INDEX_INSERTED_V1);
    assert(cetta_u64_index_insert(&copy, UINT64_C(0xa00000007), 8) == CETTA_GSLT_U32_INDEX_INSERTED_V1);
    assert(!cetta_u64_index_find(&index, UINT64_C(0x500000005), &value));
    assert(!cetta_u64_index_find(&index, UINT64_C(0xa00000007), &value));
    cetta_u64_index_free(&index);
    for (uint32_t i = 0; i < sizeof(keys) / sizeof(*keys); i++)
        assert(cetta_u64_index_find(&copy, keys[i], &value) && value == i);
    for (uint32_t i = 0; i < 4096; i++)
        assert(cetta_u64_index_find(&copy, ((uint64_t)(i + 10u) << 32) | (i % 17u), &value) &&
               value == i);
    cetta_u64_index_free(&copy);
    assert(cetta_u64_index_copy(&copy, &index) && !cetta_u64_index_find(&copy, 0, &value));
    assert(!cetta_u64_index_find(&index, 0, &value));
    assert(cetta_u64_index_insert(&index, 0, UINT32_MAX) == CETTA_GSLT_U32_INDEX_INSERTED_V1);
    assert(cetta_u64_index_find(&index, 0, &value) && value == UINT32_MAX);
    cetta_u64_index_free(&index);
    puts("u64 index: exact high/low separation, duplicates, growth and reuse passed");
}
