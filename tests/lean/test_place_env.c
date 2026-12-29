/* Compare the indexed and positional readers with a parent walk.
 * Bindings live on a tree of lexical scopes, including shadowing,
 * separated sibling branches and values captured in earlier scopes. */
#include "native/mam/cetta_mam_place_env.h"
#include "native/mam/cetta_mam_place_head.h"
#undef NDEBUG
#include <assert.h>
#include <stdio.h>

enum { SIZE = 4096 };
static uint32_t parents[SIZE + 1];
static uint64_t keys[SIZE + 1];
static CettaMamPlace values[SIZE + 1];
static CettaMamPlaceScope scopes[SIZE + 1];

static void check_chain(CettaMamPlaceEnv *env, uint32_t row) {
    CettaMamPlace got;
    CettaMamPlaceScope id = scopes[row], here = id;
    uint32_t index = 0;
    for (uint32_t at = row; at; at = parents[at], ++index) {
        uint64_t key;
        CettaMamPlaceScope owner;
        uint32_t position = index;
        assert(cetta_mam_place_ancestor(env, id, &position, &owner) == CETTA_MAM_PLACE_BOUND);
        assert(owner == scopes[at]);
        assert(cetta_mam_place_frame(env, here, &here, &key, &got) == CETTA_MAM_PLACE_BOUND);
        assert(key == keys[at] && here == scopes[parents[at]]);
        assert(cetta_mam_place_same(got, values[at]));
        assert(cetta_mam_place_index(env, id, index, &got) == CETTA_MAM_PLACE_BOUND);
        assert(cetta_mam_place_same(got, values[at]));
    }
    assert(!here);
    assert(cetta_mam_place_index(env, id, index, &got) == CETTA_MAM_PLACE_UNBOUND);
    assert(cetta_mam_place_index(env, id, UINT32_MAX, &got) == CETTA_MAM_PLACE_UNBOUND);
    uint32_t outside = index + 47;
    assert(cetta_mam_place_resolve(env, id, &outside, &got) == CETTA_MAM_PLACE_UNBOUND);
    assert(outside == 47);
    for (unsigned i = 0; i < 21; ++i) {
        uint64_t key = i == 20 ? UINT64_MAX : i;
        uint32_t at = row;
        while (at && keys[at] != key) at = parents[at];
        CettaMamPlaceResult result = cetta_mam_place_lookup(env, id, key, &got);
        assert(result == (at ? CETTA_MAM_PLACE_BOUND : CETTA_MAM_PLACE_UNBOUND));
        if (at) assert(cetta_mam_place_same(got, values[at]));
    }
}

static void check_name_stack(void) {
    enum { CAPACITY = 8 };
    CettaMamPlaceName names[CAPACITY] = {0};
    uint64_t key[CAPACITY] = {0};
    /* A ninth key must share a bucket with an earlier one. */
    uint64_t a = 0, b = 0;
    for (uint64_t i = 1; i <= CAPACITY && !b; ++i)
        for (uint64_t j = 0; j < i; ++j)
            if (cetta_mam_place_bucket(i, CAPACITY) == cetta_mam_place_bucket(j, CAPACITY)) {
                a = j;
                b = i;
                break;
            }
    assert(a != b);
    for (unsigned pass = 0; pass < 2; ++pass) {
        for (uint32_t row = 1; row <= CAPACITY; ++row) {
            key[row - 1] = (row + pass) & 1 ? a : b;
            cetta_mam_place_name_push(names, CAPACITY, row, key[row - 1]);
            assert(cetta_mam_place_name_head(names, CAPACITY, b) == row);
        }
        for (uint32_t row = CAPACITY; row; --row) {
            uint32_t candidate = cetta_mam_place_name_head(names, CAPACITY, a);
            assert(candidate == row && names[candidate - 1].previous == row - 1);
            while (candidate && key[candidate - 1] != a) candidate = names[candidate - 1].previous;
            assert(candidate == (key[row - 1] == a ? row : row - 1));
            cetta_mam_place_name_pop(names, CAPACITY, row, key[row - 1]);
        }
        assert(!cetta_mam_place_name_head(names, CAPACITY, a));
    }
}

static void exercise(bool indexed) {
    CettaMamPlaceEnv env = {.index_names = indexed};
    CettaMamPlace got;
    check_chain(&env, 0);
    uint32_t state = 23;
    for (uint32_t row = 1; row <= SIZE; ++row) {
        state = state * 1664525u + 1013904223u;
        parents[row] = row % 23 ? row - 1 : (state >> 8) % row;
        keys[row] = row % 31 ? state % 19 : UINT64_MAX;
        values[row] = (CettaMamPlace){row % 13, scopes[state % row]};
        assert(cetta_mam_place_extend(&env, scopes[parents[row]], keys[row], values[row], &scopes[row]));
        check_chain(&env, row);
    }
    /* Earlier branches still read correctly after growth and rehashing. */
    for (uint32_t i = 1; i <= SIZE; ++i) check_chain(&env, i);
    CettaMamPlaceScope id = 0;
    cetta_mam_place_env_reset(&env);
    assert(!cetta_mam_place_extend(&env, scopes[1], 0, (CettaMamPlace){0}, &id));
    for (uint32_t i = 1; i <= SIZE; ++i) {
        assert(cetta_mam_place_extend(&env, id, 0, (CettaMamPlace){i, 0}, &id));
        assert(cetta_mam_place_index(&env, id, i - 1, &got) == CETTA_MAM_PLACE_BOUND);
        assert(got.syntax == 1 && !got.context);
        assert(cetta_mam_place_lookup(&env, id, 0, &got) == CETTA_MAM_PLACE_BOUND);
        assert(got.syntax == i);
        assert(cetta_mam_place_index(&env, scopes[i], 0, &got) == CETTA_MAM_PLACE_INVALID);
        assert(cetta_mam_place_lookup(&env, scopes[i], 0, &got) == CETTA_MAM_PLACE_INVALID);
        assert(cetta_mam_place_frame(&env, scopes[i], NULL, NULL, NULL) == CETTA_MAM_PLACE_INVALID);
    }
    cetta_mam_place_env_free(&env);
    assert(cetta_mam_place_index(&env, id, 0, &got) == CETTA_MAM_PLACE_INVALID);
    env.base = UINT64_MAX - 1;
    assert(cetta_mam_place_extend(&env, 0, 0, (CettaMamPlace){0}, &id));
    assert(id == UINT64_MAX);
    assert(!cetta_mam_place_extend(&env, id, 1, (CettaMamPlace){0}, &id));
    assert(cetta_mam_place_lookup(&env, id, 0, &got) == CETTA_MAM_PLACE_BOUND);
    assert(!got.syntax && !got.context);
    cetta_mam_place_env_free(&env);
}

static CettaMamHeadAction inspect(void *view, CettaMamPlaceHead *h, bool strict,
                                  CettaMamPlace *focus, bool *moved) {
    (void)view;
    (void)moved;
    switch (h->term.syntax) {
    case 9: case 8:
        *focus = (CettaMamPlace){h->term.syntax-1,h->term.context};
        return CETTA_MAM_HEAD_DEMAND;
    case 7: case 5: {
        CettaMamPlace arg = h->term.syntax == 7 ? (CettaMamPlace){5, 77} : (CettaMamPlace){42, 81};
        CettaMamPlace fn = {h->term.syntax-1, h->term.context};
        if (!strict || !cetta_mam_place_head_push(h, fn, arg)) return CETTA_MAM_HEAD_DEFER;
        return CETTA_MAM_HEAD_NEXT;
    }
    default: return CETTA_MAM_HEAD_READY;
    }
}

static bool resume(void *view, CettaMamPlaceHead *h, CettaMamPlaceDemand parent) {
    (void)view;
    uint64_t expected = parent.op.syntax == 8 ? 6 : 4;
    return h->term.syntax == expected && cetta_mam_place_head_select(h, parent, 0);
}

static void check_demands(void) {
    CettaMamPlace args[64];
    CettaMamPlaceDemand frames[2];
    for (unsigned capacity = 0; capacity < 3; ++capacity) {
        CettaMamPlaceHead h = {{9, 11}, args, 0, 0, 64, 0};
        bool moved = false;
        bool ok = cetta_mam_place_head_run(NULL, &h, &moved, frames, capacity, 16, inspect, resume);
        assert(ok == (capacity == 2));
        if (ok) assert(moved && h.term.syntax == 42 && h.term.context == 81 && !h.count && !h.base);
    }
    CettaMamPlaceHead bounded = {{9, 11}, args, 0, 0, 64, 0};
    bool moved = false;
    assert(!cetta_mam_place_head_run(NULL, &bounded, NULL, frames, 2, 2, inspect, resume));
    assert(!cetta_mam_place_head_run(NULL, &bounded, &moved, frames, 2, 2, NULL, resume));
    assert(!cetta_mam_place_head_run(NULL, &bounded, &moved, frames, 2, 2, inspect, resume));
    for (unsigned arity = 1; arity <= 16; ++arity) {
        for (unsigned keep = 0; keep <= arity; ++keep) {
            for (unsigned fields = 0; fields <= 16; ++fields) {
                for (unsigned i = 0; i < 64; ++i) args[i] = (CettaMamPlace){i, i+7};
                unsigned before = 5 + arity;
                CettaMamPlaceDemand parent = {{77, 3}, 2, before, 0};
                CettaMamPlaceHead h = {{8, 9}, args, before+fields+2, before, 64, 0};
                CettaMamPlace rhs = {12, 0};
                assert(!cetta_mam_place_head_replace(&h, parent, arity, arity+1, fields, rhs));
                assert(!cetta_mam_place_head_replace(&h, parent, arity, keep, fields+3, rhs));
                assert(cetta_mam_place_head_replace(&h, parent, arity, keep, fields, rhs));
                assert(h.count == 5 + fields + keep && h.base == 2 && cetta_mam_place_same(h.term, rhs));
                for (unsigned i = 0; i < h.count; ++i) {
                    unsigned source = i < 5 ? i : i < 5 + fields ? before+i-5 :
                                      before-keep+i-5-fields;
                    assert(args[i].syntax == source && args[i].context == source+7);
                }
            }
        }
    }
}

static void check_forward(void) {
    CettaMamPlace stack[6] = {{8, 1},{5, 2},{0, 29},{7, 11}};
    CettaMamPlaceHead h = {{91, 2}, stack, 4, 1, 6, 0};
    CettaMamPlaceOperand plan[] = {
        {0, 0, CETTA_MAM_OPERAND_GLOBAL}, {7, 0, CETTA_MAM_OPERAND_LOCAL},
        {0, 0, CETTA_MAM_OPERAND_INPUT}, {0, 1, CETTA_MAM_OPERAND_INPUT},
        {0, 0, CETTA_MAM_OPERAND_INPUT}
    };
    assert(!cetta_mam_place_head_forward(&h, 4, plan, 4, 53));
    assert(!cetta_mam_place_head_forward(&h, 1, plan, 4, 53));
    assert(!cetta_mam_place_head_forward(&h, 2, plan, CETTA_MAM_FORWARD_ARGS+1, 53));
    plan[4].slot = 2;
    assert(!cetta_mam_place_head_forward(&h, 2, plan, 4, 53));
    assert(h.count == 4 && h.term.syntax == 91 && stack[2].context == 29);
    plan[4].slot = 0;
    assert(cetta_mam_place_head_forward(&h, 2, plan, 4, 53));
    assert(h.count == 6 && h.base == 1 && !h.term.syntax && !h.term.context);
    assert(stack[0].syntax == 8 && stack[1].syntax == 5);
    assert(stack[2].syntax == 7 && stack[2].context == 53);
    assert(stack[3].syntax == 0 && stack[3].context == 29);
    assert(stack[4].syntax == 7 && stack[4].context == 11);
    assert(cetta_mam_place_same(stack[3], stack[5]));
    assert(cetta_mam_place_head_forward(&h, 3, plan+3, 0, 66));
    assert(h.count == 3 && h.term.syntax == 7 && h.term.context == 11);
}

int main(void) {
    check_name_stack();
    exercise(false);
    exercise(true);
    check_demands();
    check_forward();
    puts("PASS: named and positional scopes, strict demands and application order");
    return 0;
}
