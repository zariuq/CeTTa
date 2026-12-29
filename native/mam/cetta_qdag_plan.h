/* Postorder for one ordered DAG of a Q-DAG profile. The first occurrence of
 * every value goes onto the stack. Only a value with more occurrences also
 * needs a slot, up to and including the last one. Every later occurrence is
 * one reference, regardless of the size of the graph below it. */
#ifndef CETTA_QDAG_PLAN_H
#define CETTA_QDAG_PLAN_H

#include "cetta_mam_id_table.h"
#include "cetta_qdag_bank.h"

/* A view of an immutable acyclic graph. Nonzero ids name nodes. Zero is
 * an absent child, emitted in place each time if the profile allows it. */
typedef bool (*CettaQdagChildren)(const void *, uint32_t, const uint32_t **, uint32_t *);
typedef bool (*CettaQdagProduce)(CettaQdagFrameWriter *, const void *, uint32_t, bool save);

/* One-based links. A definition links to its last reference (if any).
 * A reference has id zero and links back to the definition. */
typedef struct { uint32_t id, link; } CettaQdagVisit;
typedef struct {
    CettaQdagVisit *order;
    uint32_t count, max_stack, max_slots;
} CettaQdagPlan;

static inline void cetta_qdag_plan_free(CettaQdagPlan *plan) {
    free(plan->order);
    *plan = (CettaQdagPlan){0};
}

static inline bool cetta_qdag_plan(CettaQdagPlan *plan, uint32_t root,
                                   CettaQdagChildren children, const void *data) {
    typedef struct { uint32_t id, next, count; const uint32_t *items; } Parent;
    Parent *stack = NULL;
    CettaMamIdTable seen = {0};
    size_t depth = 0, room = 0, capacity = 0;
    uint32_t id = root, height = 0;
    bool ok = false;
    *plan = (CettaQdagPlan){0};
    for (;;) {
        uint32_t previous = 0, arity = 0;
        if (id && !cetta_mam_id_table_get(&seen, id, &previous)) {
            const uint32_t *items = NULL;
            if (!children(data, id, &items, &arity)) goto done;
            if (arity) {
                if (depth == room) {
                    if (room > SIZE_MAX / 2 / sizeof *stack) goto done;
                    room = room ? room * 2 : 16;
                    Parent *more = (Parent *)realloc(stack, room * sizeof *stack);
                    if (!more) goto done;
                    stack = more;
                }
                stack[depth++] = (Parent){id, 1, arity, items};
                id = items[0];
                continue;
            }
        }
        for (;;) {
            if (plan->count == UINT32_MAX || arity > height) goto done;
            if (plan->count == capacity) {
                if (capacity > SIZE_MAX / 2 / sizeof *plan->order) goto done;
                capacity = capacity ? capacity * 2 : 32;
                CettaQdagVisit *more = (CettaQdagVisit *)realloc(plan->order, capacity * sizeof *more);
                if (!more) goto done;
                plan->order = more;
            }
            height = height - arity + 1;
            if (height > CETTA_QDAG_MAX_LIVE) goto done;
            if (height > plan->max_stack) plan->max_stack = height;
            plan->order[plan->count++] = (CettaQdagVisit){previous ? 0 : id, previous};
            if (previous) plan->order[previous - 1].link = plan->count;
            else if (id && cetta_mam_id_table_append(&seen, id, plan->count, false) != CETTA_MAM_ID_OK)
                goto done;
            if (!depth) goto finished;
            Parent *p = stack + depth - 1;
            if (p->next < p->count) {
                id = p->items[p->next++];
                break;
            }
            id = p->id;
            arity = p->count;
            previous = 0;
            --depth;
        }
    }
finished:
    /* Lowest-free allocation needs exactly the peak number of live slots. */
    for (uint32_t i = 0, live = 0; i < plan->count; ++i) {
        CettaQdagVisit v = plan->order[i];
        if (!v.link) continue;
        if (v.id) {
            if (++live > plan->max_slots) plan->max_slots = live;
        } else if (plan->order[v.link - 1].link == i + 1) --live;
    }
    ok = height == 1 && plan->max_slots <= CETTA_QDAG_MAX_LIVE;
done:
    free(stack);
    cetta_mam_id_table_free(&seen);
    if (!ok) cetta_qdag_plan_free(plan);
    return ok;
}

/* Consume a plan once. After a definition is written its id field holds
 * the slot instead. The profile chooses the reference opcode and writes
 * its own opcodes and payloads for all other records. */
static inline bool cetta_qdag_emit(CettaQdagPlan *plan, CettaQdagFrameWriter *out,
                                   uint8_t reference, CettaQdagProduce produce, const void *data) {
    CettaQdagSort bank;
    cetta_qdag_sort_init(&bank, 0, plan->max_slots, false);
    bool ok = true;
    for (uint32_t i = 0; ok && out->ok && i < plan->count; ++i) {
        CettaQdagVisit *v = plan->order + i;
        if (v->id || !v->link) {
            ok = produce(out, data, v->id, v->link != 0);
            if (ok && v->link) ok = cetta_qdag_bank_save(&bank, v, &v->id);
        } else {
            CettaQdagVisit *source = plan->order + v->link - 1;
            uint8_t bytes[11] = {reference};
            bool last = source->link == i + 1;
            size_t n = cetta_qdag_encode_ref(&bank, source->id, last, bytes + 1);
            cetta_qdag_fw_put(out, bytes, n + 1);
            cetta_qdag_bank_commit_access(&bank, source->id, last);
        }
    }
    ok = ok && out->ok && !bank.live_slots && bank.peak_slots == plan->max_slots;
    cetta_qdag_sort_free(&bank);
    return ok;
}

#endif
