#include "rule_memory.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *memory_alloc(size_t count, size_t size) {
    void *block = calloc(count, size);
    if (!block) {
        fputs("fatal: CeTTa rule memory exhausted memory\n", stderr);
        abort();
    }
    return block;
}

static uint64_t mix(uint64_t hash, uint64_t part) {
    hash = (hash ^ part) * UINT64_C(0xFF51AFD7ED558CCD);
    return hash ^ (hash >> 32u);
}

/* ── The copies of an atom ──────────────────────────────────────────────── */

typedef struct CettaCopies CettaCopies;
struct CettaCopies {
    CettaCopies *next;   /* in its slot */
    Space *space;        /* NULL once it has ended */
    AtomId id;
    uint64_t oldest, coming; /* the numbers of the oldest there is, and of the
                              * next to come */
    uint32_t holders;
};

struct SpaceCopies {
    CettaCopies **slots;
    uint32_t len, cap;
};

_Atomic uint64_t g_space_copies;
static _Atomic uint64_t g_copies_gone;  /* how many have left */
static CettaLeafLock g_copies_lock;

#define COPIES_SECTION(name)                                              \
    CETTA_SCOPED_LEAF(name, &g_copies_lock, CETTA_LEAF_RANK_WATCH)

static CettaCopies **copies_slot(CettaCopies **slots, uint32_t cap, AtomId id) {
    return &slots[(uint32_t)mix(UINT64_C(0x9E3779B97F4A7C15), id) & (cap - 1u)];
}

static CettaCopies *copies_find(const struct SpaceCopies *of, AtomId id) {
    CettaCopies *copies = of ? *copies_slot(of->slots, of->cap, id) : NULL;
    while (copies && copies->id != id)
        copies = copies->next;
    return copies;
}

static CettaCopies *copies_add(Space *space, AtomId id) {
    struct SpaceCopies *of = space->copies;
    if (!of) {
        of = memory_alloc(1u, sizeof(*of));
        of->cap = 8u;
        of->slots = memory_alloc(of->cap, sizeof(*of->slots));
        __atomic_store_n(&space->copies, of, __ATOMIC_RELEASE);
    } else if (of->len == of->cap) {
        uint32_t cap = of->cap * 2u;
        CettaCopies **slots = memory_alloc(cap, sizeof(*slots));
        for (uint32_t i = 0u; i < of->cap; i++)
            for (CettaCopies *each = of->slots[i], *next; each; each = next) {
                next = each->next;
                CettaCopies **slot = copies_slot(slots, cap, each->id);
                each->next = *slot;
                *slot = each;
            }
        free(of->slots);
        of->slots = slots;
        of->cap = cap;
    }
    CettaCopies *copies = memory_alloc(1u, sizeof(*copies));
    CettaCopies **slot = copies_slot(of->slots, of->cap, id);
    *copies = (CettaCopies){.next = *slot, .space = space, .id = id};
    *slot = copies;
    of->len++;
    atomic_fetch_add_explicit(&g_space_copies, 1u, memory_order_relaxed);
    return copies;
}

static void space_copies_free(Space *space) {
    struct SpaceCopies *of = space->copies;
    __atomic_store_n(&space->copies, (struct SpaceCopies *)NULL, __ATOMIC_RELEASE);
    free(of->slots);
    free(of);
}

static void copies_remove(CettaCopies *copies) {
    struct SpaceCopies *of = copies->space->copies;
    CettaCopies **at = copies_slot(of->slots, of->cap, copies->id);
    while (*at != copies)
        at = &(*at)->next;
    *at = copies->next;
    if (--of->len == 0u)
        space_copies_free(copies->space);
    atomic_fetch_sub_explicit(&g_space_copies, 1u, memory_order_relaxed);
}

/* The copies of ID in SPACE, counted from now on until copies_drop. */
static CettaCopies *copies_hold(Space *space, AtomId id) {
    TermUniverse *universe = space->native.universe;
    term_universe_hold(universe, id);
    CettaCopies *copies;
    bool counted;
    {
        COPIES_SECTION(section);
        copies = copies_find(space->copies, id);
        counted = copies != NULL;
        if (!counted)
            copies = copies_add(space, id);
        copies->holders++;
    }
    if (counted)
        term_universe_release(universe, id);
    return copies;
}

static CettaCopies *copies_hold_too(CettaCopies *copies) {
    COPIES_SECTION(section);
    copies->holders++;
    return copies;
}

static void copies_drop(CettaCopies *copies) {
    TermUniverse *universe = NULL;
    AtomId id = copies->id;
    {
        COPIES_SECTION(section);
        if (--copies->holders != 0u)
            return;
        if (copies->space) {
            universe = copies->space->native.universe;
            copies_remove(copies);
        }
    }
    free(copies);
    term_universe_release(universe, id);
}

/* The number of the oldest where HERE have just been counted.  If there are fewer
 * than before, some have left and nobody said so. */
static uint64_t copies_first(CettaCopies *copies, uint64_t here) {
    COPIES_SECTION(section);
    if (copies->oldest + here >= copies->coming)
        copies->coming = copies->oldest + here;
    else
        copies->oldest = copies->coming - here;
    return copies->oldest;
}

static void copies_left(Space *s, AtomId id, uint64_t count) {
    if (!__atomic_load_n(&s->copies, __ATOMIC_ACQUIRE))
        return;
    COPIES_SECTION(section);
    CettaCopies *copies = copies_find(s->copies, id);
    if (copies) {
        copies->oldest += count;
        atomic_fetch_add_explicit(&g_copies_gone, count, memory_order_relaxed);
    }
}

void space_copies_left(Space *s, AtomId id, uint64_t count) {
    copies_left(s, id, count);
    /* Who imports S reads its atoms as its own. */
    for (uint32_t i = 0u; i < s->importer_count; i++) {
        Space *importer = s->importers[i];
        if (importer->native.universe == s->native.universe &&
            (!importer->module_own_view || importer->overlay_base == s))
            copies_left(importer, id, count);
    }
}

AtomId space_copies_id(const Space *s, Atom *atom, bool make) {
    TermUniverse *universe = s->native.universe;
    Arena scratch;
    arena_init_detached(&scratch);
    if (atom_has_vars(atom))
        atom = term_universe_alpha_canonicalize_atom(&scratch, atom);
    AtomId id = make ? term_universe_store_atom_id(universe, NULL, atom)
                     : term_universe_lookup_atom_id(universe, atom);
    arena_free(&scratch);
    return id;
}

void space_copies_end(Space *s) {
    if (!s->copies)
        return;
    AtomId *ids;
    uint32_t len = 0u;
    {
        COPIES_SECTION(section);
        ids = memory_alloc(s->copies->len, sizeof(*ids));
        for (uint32_t i = 0u; i < s->copies->cap; i++)
            for (CettaCopies *each = s->copies->slots[i]; each; each = each->next) {
                each->space = NULL;
                ids[len++] = each->id;
            }
        space_copies_free(s);
        atomic_fetch_sub_explicit(&g_space_copies, len, memory_order_relaxed);
    }
    for (uint32_t i = 0u; i < len; i++)
        term_universe_release(s->native.universe, ids[i]);
    free(ids);
}

void space_copies_storage_census(const Space *s, CettaStorageCensus *c) {
    const struct SpaceCopies *of = s->copies;
    if (!of || !cetta_storage_object(c, of, sizeof(*of), CETTA_STORAGE_BLOCK))
        return;
    cetta_storage_array(c, of->slots, of->cap, sizeof(*of->slots), 0u);
    for (uint32_t i = 0u; i < of->cap; i++)
        for (const CettaCopies *each = of->slots[i]; each; each = each->next)
            cetta_storage_object(c, each, sizeof(*each), CETTA_STORAGE_BLOCK);
}

/* ── The firings of a rule ──────────────────────────────────────────────── */

typedef struct {
    CettaCopies *copies;
    uint64_t number;
} ChosenAtom;

typedef struct RuleFiring RuleFiring;
struct RuleFiring {
    RuleFiring *next;    /* in its slot */
    uint64_t hash;
    uint64_t met;        /* the look that has met it last */
    uint64_t match;      /* the match it was made for */
    /* If it has chosen the oldest of all: of the CHOICES that differ from it only
     * in which of equal atoms they take, the look LOOK has met PASSED. */
    uint64_t look, choices, passed;
    AtomId values;
    uint32_t arm, reads;
    ChosenAtom chosen[];
};

static uint64_t firing_hash(const RuleFiring *firing) {
    uint64_t hash = mix(UINT64_C(0x9E3779B97F4A7C15), firing->arm);
    for (uint32_t i = 0u; i < firing->reads; i++)
        hash = mix(mix(hash, (uint64_t)(uintptr_t)firing->chosen[i].copies),
                   firing->chosen[i].number);
    return hash;
}

static bool firing_same(const RuleMemory *memory, const RuleFiring *firing,
                        const RuleFiring *wanted, Atom *values) {
    return firing->hash == wanted->hash && firing->arm == wanted->arm &&
        firing->reads == wanted->reads &&
        memcmp(firing->chosen, wanted->chosen,
               firing->reads * sizeof(*firing->chosen)) == 0 &&
        (values ? firing->values != CETTA_ATOM_ID_NONE &&
                  term_universe_atom_id_eq(memory->universe, firing->values, values)
                : firing->values == CETTA_ATOM_ID_NONE);
}

static void firing_free(RuleMemory *memory, RuleFiring *firing) {
    for (uint32_t i = 0u; i < firing->reads; i++)
        copies_drop(firing->chosen[i].copies);
    term_universe_release(memory->universe, firing->values);
    free(firing);
}

static void memory_resize(RuleMemory *memory, size_t cap) {
    RuleFiring **slots = memory_alloc(cap, sizeof(*slots));
    for (size_t i = 0u; i < memory->cap; i++)
        for (RuleFiring *each = memory->slots[i], *next; each; each = next) {
            next = each->next;
            each->next = slots[each->hash & (cap - 1u)];
            slots[each->hash & (cap - 1u)] = each;
        }
    free(memory->slots);
    memory->slots = slots;
    memory->cap = cap;
}

void rule_memory_turn(RuleMemory *memory) {
    memory->turn = memory->looks + 1u;
    memory->gone = atomic_load_explicit(&g_copies_gone, memory_order_relaxed);
}

void rule_memory_look(RuleMemory *memory) {
    memory->looks++;
}

/* The firings of this turn that have ended since, an atom that they chose having
 * left, count as not met.  Whether there are any. */
static bool memory_unmeet(RuleMemory *memory) {
    COPIES_SECTION(section);
    bool any = false;
    for (size_t i = 0u; i < memory->cap; i++)
        for (RuleFiring *firing = memory->slots[i]; firing; firing = firing->next)
            for (uint32_t k = 0u; k < firing->reads && firing->met >= memory->turn; k++)
                if (firing->chosen[k].number < firing->chosen[k].copies->oldest) {
                    firing->met = 0u;
                    any = true;
                }
    return any;
}

bool rule_memory_looked(RuleMemory *memory) {
    bool ended = memory->gone !=
        atomic_load_explicit(&g_copies_gone, memory_order_relaxed) &&
        memory_unmeet(memory);
    for (size_t i = 0u; i < memory->cap; i++)
        for (RuleFiring **at = &memory->slots[i]; *at;) {
            RuleFiring *firing = *at;
            if (firing->met >= memory->turn) {
                at = &firing->next;
                continue;
            }
            *at = firing->next;
            memory->len--;
            firing_free(memory, firing);
        }
    if (memory->cap > 64u && memory->len < memory->cap / 8u)
        memory_resize(memory, memory->cap / 4u);
    return ended;
}

void rule_memory_drop(RuleMemory *memory) {
    if (memory->tried)
        firing_free(memory, memory->tried);
    memory->tried = NULL;
}

void rule_memory_match(RuleMemory *memory) {
    rule_memory_drop(memory);
    memory->matches++;
}

void rule_memory_keep(RuleMemory *memory) {
    RuleFiring *firing = memory->tried;
    if (!firing)
        return;
    memory->tried = NULL;
    if (memory->len == memory->cap)
        memory_resize(memory, memory->cap ? memory->cap * 2u : 8u);
    firing->met = memory->looks;
    firing->next = memory->slots[firing->hash & (memory->cap - 1u)];
    memory->slots[firing->hash & (memory->cap - 1u)] = firing;
    memory->len++;
}

RuleRead *rule_memory_read(RuleMemory *memory, uint32_t at, const Space *space,
                           Atom *atom) {
    if (at >= memory->read_cap) {
        uint32_t cap = memory->read_cap ? memory->read_cap * 2u : 4u;
        while (cap <= at)
            cap *= 2u;
        RuleRead *reads = memory_alloc(cap, sizeof(*reads));
        if (memory->read_cap)
            memcpy(reads, memory->reads, memory->read_cap * sizeof(*reads));
        free(memory->reads);
        memory->reads = reads;
        memory->read_cap = cap;
    }
    RuleRead *read = &memory->reads[at];
    if (read->len != 0u && space_read_token_unmoved(read->token, space) &&
        (at == 0u || term_universe_atom_id_eq(read->items[0].space->native.universe,
                                              read->items[0].id, atom)))
        return NULL;
    read->token = space_read_token(space);
    read->len = 0u;
    read->here = 0u;
    return read;
}

void rule_memory_copy(RuleRead *read, Space *space, AtomId id) {
    read->here++;
    for (size_t i = read->len; i-- != 0u;)
        if (read->items[i].id == id) {
            read->items[i].here++;
            return;
        }
    if (read->len == read->cap) {
        read->cap = read->cap ? read->cap * 2u : 1u;
        RuleReading *items = memory_alloc(read->cap, sizeof(*items));
        if (read->len)
            memcpy(items, read->items, read->len * sizeof(*items));
        free(read->items);
        read->items = items;
    }
    read->items[read->len++] = (RuleReading){.space = space, .id = id, .here = 1u};
}

/* What a read can have chosen, their copies counted and held. */
typedef struct {
    CettaCopies *copies;
    uint64_t first, here;
} CopyRange;

/* FIRING makes the choice AT of all that its reads can make: the last read goes
 * through its atoms first. */
static void firing_choose(RuleFiring *firing, uint64_t at, const RuleRead *reads,
                          const CopyRange *ranges_end) {
    for (uint32_t i = firing->reads; i-- != 0u;) {
        const CopyRange *range = ranges_end -= reads[i].len;
        uint64_t mine = at % reads[i].here;
        at /= reads[i].here;
        for (; mine >= range->here; range++)
            mine -= range->here;
        firing->chosen[i] = (ChosenAtom){range->copies, range->first + mine};
    }
    firing->hash = firing_hash(firing);
}

bool rule_memory_new(RuleMemory *memory, uint32_t reads, Atom *values) {
    rule_memory_drop(memory);
    size_t len = 0u, at = 0u;
    uint64_t choices = 1u;
    for (uint32_t i = 0u; i < reads; i++) {
        len += memory->reads[i].len;
        if (__builtin_mul_overflow(choices, memory->reads[i].here, &choices))
            choices = UINT64_MAX;
    }
    if (choices == 0u)
        return false;
    CopyRange *ranges = memory_alloc(len + 1u, sizeof(*ranges));
    for (uint32_t i = 0u; i < reads; i++)
        for (size_t k = 0u; k < memory->reads[i].len; k++) {
            const RuleReading *reading = &memory->reads[i].items[k];
            CettaCopies *copies = copies_hold(reading->space, reading->id);
            ranges[at++] = (CopyRange){.copies = copies, .here = reading->here,
                .first = copies_first(copies, reading->here)};
        }
    RuleFiring *wanted = memory_alloc(1u, sizeof(*wanted) +
                                      reads * sizeof(*wanted->chosen));
    *wanted = (RuleFiring){.match = memory->matches, .arm = memory->arm,
        .reads = reads, .values = CETTA_ATOM_ID_NONE};
    RuleFiring *first = NULL;
    bool is_new = false;
    for (uint64_t choice = 0u; choice < choices; choice++) {
        firing_choose(wanted, choice, memory->reads, ranges + len);
        RuleFiring *firing = memory->cap
            ? memory->slots[wanted->hash & (memory->cap - 1u)] : NULL;
        while (firing && !firing_same(memory, firing, wanted, values))
            firing = firing->next;
        is_new = !firing || firing->match == memory->matches;
        if (is_new) {
            memory->tried = firing ? NULL : wanted;
            if (first)
                first->passed = choice;
            break;
        }
        firing->met = memory->looks;
        if (choice != 0u)
            continue;
        first = firing;
        if (first->look != memory->looks || first->choices != choices) {
            first->look = memory->looks;
            first->choices = choices;
            first->passed = 1u;
        }
        choice = first->passed - 1u;
    }
    if (first && !is_new)
        first->passed = choices;
    if (memory->tried) {
        for (uint32_t i = 0u; i < reads; i++)
            (void)copies_hold_too(wanted->chosen[i].copies);
        if (values) {
            wanted->values = term_universe_store_atom_id(memory->universe, NULL, values);
            term_universe_hold(memory->universe, wanted->values);
        }
    } else {
        free(wanted);
    }
    for (size_t i = 0u; i < len; i++)
        copies_drop(ranges[i].copies);
    free(ranges);
    return is_new;
}

void rule_memory_free(RuleMemory *memory) {
    rule_memory_drop(memory);
    for (size_t i = 0u; i < memory->cap; i++)
        for (RuleFiring *each = memory->slots[i], *next; each; each = next) {
            next = each->next;
            firing_free(memory, each);
        }
    free(memory->slots);
    for (uint32_t i = 0u; i < memory->read_cap; i++)
        free(memory->reads[i].items);
    free(memory->reads);
    *memory = (RuleMemory){0};
}

void rule_memory_storage_census(const RuleMemory *memory, CettaStorageCensus *c) {
    if (memory->reads)
        cetta_storage_array(c, memory->reads, memory->read_cap,
                            sizeof(*memory->reads), 0u);
    for (uint32_t i = 0u; i < memory->read_cap; i++)
        if (memory->reads[i].items)
            cetta_storage_array(c, memory->reads[i].items, memory->reads[i].cap,
                                sizeof(*memory->reads[i].items), 0u);
    if (!memory->slots)
        return;
    cetta_storage_array(c, memory->slots, memory->cap, sizeof(*memory->slots), 0u);
    for (size_t i = 0u; i < memory->cap; i++)
        for (const RuleFiring *each = memory->slots[i]; each; each = each->next)
            cetta_storage_object(c, each,
                sizeof(*each) + each->reads * sizeof(*each->chosen),
                CETTA_STORAGE_BLOCK);
}
