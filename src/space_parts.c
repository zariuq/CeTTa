#include "space_parts.h"

#include <stdlib.h>
#include <string.h>

/* ── Publishing an edit ──────────────────────────────────────────────────── */

/* What a make of VERSION does in S once the occurrence holding HELD has
 * left, as the space admits a firing's makes (space_admits_firing): only a
 * set or a map adds nothing or displaces an atom. */
static SpaceMake space_edit_make(Space *s, AtomId held, AtomId version) {
    SpaceMake made = {SPACE_MAKE_ADDS, CETTA_ATOM_ID_NONE};
    if (!space_is_set(s) && !space_is_map(s))
        return made;
    Atom *taken = term_universe_get_atom(s->native.universe, held);
    Atom *make = term_universe_get_atom(s->native.universe, version);
    size_t refused = 0u;
    if (taken && make &&
        !space_admits_firing(s, &taken, 1u, &make, 1u, &made, &refused))
        made = (SpaceMake){SPACE_MAKE_ADDS, CETTA_ATOM_ID_NONE};
    return made;
}

SpaceReplaceResult space_edit_occurrence(Space *s, CettaIndex position,
                                         AtomId expected,
                                         const CettaPartEdit *edits,
                                         size_t count,
                                         CettaPartStatus *part_out,
                                         AtomId *version_out,
                                         SpaceMake *made_out) {
    if (part_out)
        *part_out = CETTA_PART_OK;
    if (version_out)
        *version_out = CETTA_ATOM_ID_NONE;
    if (made_out)
        *made_out = (SpaceMake){SPACE_MAKE_ADDS, CETTA_ATOM_ID_NONE};
    s = space_mutation_target(s);
    TermUniverse *universe = s ? s->native.universe : NULL;
    if (!universe)
        return SPACE_REPLACE_ERROR;
    /* Reading the atom, building its version and replacing it are one
     * section of the space. */
    CETTA_SCOPED_SPACE_WRITE(transition, s);
    if (position < space_imported_length(s) || position >= space_length64(s))
        return SPACE_REPLACE_ABSENT;
    AtomId held = space_get_atom_id_at64(s, position);
    if (held == CETTA_ATOM_ID_NONE)
        return SPACE_REPLACE_ABSENT;
    if (expected != CETTA_ATOM_ID_NONE && held != expected)
        return SPACE_REPLACE_STALE;
    space_note_leaving(s);
    /* The version is held by nothing until the occurrence holds it. */
    term_universe_collection_inhibit_enter(universe);
    AtomId version = CETTA_ATOM_ID_NONE;
    CettaPartStatus status =
        cetta_part_edit_batch(universe, held, edits, count, &version);
    SpaceReplaceResult result = SPACE_REPLACE_ERROR;
    if (status == CETTA_PART_OK) {
        SpaceMake made = made_out ? space_edit_make(s, held, version)
            : (SpaceMake){SPACE_MAKE_ADDS, CETTA_ATOM_ID_NONE};
        result = space_replace_occurrence(s, position, held, version);
        if (made_out && result == SPACE_REPLACE_MOVED)
            *made_out = made;
    }
    term_universe_collection_inhibit_leave(universe);
    if (part_out)
        *part_out = status;
    if (version_out && (result == SPACE_REPLACE_IN_PLACE ||
                        result == SPACE_REPLACE_MOVED ||
                        result == SPACE_REPLACE_UNCHANGED))
        *version_out = version;
    return result;
}

/* ── Containment ─────────────────────────────────────────────────────────── */

#define CONT_NONE UINT32_MAX

/* A term an occurrence's atom reaches.  Its links name the expressions
 * holding it directly; its positions, those of the occurrences whose atom
 * it is, read in the generation it records. */
typedef struct {
    AtomId id;
    uint32_t parents;          /* its first link plus one; 0 for none */
    uint32_t roots;            /* its first position plus one; 0 for none */
    uint32_t roots_generation;
    uint32_t stamp;            /* the query that visited it last */
} ContNode;

typedef struct {
    uint32_t parent;
    uint32_t next;             /* the next link plus one; 0 at the end */
} ContLink;

typedef struct {
    CettaIndex position;
    uint32_t next;
} ContRoot;

typedef struct {
    uint64_t key;
    uint32_t node;
} ContKeyed;

typedef struct {
    uint32_t node;
    CettaExprLen ports;
    CettaExprIndex next;       /* the ports met so far */
} ContFrame;

struct SpaceContainment {
    /* The universe the ids name, as it stood: a collection may give an id
     * to another term, and then nothing here holds. */
    const TermUniverse *universe;
    uint64_t universe_instance;
    uint64_t storage_epoch;
    uint64_t collection_epoch;
    uint64_t space_instance;
    ContNode *nodes;
    uint32_t node_len, node_cap;
    /* Open addressing over the nodes' ids: a node's index plus one. */
    uint32_t *slots;
    size_t slot_mask;
    ContLink *links;
    uint32_t link_len, link_cap;
    /* The nodes in the order their elements were all met: an expression
     * after each of its elements. */
    uint32_t *done;
    uint32_t done_len, done_cap;
    /* The occurrences' positions, as read at roots_revision: those of
     * [0, roots_synced), the imported prefix of roots_imported atoms
     * among them, under the prefix stamped. */
    ContRoot *roots;
    uint32_t root_len, root_cap;
    uint32_t roots_generation;
    bool roots_valid;
    uint64_t roots_revision;
    uint64_t roots_prefix_epoch;
    CettaCount roots_synced;
    CettaIndex roots_imported;
    uint32_t query;
    /* Keys, once a query by equality asked for them: of the nodes
     * done[0 .. keyed), by the key function recorded, and those nodes in
     * the order of their keys. */
    bool (*key_function)(const TermUniverse *, AtomId, uint64_t *);
    uint64_t *keys;
    uint32_t key_cap;
    uint32_t keyed;
    bool keys_refused;
    ContKeyed *by_key;
    uint32_t by_key_len, by_key_cap;
    /* Heads, once a read of parts asked for them: of the nodes
     * done[0 .. headed), the expressions a path may enter by their heads'
     * ids, in the order of their heads, and the nodes a path does not enter
     * that a match may still meet (cont_sealed). */
    uint32_t headed;
    ContKeyed *by_head;
    uint32_t by_head_len, by_head_cap;
    uint32_t *sealed;
    uint32_t sealed_len, sealed_cap;
    ContFrame *stack;
    size_t stack_cap;
    uint64_t builds, extensions, position_reads;
};

void space_containment_free(struct SpaceContainment *index) {
    if (!index)
        return;
    free(index->nodes);
    free(index->slots);
    free(index->links);
    free(index->done);
    free(index->roots);
    free(index->keys);
    free(index->by_key);
    free(index->by_head);
    free(index->sealed);
    free(index->stack);
    free(index);
}

static bool cont_reference_policy(void) {
    static _Thread_local int reference = -1;
    if (reference < 0) {
        const char *value = getenv("CETTA_SPACE_CONTAINMENT_REFERENCE");
        reference = value && value[0] && strcmp(value, "0") != 0;
    }
    return reference != 0;
}

static size_t cont_home(AtomId id, size_t mask) {
    return (size_t)((id * UINT64_C(0x9e3779b97f4a7c15)) >> 24) & mask;
}

static uint32_t cont_find(const struct SpaceContainment *index, AtomId id) {
    if (!index->slots)
        return CONT_NONE;
    for (size_t at = cont_home(id, index->slot_mask);;
         at = (at + 1u) & index->slot_mask) {
        uint32_t slot = index->slots[at];
        if (slot == 0u)
            return CONT_NONE;
        if (index->nodes[slot - 1u].id == id)
            return slot - 1u;
    }
}

/* Grow the array whose pointer ITEMS_AT holds, of WIDTH bytes an item, to
 * hold LEN + 1. */
static bool cont_room(void *items_at, uint32_t len, uint32_t *cap,
                      size_t width) {
    if (len < *cap)
        return true;
    if (*cap >= UINT32_MAX / 2u)
        return false;
    uint32_t next = *cap ? *cap * 2u : 256u;
    void *items = NULL;
    memcpy(&items, items_at, sizeof(items));
    void *grown = realloc(items, (size_t)next * width);
    if (!grown)
        return false;
    memcpy(items_at, &grown, sizeof(grown));
    *cap = next;
    return true;
}

/* The node of ID, made when the index has not met the term: *CREATED says
 * so.  CONT_NONE when memory ran out. */
static uint32_t cont_node(struct SpaceContainment *index, AtomId id,
                          bool *created) {
    *created = false;
    uint32_t found = cont_find(index, id);
    if (found != CONT_NONE)
        return found;
    if (!index->slots ||
        ((size_t)index->node_len + 1u) * 2u > index->slot_mask + 1u) {
        size_t cap = index->slots ? (index->slot_mask + 1u) * 2u : 1024u;
        uint32_t *slots = cap <= SIZE_MAX / sizeof(*slots)
            ? calloc(cap, sizeof(*slots)) : NULL;
        if (!slots)
            return CONT_NONE;
        for (uint32_t node = 0u; node < index->node_len; node++) {
            size_t at = cont_home(index->nodes[node].id, cap - 1u);
            while (slots[at] != 0u)
                at = (at + 1u) & (cap - 1u);
            slots[at] = node + 1u;
        }
        free(index->slots);
        index->slots = slots;
        index->slot_mask = cap - 1u;
    }
    if (!cont_room(&index->nodes, index->node_len, &index->node_cap,
                   sizeof(*index->nodes)))
        return CONT_NONE;
    uint32_t node = index->node_len++;
    index->nodes[node] = (ContNode){.id = id};
    size_t at = cont_home(id, index->slot_mask);
    while (index->slots[at] != 0u)
        at = (at + 1u) & index->slot_mask;
    index->slots[at] = node + 1u;
    *created = true;
    return node;
}

/* CHILD is held directly by PARENT.  An expression holding a term at
 * several ports links it once where the term's newest link is that one,
 * as it is unless another holder of the term was met in between; a second
 * link to one holder costs its bytes and changes no answer. */
static bool cont_link(struct SpaceContainment *index, uint32_t child,
                      uint32_t parent) {
    ContNode *node = &index->nodes[child];
    if (node->parents != 0u &&
        index->links[node->parents - 1u].parent == parent)
        return true;
    if (!cont_room(&index->links, index->link_len, &index->link_cap,
                   sizeof(*index->links)))
        return false;
    index->links[index->link_len] = (ContLink){parent, node->parents};
    index->nodes[child].parents = ++index->link_len;
    return true;
}

static bool cont_done(struct SpaceContainment *index, uint32_t node) {
    if (!cont_room(&index->done, index->done_len, &index->done_cap,
                   sizeof(*index->done)))
        return false;
    index->done[index->done_len++] = node;
    return true;
}

/* Take in the terms NODE, just made, reaches: each expression a path may
 * enter is linked from the terms at its ports, once.  A head is no port and
 * is not taken in. */
static bool cont_expand(struct SpaceContainment *index, uint32_t node) {
    const TermUniverse *universe = index->universe;
    size_t depth = 0u;
    CettaExprLen ports = 0u;
    if (!cetta_part_node_ports(universe, index->nodes[node].id, NULL, &ports) ||
        ports == 0u)
        return cont_done(index, node);
    for (;;) {
        /* Open NODE, whose ports are to be met. */
        if (depth == index->stack_cap) {
            size_t cap = index->stack_cap ? index->stack_cap * 2u : 64u;
            ContFrame *stack = cap <= SIZE_MAX / sizeof(*stack)
                ? realloc(index->stack, cap * sizeof(*stack)) : NULL;
            if (!stack)
                return false;
            index->stack = stack;
            index->stack_cap = cap;
        }
        index->stack[depth++] = (ContFrame){node, ports, 0u};
        bool opened = false;
        while (!opened) {
            ContFrame *frame = &index->stack[depth - 1u];
            if (frame->next == frame->ports) {
                if (!cont_done(index, frame->node))
                    return false;
                if (--depth == 0u)
                    return true;
                continue;
            }
            AtomId child_id = tu_child(universe, index->nodes[frame->node].id,
                                       ++frame->next);
            if (child_id == CETTA_ATOM_ID_NONE)
                continue;
            uint32_t parent = frame->node;
            bool created = false;
            uint32_t child = cont_node(index, child_id, &created);
            if (child == CONT_NONE || !cont_link(index, child, parent))
                return false;
            if (!created)
                continue;
            if (cetta_part_node_ports(universe, child_id, NULL, &ports) &&
                ports != 0u) {
                node = child;
                opened = true;
            } else if (!cont_done(index, child)) {
                return false;
            }
        }
    }
}

static void cont_stamp(struct SpaceContainment *index, const Space *s) {
    const TermUniverse *universe = s->native.universe;
    index->universe = universe;
    index->universe_instance = universe->instance_id;
    index->storage_epoch = universe->storage_epoch;
    index->collection_epoch = universe->collection_epoch;
    index->space_instance = space_instance_id(s);
}

static bool cont_stamped(const struct SpaceContainment *index, const Space *s) {
    const TermUniverse *universe = s->native.universe;
    return index->universe == universe &&
           index->universe_instance == universe->instance_id &&
           index->storage_epoch == universe->storage_epoch &&
           index->collection_epoch == universe->collection_epoch &&
           index->space_instance == space_instance_id(s);
}

/* Forget everything but the storage. */
static void cont_reset(struct SpaceContainment *index, const Space *s) {
    if (index->slots)
        memset(index->slots, 0, (index->slot_mask + 1u) * sizeof(*index->slots));
    index->node_len = 0u;
    index->link_len = 0u;
    index->done_len = 0u;
    index->root_len = 0u;
    index->roots_generation = 1u;
    index->roots_valid = false;
    index->roots_synced = 0u;
    index->query = 0u;
    index->keyed = 0u;
    index->by_key_len = 0u;
    index->keys_refused = false;
    index->headed = 0u;
    index->by_head_len = 0u;
    index->sealed_len = 0u;
    index->builds++;
    cont_stamp(index, s);
}

/* Read the positions of the occurrences [FROM, TO) of S's logical sequence,
 * taking in the atoms the index has not met. */
static bool cont_read_positions(struct SpaceContainment *index, Space *s,
                                CettaIndex from, CettaIndex to) {
    for (CettaIndex position = from; position < to; position++) {
        AtomId id = space_get_atom_id_at64(s, position);
        if (id == CETTA_ATOM_ID_NONE)
            continue;
        bool created = false;
        uint32_t node = cont_node(index, id, &created);
        if (node == CONT_NONE || (created && !cont_expand(index, node)))
            return false;
        if (!cont_room(&index->roots, index->root_len, &index->root_cap,
                       sizeof(*index->roots)))
            return false;
        ContNode *entry = &index->nodes[node];
        if (entry->roots_generation != index->roots_generation) {
            entry->roots_generation = index->roots_generation;
            entry->roots = 0u;
        }
        index->roots[index->root_len] = (ContRoot){position, entry->roots};
        entry->roots = ++index->root_len;
        index->position_reads++;
    }
    return true;
}

/* The space's index, brought up to the space as it stands; NULL when memory
 * ran out, the space then keeping none. */
static struct SpaceContainment *cont_ensure(Space *s) {
    struct SpaceContainment *index = s->containment;
    if (!index) {
        index = calloc(1u, sizeof(*index));
        if (!index)
            return NULL;
        s->containment = index;
        cont_reset(index, s);
    }
    uint64_t revision = space_revision(s);
    uint64_t prefix_epoch = space_own_prefix_epoch(s);
    CettaIndex imported = space_imported_length(s);
    CettaCount length = space_length64(s);
    /* An overlay reads a base whose changes do not advance its own
     * revision: its positions are read at every query. */
    bool current = index->roots_valid && !s->overlay_base &&
        index->roots_revision == revision;
    if (!cont_stamped(index, s) ||
        (!current && index->roots_valid && cont_reference_policy()))
        cont_reset(index, s);
    else if (current)
        return index;
    else if (index->roots_valid)
        index->extensions++;
    /* Every occurrence, the imported prefix's too: a read of parts meets
     * them (space_parts_candidates), where the containment queries answer
     * the space's own. */
    CettaIndex from = 0u;
    if (index->roots_valid && !s->overlay_base &&
        index->roots_prefix_epoch == prefix_epoch &&
        index->roots_imported == imported && index->roots_synced <= length) {
        /* Appends alone: the positions read stand, and the new occurrences
         * follow them. */
        from = index->roots_synced;
    } else {
        index->root_len = 0u;
        if (++index->roots_generation == 0u) {
            for (uint32_t node = 0u; node < index->node_len; node++)
                index->nodes[node].roots_generation = 0u;
            index->roots_generation = 1u;
        }
    }
    index->roots_valid = false;
    if (!cont_read_positions(index, s, from, length)) {
        space_containment_free(index);
        s->containment = NULL;
        return NULL;
    }
    index->roots_valid = true;
    index->roots_revision = revision;
    index->roots_prefix_epoch = prefix_epoch;
    index->roots_synced = length;
    index->roots_imported = imported;
    return index;
}

static int cont_position_compare(const void *left, const void *right) {
    CettaIndex a = *(const CettaIndex *)left, b = *(const CettaIndex *)right;
    return (a > b) - (a < b);
}

/* The positions of the occurrences whose atom is one of the COUNT nodes
 * STARTS or holds one: every expression above them is visited once. */
static bool cont_collect(struct SpaceContainment *index, uint32_t *starts,
                         size_t count, CettaIndex **positions_out,
                         CettaCount *count_out) {
    if (++index->query == 0u) {
        for (uint32_t node = 0u; node < index->node_len; node++)
            index->nodes[node].stamp = 0u;
        index->query = 1u;
    }
    uint32_t *pending = NULL;
    size_t pending_len = 0u, pending_cap = 0u;
    CettaIndex *positions = NULL;
    CettaCount found = 0u, cap = 0u;
    bool ok = true;
    for (size_t i = 0u; ok && i <= count; i++) {
        if (i < count) {
            if (index->nodes[starts[i]].stamp == index->query)
                continue;
            index->nodes[starts[i]].stamp = index->query;
            if (pending_len == pending_cap) {
                size_t next = pending_cap ? pending_cap * 2u : 64u;
                uint32_t *grown = realloc(pending, next * sizeof(*pending));
                if (!grown) {
                    ok = false;
                    break;
                }
                pending = grown;
                pending_cap = next;
            }
            pending[pending_len++] = starts[i];
            continue;
        }
        while (ok && pending_len != 0u) {
            const ContNode *node = &index->nodes[pending[--pending_len]];
            if (node->roots_generation == index->roots_generation) {
                for (uint32_t at = node->roots; ok && at != 0u;
                     at = index->roots[at - 1u].next) {
                    if (found == cap) {
                        CettaCount next = cap ? cap * 2u : 16u;
                        CettaIndex *grown =
                            realloc(positions, (size_t)next * sizeof(*positions));
                        if (!grown) {
                            ok = false;
                            break;
                        }
                        positions = grown;
                        cap = next;
                    }
                    positions[found++] = index->roots[at - 1u].position;
                }
            }
            for (uint32_t at = node->parents; ok && at != 0u;
                 at = index->links[at - 1u].next) {
                uint32_t parent = index->links[at - 1u].parent;
                if (index->nodes[parent].stamp == index->query)
                    continue;
                index->nodes[parent].stamp = index->query;
                if (pending_len == pending_cap) {
                    size_t next = pending_cap ? pending_cap * 2u : 64u;
                    uint32_t *grown = realloc(pending, next * sizeof(*pending));
                    if (!grown) {
                        ok = false;
                        break;
                    }
                    pending = grown;
                    pending_cap = next;
                }
                pending[pending_len++] = parent;
            }
        }
    }
    free(pending);
    if (!ok) {
        free(positions);
        return false;
    }
    if (found > 1u)
        qsort(positions, (size_t)found, sizeof(*positions),
              cont_position_compare);
    *positions_out = positions;
    *count_out = found;
    return true;
}

/* POSITIONS, ascending, without those of the imported prefix: the space's
 * own occurrences, which the containment queries answer. */
static void cont_own_only(const Space *s, CettaIndex *positions,
                          CettaCount *count) {
    CettaIndex imported = space_imported_length(s);
    CettaCount low = 0u, high = *count;
    if (imported == 0u || high == 0u || positions[0] >= imported)
        return;
    while (low < high) {
        CettaCount middle = low + (high - low) / 2u;
        if (positions[middle] < imported)
            low = middle + 1u;
        else
            high = middle;
    }
    memmove(positions, positions + low,
            (size_t)(*count - low) * sizeof(*positions));
    *count -= low;
}

bool space_containing(Space *s, AtomId part, CettaIndex **positions_out,
                      CettaCount *count_out) {
    if (positions_out)
        *positions_out = NULL;
    if (count_out)
        *count_out = 0u;
    if (!positions_out || !count_out)
        return false;
    if (!s || !s->native.universe || part == CETTA_ATOM_ID_NONE)
        return true;
    /* A fact a relation keeps is an occurrence with no term of its own:
     * the relations give their facts back first, as for any reader of
     * positions. */
    space_dense_settle(s, SYMBOL_ID_NONE);
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, s);
    SPACE_MAINTAIN(maintenance, s);
    struct SpaceContainment *index = cont_ensure(s);
    if (!index)
        return false;
    uint32_t start = cont_find(index, part);
    if (start == CONT_NONE)
        return true;
    if (!cont_collect(index, &start, 1u, positions_out, count_out))
        return false;
    cont_own_only(s, *positions_out, count_out);
    return true;
}

/* ── Keys, for a query by equality ───────────────────────────────────────── */

static int cont_keyed_compare(const void *left, const void *right) {
    const ContKeyed *a = left, *b = right;
    return a->key < b->key ? -1 : a->key > b->key ? 1
        : a->node < b->node ? -1 : a->node > b->node ? 1 : 0;
}

/* The key of the node NODE, whose port children are keyed: an expression a
 * path may enter folds its head's key, the equality's own, and its port
 * children's; any other term has the equality's own. */
static bool cont_node_key(struct SpaceContainment *index,
                          const CettaTermEquality *equality, uint32_t node,
                          uint64_t *key_out) {
    const TermUniverse *universe = index->universe;
    AtomId id = index->nodes[node].id;
    const CettaTermHdr *header = NULL;
    CettaExprLen ports = 0u;
    if (!cetta_part_node_ports(universe, id, &header, &ports))
        return equality->key(universe, id, key_out);
    uint64_t head = 0u;
    if (!equality->key(universe, tu_child_from_header(universe, header, 0u),
                       &head))
        return false;
    uint64_t h = cetta_term_key_step(cetta_term_key_expression(ports + 1u), head);
    for (CettaExprIndex port = 0u; port < ports; port++) {
        uint32_t at =
            cont_find(index, cetta_part_port_child(universe, header, port));
        if (at == CONT_NONE)
            return false;
        h = cetta_term_key_step(h, index->keys[at]);
    }
    *key_out = h;
    return true;
}

/* Key the nodes met since the keys were last brought up, and order them. */
static bool cont_keys_ensure(struct SpaceContainment *index,
                             const CettaTermEquality *equality) {
    if (index->key_function != equality->key) {
        index->key_function = equality->key;
        index->keyed = 0u;
        index->by_key_len = 0u;
        index->keys_refused = false;
    }
    if (index->keys_refused || index->keyed == index->done_len)
        return true;
    if (index->key_cap < index->node_len) {
        uint64_t *keys = realloc(index->keys,
                                 (size_t)index->node_cap * sizeof(*keys));
        if (!keys)
            return false;
        index->keys = keys;
        index->key_cap = index->node_cap;
    }
    if (index->by_key_cap < index->done_len) {
        ContKeyed *by_key = realloc(index->by_key,
                                    (size_t)index->node_cap * sizeof(*by_key));
        if (!by_key)
            return false;
        index->by_key = by_key;
        index->by_key_cap = index->node_cap;
    }
    for (; index->keyed < index->done_len; index->keyed++) {
        uint32_t node = index->done[index->keyed];
        uint64_t key = 0u;
        if (!cont_node_key(index, equality, node, &key)) {
            /* A term the equality gives no key: every node is offered, and
             * `equal` decides. */
            index->keys_refused = true;
            return true;
        }
        index->keys[node] = key;
        index->by_key[index->by_key_len++] = (ContKeyed){key, node};
    }
    qsort(index->by_key, index->by_key_len, sizeof(*index->by_key),
          cont_keyed_compare);
    return true;
}

/* The key of TERM as cont_node_key gives a node's: 1 with *KEY_OUT set, 0
 * where the equality gives a part of it no key, -1 when memory ran out or
 * the term nests deeper than the walk follows. */
static int cont_term_key(struct SpaceContainment *index,
                         const CettaTermEquality *equality, AtomId term,
                         uint32_t depth, uint64_t *key_out) {
    const TermUniverse *universe = index->universe;
    uint32_t node = cont_find(index, term);
    if (node != CONT_NONE) {
        *key_out = index->keys[node];
        return 1;
    }
    const CettaTermHdr *header = NULL;
    CettaExprLen ports = 0u;
    if (!cetta_part_node_ports(universe, term, &header, &ports))
        return equality->key(universe, term, key_out) ? 1 : 0;
    if (depth >= 4096u)
        return -1;
    uint64_t head = 0u;
    if (!equality->key(universe, tu_child(universe, term, 0u), &head))
        return 0;
    uint64_t h = cetta_term_key_step(cetta_term_key_expression(ports + 1u), head);
    for (CettaExprIndex port = 0u; port < ports; port++) {
        uint64_t key = 0u;
        int keyed = cont_term_key(index, equality,
                                  tu_child(universe, term, port + 1u),
                                  depth + 1u, &key);
        if (keyed != 1)
            return keyed;
        h = cetta_term_key_step(h, key);
    }
    *key_out = h;
    return 1;
}

bool space_containing_equal(Space *s, const CettaTermEquality *equality,
                            AtomId part, CettaIndex **positions_out,
                            CettaCount *count_out) {
    if (positions_out)
        *positions_out = NULL;
    if (count_out)
        *count_out = 0u;
    if (!positions_out || !count_out || !equality)
        return false;
    if (!s || !s->native.universe || part == CETTA_ATOM_ID_NONE)
        return true;
    const TermUniverse *universe = s->native.universe;
    if (equality->identity(universe, part))
        return space_containing(s, part, positions_out, count_out);
    space_dense_settle(s, SYMBOL_ID_NONE);
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, s);
    SPACE_MAINTAIN(maintenance, s);
    struct SpaceContainment *index = cont_ensure(s);
    if (!index || !cont_keys_ensure(index, equality))
        return false;
    /* The nodes equal to PART: those sharing its key, each compared; every
     * node where no key is to be had. */
    uint64_t key = 0u;
    int keyed = index->keys_refused
        ? 0 : cont_term_key(index, equality, part, 0u, &key);
    uint32_t first = 0u, last = keyed == 1 ? index->by_key_len : index->node_len;
    if (keyed == 1) {
        uint32_t low = 0u, high = index->by_key_len;
        while (low < high) {
            uint32_t middle = low + (high - low) / 2u;
            if (index->by_key[middle].key < key)
                low = middle + 1u;
            else
                high = middle;
        }
        first = low;
    }
    uint32_t *starts = NULL;
    size_t start_len = 0u, start_cap = 0u;
    bool ok = true;
    for (uint32_t at = first; ok && at < last; at++) {
        if (keyed == 1 && index->by_key[at].key != key)
            break;
        uint32_t node = keyed == 1 ? index->by_key[at].node : at;
        if (!equality->equal(universe, index->nodes[node].id, part))
            continue;
        if (start_len == start_cap) {
            size_t next = start_cap ? start_cap * 2u : 8u;
            uint32_t *grown = realloc(starts, next * sizeof(*starts));
            if (!grown) {
                ok = false;
                break;
            }
            starts = grown;
            start_cap = next;
        }
        starts[start_len++] = node;
    }
    if (ok && start_len != 0u) {
        ok = cont_collect(index, starts, start_len, positions_out, count_out);
        if (ok)
            cont_own_only(s, *positions_out, count_out);
    }
    free(starts);
    return ok;
}

/* ── Candidates of a read of parts ───────────────────────────────────────── */

/* Whether a match may meet the node ID by what the index does not know of
 * it: a term a path does not enter though it is no leaf, an atom kept whole
 * (no record: an opaque value or an atom holding one) or a carrier, whose
 * logical shape is not its encoding. */
static bool cont_sealed(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *header = tu_hdr(universe, id);
    if (!header)
        return true;
    if (header->tag != ATOM_EXPR ||
        (header->aux32 & CETTA_TERM_HDR_DATA_MASK) == 0u)
        return false;
    return !cetta_part_node_ports(universe, id, NULL, NULL);
}

/* Take in the heads and the sealed nodes of the nodes met since. */
static bool cont_heads_ensure(struct SpaceContainment *index) {
    if (index->headed == index->done_len)
        return true;
    const TermUniverse *universe = index->universe;
    uint32_t sorted = index->by_head_len;
    for (; index->headed < index->done_len; index->headed++) {
        uint32_t node = index->done[index->headed];
        AtomId id = index->nodes[node].id;
        const CettaTermHdr *header = NULL;
        if (cetta_part_node_ports(universe, id, &header, NULL)) {
            if (!cont_room(&index->by_head, index->by_head_len,
                           &index->by_head_cap, sizeof(*index->by_head)))
                return false;
            index->by_head[index->by_head_len++] = (ContKeyed){
                tu_child_from_header(universe, header, 0u), node};
        } else if (cont_sealed(universe, id)) {
            if (!cont_room(&index->sealed, index->sealed_len,
                           &index->sealed_cap, sizeof(*index->sealed)))
                return false;
            index->sealed[index->sealed_len++] = node;
        }
    }
    if (index->by_head_len != sorted)
        qsort(index->by_head, index->by_head_len, sizeof(*index->by_head),
              cont_keyed_compare);
    return true;
}

bool space_parts_candidates(Space *s, AtomId key, bool headed,
                            CettaIndex **positions_out, CettaCount *count_out) {
    if (positions_out)
        *positions_out = NULL;
    if (count_out)
        *count_out = 0u;
    if (!positions_out || !count_out)
        return false;
    if (!s || !s->native.universe)
        return true;
    space_dense_settle(s, SYMBOL_ID_NONE);
    CETTA_SCOPED_SPACE_OBSERVE(shared_read, s);
    SPACE_MAINTAIN(maintenance, s);
    struct SpaceContainment *index = cont_ensure(s);
    if (!index || !cont_heads_ensure(index))
        return false;
    /* The starts: the key's node, or the expressions headed by the key,
     * and the sealed nodes. */
    uint32_t first = 0u, last = 0u;
    if (key != CETTA_ATOM_ID_NONE && headed) {
        uint32_t low = 0u, high = index->by_head_len;
        while (low < high) {
            uint32_t middle = low + (high - low) / 2u;
            if (index->by_head[middle].key < key)
                low = middle + 1u;
            else
                high = middle;
        }
        first = last = low;
        while (last < index->by_head_len && index->by_head[last].key == key)
            last++;
    }
    uint32_t node = key == CETTA_ATOM_ID_NONE || headed
        ? CONT_NONE : cont_find(index, key);
    size_t count = (size_t)(last - first) + (node != CONT_NONE ? 1u : 0u) +
                   index->sealed_len;
    if (count == 0u)
        return true;
    uint32_t *starts = malloc(count * sizeof(*starts));
    if (!starts)
        return false;
    size_t len = 0u;
    for (uint32_t at = first; at < last; at++)
        starts[len++] = index->by_head[at].node;
    if (node != CONT_NONE)
        starts[len++] = node;
    for (uint32_t at = 0u; at < index->sealed_len; at++)
        starts[len++] = index->sealed[at];
    bool ok = cont_collect(index, starts, len, positions_out, count_out);
    free(starts);
    return ok;
}

void space_containment_info(const Space *s, SpaceContainmentInfo *info) {
    if (!info)
        return;
    *info = (SpaceContainmentInfo){0};
    const struct SpaceContainment *index = s ? s->containment : NULL;
    if (!index)
        return;
    info->nodes = index->node_len;
    info->links = index->link_len;
    info->occurrences = index->root_len;
    info->bytes = sizeof(*index) +
        (uint64_t)index->node_cap * sizeof(*index->nodes) +
        (index->slots ? (uint64_t)(index->slot_mask + 1u) * sizeof(*index->slots) : 0u) +
        (uint64_t)index->link_cap * sizeof(*index->links) +
        (uint64_t)index->done_cap * sizeof(*index->done) +
        (uint64_t)index->root_cap * sizeof(*index->roots) +
        (uint64_t)index->key_cap * sizeof(*index->keys) +
        (uint64_t)index->by_key_cap * sizeof(*index->by_key) +
        (uint64_t)index->by_head_cap * sizeof(*index->by_head) +
        (uint64_t)index->sealed_cap * sizeof(*index->sealed) +
        (uint64_t)index->stack_cap * sizeof(*index->stack);
    info->builds = index->builds;
    info->extensions = index->extensions;
    info->position_reads = index->position_reads;
}
