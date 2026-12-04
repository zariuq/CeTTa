#include "term_parts.h"

#include <stdlib.h>
#include <string.h>

const char *cetta_part_status_name(CettaPartStatus status) {
    switch (status) {
    case CETTA_PART_OK:
        return "ok";
    case CETTA_PART_ABSENT:
        return "absent";
    case CETTA_PART_WHOLE:
        return "whole";
    case CETTA_PART_COMPARABLE:
        return "comparable";
    case CETTA_PART_STORAGE:
        return "storage";
    }
    return "unknown";
}

bool cetta_part_paths_apart(CettaPartPath left, CettaPartPath right) {
    size_t common = left.length < right.length ? left.length : right.length;
    for (size_t i = 0u; i < common; i++)
        if (left.ports[i] != right.ports[i])
            return true;
    return false;
}

static bool part_path_given(CettaPartPath path) {
    return path.length == 0u || path.ports != NULL;
}

/* Whether ID names a term of the universe: a record, or an atom kept as its
 * image. */
static bool part_names_term(const TermUniverse *universe, AtomId id) {
    return id != CETTA_ATOM_ID_NONE &&
           (tu_hdr(universe, id) || term_universe_peek_atom(universe, id));
}

bool cetta_part_node_ports(const TermUniverse *universe, AtomId node,
                           const CettaTermHdr **header_out,
                           CettaExprLen *ports_out) {
    const CettaTermHdr *header = tu_hdr(universe, node);
    if (!header || header->tag != ATOM_EXPR)
        return false;
    CettaExprLen length =
        (CettaExprLen)(header->aux32 & CETTA_TERM_HDR_DATA_MASK);
    if (length == 0u || !tu_plain_expr(universe, node, header))
        return false;
    if (header_out)
        *header_out = header;
    if (ports_out)
        *ports_out = length - 1u;
    return true;
}

/* One step of a path: the child of NODE at PORT, or why there is none. */
static CettaPartStatus part_step(const TermUniverse *universe, AtomId node,
                                 CettaExprIndex port, AtomId *child_out) {
    const CettaTermHdr *header = tu_hdr(universe, node);
    if (!header)
        return term_universe_peek_atom(universe, node) ? CETTA_PART_WHOLE
                                                       : CETTA_PART_ABSENT;
    if (header->tag != ATOM_EXPR)
        return CETTA_PART_ABSENT;
    CettaExprLen length =
        (CettaExprLen)(header->aux32 & CETTA_TERM_HDR_DATA_MASK);
    if (length == 0u)
        return CETTA_PART_ABSENT;
    if (!tu_plain_expr(universe, node, header))
        return CETTA_PART_WHOLE;
    if (port >= length - 1u)
        return CETTA_PART_ABSENT;
    AtomId child = cetta_part_port_child(universe, header, port);
    if (child == CETTA_ATOM_ID_NONE)
        return CETTA_PART_ABSENT;
    *child_out = child;
    return CETTA_PART_OK;
}

CettaPartStatus cetta_part_at(const TermUniverse *universe, AtomId term,
                              CettaPartPath path, AtomId *part_out) {
    if (part_out)
        *part_out = CETTA_ATOM_ID_NONE;
    if (!universe || !part_out || !part_path_given(path) ||
        !part_names_term(universe, term))
        return CETTA_PART_ABSENT;
    AtomId node = term;
    for (size_t i = 0u; i < path.length; i++) {
        CettaPartStatus status =
            part_step(universe, node, path.ports[i], &node);
        if (status != CETTA_PART_OK)
            return status;
    }
    *part_out = node;
    return CETTA_PART_OK;
}

/* The version of the expression NODE with CHILDREN, LENGTH of them, for its
 * elements: interned, and still an expression a path may enter. */
static CettaPartStatus part_intern_version(TermUniverse *universe,
                                           const AtomId *children,
                                           CettaExprLen length,
                                           AtomId *version_out) {
    AtomId version = tu_expr_from_ids(universe, children, length);
    if (version == CETTA_ATOM_ID_NONE)
        return CETTA_PART_STORAGE;
    if (!cetta_part_node_ports(universe, version, NULL, NULL))
        return CETTA_PART_WHOLE;
    *version_out = version;
    return CETTA_PART_OK;
}

/* Whether REPLACEMENT may stand below the root of a version: a term with a
 * record. */
static CettaPartStatus part_replacement_status(const TermUniverse *universe,
                                               AtomId replacement) {
    if (tu_hdr(universe, replacement))
        return CETTA_PART_OK;
    return part_names_term(universe, replacement) ? CETTA_PART_WHOLE
                                                  : CETTA_PART_ABSENT;
}

CettaPartStatus cetta_part_edit(TermUniverse *universe, AtomId term,
                                CettaPartPath path, AtomId replacement,
                                AtomId *version_out) {
    if (version_out)
        *version_out = CETTA_ATOM_ID_NONE;
    if (!universe || !version_out || !part_path_given(path) ||
        !part_names_term(universe, term) ||
        !part_names_term(universe, replacement))
        return CETTA_PART_ABSENT;
    if (path.length == 0u) {
        *version_out = replacement;
        return CETTA_PART_OK;
    }
    /* The expressions on the path, outermost first, and the longest of
     * them: nothing is stored until the whole path is known to exist. */
    AtomId inline_nodes[32];
    AtomId *nodes = path.length <= 32u
        ? inline_nodes : malloc(path.length * sizeof(*nodes));
    if (!nodes)
        return CETTA_PART_STORAGE;
    CettaPartStatus status = CETTA_PART_OK;
    CettaExprLen longest = 0u;
    AtomId node = term;
    for (size_t i = 0u; status == CETTA_PART_OK && i < path.length; i++) {
        nodes[i] = node;
        status = part_step(universe, node, path.ports[i], &node);
        if (status == CETTA_PART_OK) {
            CettaExprLen length = tu_arity(universe, nodes[i]);
            if (length > longest)
                longest = length;
        }
    }
    if (status == CETTA_PART_OK)
        status = part_replacement_status(universe, replacement);
    AtomId inline_children[16];
    AtomId *children = inline_children;
    if (status == CETTA_PART_OK && longest > 16u) {
        children = longest <= SIZE_MAX / sizeof(*children)
            ? malloc((size_t)longest * sizeof(*children)) : NULL;
        if (!children)
            status = CETTA_PART_STORAGE;
    }
    if (status == CETTA_PART_OK) {
        /* The versions made on the way up are held by nothing yet. */
        term_universe_collection_inhibit_enter(universe);
        AtomId version = replacement;
        for (size_t i = path.length; status == CETTA_PART_OK && i-- > 0u;) {
            const CettaTermHdr *header = tu_hdr(universe, nodes[i]);
            CettaExprLen length =
                (CettaExprLen)(header->aux32 & CETTA_TERM_HDR_DATA_MASK);
            for (CettaExprIndex child = 0u; child < length; child++)
                children[child] =
                    tu_child_from_header(universe, header, child);
            children[path.ports[i] + 1u] = version;
            status = part_intern_version(universe, children, length, &version);
        }
        term_universe_collection_inhibit_leave(universe);
        if (status == CETTA_PART_OK)
            *version_out = version;
    }
    if (children != inline_children)
        free(children);
    if (nodes != inline_nodes)
        free(nodes);
    return status;
}

/* ── A batch ─────────────────────────────────────────────────────────────── */

typedef struct {
    CettaPartPath path;
    AtomId replacement;
} PartWrite;

static int part_write_compare(const void *left, const void *right) {
    const PartWrite *a = left, *b = right;
    size_t common = a->path.length < b->path.length ? a->path.length
                                                    : b->path.length;
    for (size_t i = 0u; i < common; i++) {
        if (a->path.ports[i] != b->path.ports[i])
            return a->path.ports[i] < b->path.ports[i] ? -1 : 1;
    }
    return a->path.length < b->path.length ? -1
        : a->path.length > b->path.length ? 1 : 0;
}

/* An expression being rebuilt: its elements, the replaced ones written in,
 * and the port of the element the frame above it rebuilds. */
typedef struct {
    AtomId node;
    CettaExprLen length;
    AtomId *children;
    CettaExprIndex open;
} PartFrame;

static CettaPartStatus part_frame_open(const TermUniverse *universe,
                                       PartFrame *frame, AtomId node) {
    const CettaTermHdr *header = tu_hdr(universe, node);
    CettaExprLen length =
        (CettaExprLen)(header->aux32 & CETTA_TERM_HDR_DATA_MASK);
    if (length > SIZE_MAX / sizeof(*frame->children))
        return CETTA_PART_STORAGE;
    frame->children = malloc((size_t)length * sizeof(*frame->children));
    if (!frame->children)
        return CETTA_PART_STORAGE;
    for (CettaExprIndex child = 0u; child < length; child++)
        frame->children[child] = tu_child_from_header(universe, header, child);
    frame->node = node;
    frame->length = length;
    frame->open = 0u;
    return CETTA_PART_OK;
}

CettaPartStatus cetta_part_edit_batch(TermUniverse *universe, AtomId term,
                                      const CettaPartEdit *edits, size_t count,
                                      AtomId *version_out) {
    if (version_out)
        *version_out = CETTA_ATOM_ID_NONE;
    if (!universe || !version_out || (count && !edits) ||
        !part_names_term(universe, term))
        return CETTA_PART_ABSENT;
    if (count == 0u) {
        *version_out = term;
        return CETTA_PART_OK;
    }
    if (count == 1u)
        return cetta_part_edit(universe, term, edits[0].path,
                               edits[0].replacement, version_out);
    if (count > SIZE_MAX / sizeof(PartWrite))
        return CETTA_PART_STORAGE;
    PartWrite *writes = malloc(count * sizeof(*writes));
    if (!writes)
        return CETTA_PART_STORAGE;
    /* The writes in the order of their paths: a path that begins another
     * then stands just before one it begins, and the versions are built in
     * one walk, whatever order the batch gave. */
    CettaPartStatus status = CETTA_PART_OK;
    size_t deepest = 0u;
    for (size_t i = 0u; status == CETTA_PART_OK && i < count; i++) {
        if (!part_path_given(edits[i].path) ||
            !part_names_term(universe, edits[i].replacement))
            status = CETTA_PART_ABSENT;
        writes[i] = (PartWrite){edits[i].path, edits[i].replacement};
        if (edits[i].path.length > deepest)
            deepest = edits[i].path.length;
    }
    if (status == CETTA_PART_OK)
        qsort(writes, count, sizeof(*writes), part_write_compare);
    for (size_t i = 1u; status == CETTA_PART_OK && i < count; i++)
        if (!cetta_part_paths_apart(writes[i - 1u].path, writes[i].path))
            status = CETTA_PART_COMPARABLE;
    /* Every path exists and every replacement may stand below the root,
     * before anything is stored.  Paths that are apart are not empty. */
    for (size_t i = 0u; status == CETTA_PART_OK && i < count; i++) {
        AtomId part = CETTA_ATOM_ID_NONE;
        status = cetta_part_at(universe, term, writes[i].path, &part);
        if (status == CETTA_PART_OK)
            status = part_replacement_status(universe, writes[i].replacement);
    }
    PartFrame *frames = NULL;
    if (status == CETTA_PART_OK) {
        frames = deepest <= SIZE_MAX / sizeof(*frames)
            ? calloc(deepest, sizeof(*frames)) : NULL;
        if (!frames)
            status = CETTA_PART_STORAGE;
    }
    size_t depth = 0u;
    if (status == CETTA_PART_OK) {
        term_universe_collection_inhibit_enter(universe);
        const CettaPartPath *before = NULL;
        for (size_t i = 0u; status == CETTA_PART_OK && i <= count; i++) {
            /* The frames this write shares with the one before it: those of
             * the ports they have in common.  The rest are closed, each
             * interned once, into the frame below.  After the last write
             * every frame is closed. */
            const CettaPartPath *path = i < count ? &writes[i].path : NULL;
            size_t common = 0u;
            if (path && before)
                while (common < path->length && common < before->length &&
                       path->ports[common] == before->ports[common])
                    common++;
            size_t keep = path && before ? common + 1u : 0u;
            while (status == CETTA_PART_OK && depth > keep) {
                PartFrame *frame = &frames[depth - 1u];
                AtomId version = CETTA_ATOM_ID_NONE;
                status = part_intern_version(universe, frame->children,
                                             frame->length, &version);
                free(frame->children);
                frame->children = NULL;
                depth--;
                if (status != CETTA_PART_OK)
                    break;
                if (depth == 0u)
                    *version_out = version;
                else
                    frames[depth - 1u].children[frames[depth - 1u].open + 1u] =
                        version;
            }
            if (status != CETTA_PART_OK || !path)
                break;
            /* Open the frames below the shared ones, each on the element
             * TERM holds at its port: no earlier write replaced it, the
             * paths being apart. */
            while (status == CETTA_PART_OK && depth < path->length) {
                AtomId node = term;
                if (depth != 0u) {
                    PartFrame *below = &frames[depth - 1u];
                    below->open = path->ports[depth - 1u];
                    node = tu_child(universe, below->node, below->open + 1u);
                }
                status = part_frame_open(universe, &frames[depth], node);
                if (status == CETTA_PART_OK)
                    depth++;
            }
            if (status == CETTA_PART_OK) {
                PartFrame *last = &frames[path->length - 1u];
                last->open = path->ports[path->length - 1u];
                last->children[last->open + 1u] = writes[i].replacement;
            }
            before = path;
        }
        term_universe_collection_inhibit_leave(universe);
    }
    while (depth > 0u)
        free(frames[--depth].children);
    free(frames);
    free(writes);
    if (status != CETTA_PART_OK)
        *version_out = CETTA_ATOM_ID_NONE;
    return status;
}

/* ── Path counts ─────────────────────────────────────────────────────────── */

static CettaPartPathCount part_count_add(CettaPartPathCount left,
                                         CettaPartPathCount right) {
    if (left.overflow || right.overflow ||
        left.paths > UINT64_MAX - right.paths)
        return (CettaPartPathCount){UINT64_MAX, true};
    return (CettaPartPathCount){left.paths + right.paths, false};
}

/* The counts of the nodes visited, by id: open addressing,
 * CETTA_ATOM_ID_NONE empty. */
typedef struct {
    AtomId id;
    CettaPartPathCount count;
} PartCountSlot;

typedef struct {
    PartCountSlot *slots;
    size_t mask;
    size_t used;
} PartCounts;

static size_t part_count_home(AtomId id, size_t mask) {
    return (size_t)((id * UINT64_C(0x9e3779b97f4a7c15)) >> 20) & mask;
}

static const PartCountSlot *part_counts_find(const PartCounts *counts,
                                             AtomId id) {
    if (!counts->slots)
        return NULL;
    for (size_t at = part_count_home(id, counts->mask);;
         at = (at + 1u) & counts->mask) {
        const PartCountSlot *slot = &counts->slots[at];
        if (slot->id == CETTA_ATOM_ID_NONE)
            return NULL;
        if (slot->id == id)
            return slot;
    }
}

static bool part_counts_put(PartCounts *counts, AtomId id,
                            CettaPartPathCount count) {
    if (!counts->slots || (counts->used + 1u) * 2u > counts->mask + 1u) {
        size_t cap = counts->slots ? (counts->mask + 1u) * 2u : 64u;
        if (cap > SIZE_MAX / sizeof(*counts->slots))
            return false;
        PartCountSlot *slots = malloc(cap * sizeof(*slots));
        if (!slots)
            return false;
        for (size_t i = 0u; i < cap; i++)
            slots[i].id = CETTA_ATOM_ID_NONE;
        for (size_t i = 0u; counts->slots && i <= counts->mask; i++) {
            if (counts->slots[i].id == CETTA_ATOM_ID_NONE)
                continue;
            size_t at = part_count_home(counts->slots[i].id, cap - 1u);
            while (slots[at].id != CETTA_ATOM_ID_NONE)
                at = (at + 1u) & (cap - 1u);
            slots[at] = counts->slots[i];
        }
        free(counts->slots);
        counts->slots = slots;
        counts->mask = cap - 1u;
    }
    size_t at = part_count_home(id, counts->mask);
    while (counts->slots[at].id != CETTA_ATOM_ID_NONE)
        at = (at + 1u) & counts->mask;
    counts->slots[at] = (PartCountSlot){id, count};
    counts->used++;
    return true;
}

/* An expression whose ports are being counted. */
typedef struct {
    AtomId node;
    CettaExprLen ports;
    CettaExprIndex next;
    CettaPartPathCount sum;
} PartCountFrame;

typedef struct {
    const TermUniverse *universe;
    /* NULL: PART itself; otherwise every node it holds equal to PART. */
    const CettaTermEquality *equality;
    AtomId part;
} PartTarget;

static bool part_count_run(const PartTarget *target, AtomId term,
                           CettaPartPathCount *count_out) {
    const TermUniverse *universe = target->universe;
    PartCounts counts = {0};
    PartCountFrame *stack = NULL;
    size_t depth = 0u, cap = 0u;
    CettaPartPathCount result = {0u, false};
    bool ok = true;
    AtomId node = term;
    for (;;) {
        /* The count of NODE: one where it is the target, its kept count
         * where it has been visited, nothing where no path enters it or it
         * has no port, and otherwise the sum over its ports, taken by a
         * frame. */
        CettaPartPathCount count = {0u, false};
        bool known = true;
        const PartCountSlot *kept = NULL;
        CettaExprLen ports = 0u;
        if (node == CETTA_ATOM_ID_NONE) {
            /* No term: no path. */
        } else if (!target->equality && node == target->part) {
            count.paths = 1u;
        } else if ((kept = part_counts_find(&counts, node))) {
            count = kept->count;
        } else if (target->equality &&
                   target->equality->equal(universe, node, target->part)) {
            count.paths = 1u;
            ok = part_counts_put(&counts, node, count);
        } else if (!cetta_part_node_ports(universe, node, NULL, &ports) ||
                   ports == 0u) {
            ok = part_counts_put(&counts, node, count);
        } else {
            known = false;
            if (depth == cap) {
                size_t next = cap ? cap * 2u : 32u;
                PartCountFrame *grown = next <= SIZE_MAX / sizeof(*stack)
                    ? realloc(stack, next * sizeof(*stack)) : NULL;
                if (!grown) {
                    ok = false;
                } else {
                    stack = grown;
                    cap = next;
                }
            }
            if (ok)
                stack[depth++] = (PartCountFrame){node, ports, 0u, {0u, false}};
        }
        if (!ok)
            break;
        /* A known count goes to the frame that asked for it; a frame whose
         * ports are all counted is kept, and its count goes on up. */
        while (known) {
            if (depth == 0u) {
                result = count;
                goto done;
            }
            PartCountFrame *frame = &stack[depth - 1u];
            frame->sum = part_count_add(frame->sum, count);
            if (frame->next < frame->ports)
                break;
            count = frame->sum;
            ok = part_counts_put(&counts, frame->node, count);
            depth--;
            if (!ok)
                goto done;
        }
        PartCountFrame *frame = &stack[depth - 1u];
        node = tu_child(universe, frame->node, ++frame->next);
    }
done:
    free(stack);
    free(counts.slots);
    if (ok && count_out)
        *count_out = result;
    return ok;
}

bool cetta_part_path_count(const TermUniverse *universe, AtomId term,
                           AtomId part, CettaPartPathCount *count_out) {
    if (count_out)
        *count_out = (CettaPartPathCount){0u, false};
    if (!universe || !count_out)
        return false;
    if (!part_names_term(universe, term) || !part_names_term(universe, part))
        return true;
    PartTarget target = {universe, NULL, part};
    return part_count_run(&target, term, count_out);
}

bool cetta_part_path_count_equal(const TermUniverse *universe,
                                 const CettaTermEquality *equality,
                                 AtomId term, AtomId part,
                                 CettaPartPathCount *count_out) {
    if (count_out)
        *count_out = (CettaPartPathCount){0u, false};
    if (!universe || !equality || !count_out)
        return false;
    if (!part_names_term(universe, term) || !part_names_term(universe, part))
        return true;
    PartTarget target = {universe, equality, part};
    if (equality->identity(universe, part))
        target.equality = NULL;
    return part_count_run(&target, term, count_out);
}
