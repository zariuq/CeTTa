#include "space_path_index.h"
#include "fallible_alloc.h"

#include "space.h"
#include "stats.h"
#include "u64_index.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>

/* A key's occurrences: 24 bytes a key.  The capacity of `many` is 0 or a power
 * of two, kept as its logarithm plus one beside the length. */
typedef struct {
    uint64_t key;
    uint64_t len : 56;
    uint64_t cap_log : 8;
    union {
        CettaIndex single;
        CettaIndex *many;
    } positions;
} PathPosting;

/* An index of one kind of key at one path holds every occurrence of the space.  A
 * headed index serves the queries a symbol heads: it files an occurrence a symbol
 * heads under that symbol, the occurrence's length and its key at the path, mixed
 * into the one key it places, so a query reads the occurrences of its own head and
 * length that hold its key, whatever other heads hold it.  An unheaded
 * index files every occurrence by its key at the path alone and serves the other
 * queries: a variable, a number, a string or an expression at their head. */
struct CettaSpacePathIndex {
    CettaSpacePathIndex *next, *previous;
    CettaSpacePathIndex *directory_left, *directory_right;
    uint32_t directory_height;
    struct CettaSpacePathDirectory *directory;
    CettaSpacePathIndex *budget_older, *budget_newer;
    /* Its last two questions, by the directory's count (0: none).  The one it
     * was built for is counted when it is built. */
    uint64_t asked, asked_before;
    bool unread;
    TermUniverse *universe;
    CettaExprIndex *path;
    size_t path_len;
    /* Excess candidates read while another coordinate has no index. */
    CettaCount lead_rent;
    CettaSpacePathKeyKind kind;
    bool headed;
    PathPosting *keys;
    size_t key_cap, key_len, bytes;
    /* The index's own placement key, mixed into every key before it is
     * placed: an integer field's key is the value itself, which a program
     * chooses, and the placement hash is public and invertible. */
    uint64_t placement;
    /* The open occurrences every query reads, each refuted by the matcher: in a
     * headed index the occurrences any head may meet (a variable, a variable head,
     * a private carrier, an occurrence it cannot read); in an unheaded one every
     * occurrence open at the path. */
    PathPosting uncertain;
    /* In a headed index, the occurrences a symbol heads that are open at the
     * path, kept by that head: a query reads only its own head's. */
    PathPosting *uncertain_heads;
    size_t uncertain_head_cap, uncertain_head_len;
    /* The slot the last query's head probed: it holds that head's posting,
     * or is empty.  Linear probing never moves a slot until the table
     * grows, and an empty slot may be taken by another head's posting, so
     * both clear this. */
    SymbolId probed_head;
    PathPosting *probed_slot;
    CettaCount keyed_len, uncertain_len;
    /* The flat-pattern shape that last demanded this index (0: none): a
     * query of that shape selects this index's coordinate again. */
    uint64_t shape;
};

/* An index the pool dropped, and its last question. */
typedef struct { uint64_t identity, asked; } PathDropped;

enum { PATH_DROPPED_KEPT = 16u };

typedef struct CettaSpacePathDirectory {
    CettaSpacePathIndex *root;
    size_t len, projections;
    TermUniverse *universe;
    uint64_t universe_instance, universe_epoch, prefix_epoch;
    CettaCount source_len;
    size_t bytes, budget;
    uint64_t questions; /* that its indexes served */
    PathDropped dropped[PATH_DROPPED_KEPT];
    uint32_t dropped_next;
    CettaSpacePathIndex *oldest, *newest;
} CettaSpacePathDirectory;

static bool path_nonprefix_projection(const CettaSpacePathIndex *index) {
    return index->kind == CETTA_SPACE_PATH_PREFIX_KEY &&
        index->path[index->path_len - 1u] > index->path_len;
}

enum { PATH_CACHE_FLOOR = 64u * 1024u, PATH_POOLS_IN_USE = 4u };

static size_t path_scaled_budget(CettaCount occurrence_count, size_t unit, size_t floor) {
    return occurrence_count > (SIZE_MAX - floor) / unit ? SIZE_MAX : floor + (size_t)occurrence_count * unit;
}

/* Initial tables need at most 8/3 slots per distinct key across keyed and
 * uncertain-head tables; position arrays need at most two words per occurrence.
 * The extra occurrence allowance and floor cover descriptions and small tables.
 * This is one shared retained-storage pool, not one allowance per index, and
 * each space has its own.  Indexes in use may take PATH_POOLS_IN_USE pools
 * (path_budget_trim_slow); one being built comes on top until its question is
 * answered. */
static size_t path_cache_budget(CettaCount occurrence_count) {
    size_t unit = (8u * sizeof(PathPosting) + 2u) / 3u +
                  2u * sizeof(CettaIndex) + 16u;
    return path_scaled_budget(occurrence_count, unit, PATH_CACHE_FLOOR);
}

static void path_shapes_clear(Space *space);
static void path_index_unlink(Space *space, CettaSpacePathIndex *index);
static void path_index_free(CettaSpacePathIndex *index);
static void path_budget_trim_slow(Space *space);

static inline __attribute__((always_inline)) void path_budget_trim(Space *space) {
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (directory && directory->bytes > directory->budget &&
        space->match_backend.native.path_query_depth == 0u)
        path_budget_trim_slow(space);
}

static void path_budget_query_leave(Space **space) {
    if (!*space)
        return;
    if ((*space)->match_backend.native.path_query_depth == 0u)
        abort();
    (*space)->match_backend.native.path_query_depth--;
    path_budget_trim(*space);
}

static void path_budget_newest(CettaSpacePathIndex *index) {
    CettaSpacePathDirectory *directory = index->directory;
    if (!directory || directory->newest == index)
        return;
    if (index->budget_older)
        index->budget_older->budget_newer = index->budget_newer;
    else
        directory->oldest = index->budget_newer;
    if (index->budget_newer)
        index->budget_newer->budget_older = index->budget_older;
    index->budget_older = directory->newest;
    index->budget_newer = NULL;
    if (directory->newest)
        directory->newest->budget_newer = index;
    directory->newest = index;
    if (!directory->oldest)
        directory->oldest = index;
}

/* INDEX serves a question.  Comparing what indexes offer does not count. */
static void path_budget_touch(CettaSpacePathIndex *index) {
    if (!index->directory)
        return;
    if (!index->unread) {
        index->asked_before = index->asked;
        index->asked = ++index->directory->questions;
    }
    index->unread = false;
    path_budget_newest(index);
}

/* One shared stamp covers the whole coherent directory. An unaffected
 * head needs neither a payload write nor a repeated copy of this stamp. */
static bool path_directory_current(const Space *space, CettaCount source_len) {
    const CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (!directory)
        return space->match_backend.native.path_indexes == NULL;
    const TermUniverse *universe = space->native.universe;
    return universe && directory->universe == universe &&
        directory->universe_instance == universe->instance_id &&
        directory->universe_epoch == universe->storage_epoch &&
        directory->prefix_epoch == space_own_prefix_epoch(space) &&
        directory->source_len == source_len;
}

typedef struct {
    bool headed;
    CettaSpacePathKeyKind kind;
    size_t depth;
    const CettaExprIndex *path;
} PathIndexKey;

static PathIndexKey path_index_key(const CettaSpacePathIndex *index) {
    return (PathIndexKey){index->headed, index->kind, index->path_len,
                           index->path};
}

static uint64_t path_key_hash(uint64_t key) {
    key ^= key >> 30u;
    key *= UINT64_C(0xbf58476d1ce4e5b9);
    key ^= key >> 27u;
    key *= UINT64_C(0x94d049bb133111eb);
    return key ^ (key >> 31u);
}

/* A name for an index, by its kind and path.  The kind is mixed before the
 * path: their small numbers would otherwise combine alike for different
 * indexes.  Two that share a name only keep each other longer. */
static uint64_t path_identity(const PathIndexKey *key) {
    uint64_t identity = path_key_hash((uint64_t)key->kind * 2u + key->headed + 1u);
    for (size_t step = 0u; step < key->depth; step++)
        identity = path_key_hash(identity ^ (uint64_t)key->path[step]) + 1u;
    return identity;
}

/* What the pool remembers of an index, if it dropped it lately. */
static PathDropped *path_dropped(CettaSpacePathDirectory *directory, uint64_t identity) {
    for (size_t i = 0u; i < PATH_DROPPED_KEPT; i++) {
        if (directory->dropped[i].identity == identity)
            return &directory->dropped[i];
    }
    return NULL;
}

/* Full canonical keys. No truncated tag decides equality. The path
 * comparison's work remains proportional to its width. */
static int path_directory_compare(const PathIndexKey *key,
                                   const CettaSpacePathIndex *index) {
    if (key->headed != index->headed)
        return key->headed < index->headed ? -1 : 1;
    if (key->kind != index->kind)
        return key->kind < index->kind ? -1 : 1;
    if (key->depth != index->path_len)
        return key->depth < index->path_len ? -1 : 1;
    for (size_t i = 0u; i < key->depth; i++) {
        if (key->path[i] != index->path[i])
            return key->path[i] < index->path[i] ? -1 : 1;
    }
    return 0;
}

static uint32_t path_directory_height(const CettaSpacePathIndex *index) {
    return index ? index->directory_height : 0u;
}

static void path_directory_height_set(CettaSpacePathIndex *index) {
    uint32_t left = path_directory_height(index->directory_left);
    uint32_t right = path_directory_height(index->directory_right);
    index->directory_height = (left > right ? left : right) + 1u;
}

static CettaSpacePathIndex *path_directory_rotate_left(CettaSpacePathIndex *root) {
    CettaSpacePathIndex *top = root->directory_right;
    root->directory_right = top->directory_left;
    top->directory_left = root;
    path_directory_height_set(root);
    path_directory_height_set(top);
    return top;
}

static CettaSpacePathIndex *path_directory_rotate_right(CettaSpacePathIndex *root) {
    CettaSpacePathIndex *top = root->directory_left;
    root->directory_left = top->directory_right;
    top->directory_right = root;
    path_directory_height_set(root);
    path_directory_height_set(top);
    return top;
}

static CettaSpacePathIndex *path_directory_balance(CettaSpacePathIndex *root) {
    path_directory_height_set(root);
    uint32_t left = path_directory_height(root->directory_left);
    uint32_t right = path_directory_height(root->directory_right);
    if (left > right + 1u) {
        CettaSpacePathIndex *child = root->directory_left;
        if (path_directory_height(child->directory_right) >
            path_directory_height(child->directory_left))
            root->directory_left = path_directory_rotate_left(child);
        return path_directory_rotate_right(root);
    }
    if (right > left + 1u) {
        CettaSpacePathIndex *child = root->directory_right;
        if (path_directory_height(child->directory_left) >
            path_directory_height(child->directory_right))
            root->directory_right = path_directory_rotate_right(child);
        return path_directory_rotate_left(root);
    }
    return root;
}

static CettaSpacePathIndex *path_directory_insert(CettaSpacePathIndex *root,
                                                  CettaSpacePathIndex *index) {
    if (!root) {
        index->directory_height = 1u;
        return index;
    }
    PathIndexKey key = path_index_key(index);
    int order = path_directory_compare(&key, root);
    if (order < 0)
        root->directory_left = path_directory_insert(root->directory_left, index);
    else if (order > 0)
        root->directory_right = path_directory_insert(root->directory_right, index);
    else
        abort(); /* A description is installed once, after its absent lookup. */
    return path_directory_balance(root);
}

static CettaSpacePathIndex *path_directory_take_first(CettaSpacePathIndex *root,
                                                      CettaSpacePathIndex **first) {
    if (!root->directory_left) {
        *first = root;
        return root->directory_right;
    }
    root->directory_left = path_directory_take_first(root->directory_left, first);
    return path_directory_balance(root);
}

/* Transplant nodes rather than their descriptions: cached index pointers
 * keep naming their original index through rotations and removal. */
static CettaSpacePathIndex *path_directory_erase(CettaSpacePathIndex *root,
                                                 CettaSpacePathIndex *index) {
    if (!root)
        abort();
    PathIndexKey key = path_index_key(index);
    int order = path_directory_compare(&key, root);
    if (order < 0) {
        root->directory_left = path_directory_erase(root->directory_left, index);
    } else if (order > 0) {
        root->directory_right = path_directory_erase(root->directory_right, index);
    } else {
        if (root != index)
            abort();
        if (!root->directory_left)
            return root->directory_right;
        if (!root->directory_right)
            return root->directory_left;
        CettaSpacePathIndex *first = NULL;
        CettaSpacePathIndex *right = path_directory_take_first(root->directory_right, &first);
        first->directory_left = root->directory_left;
        first->directory_right = right;
        root = first;
    }
    return path_directory_balance(root);
}

static void path_directory_add(Space *space, CettaSpacePathIndex *index) {
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (!directory) {
        directory = cetta_malloc(sizeof(*directory));
        *directory = (CettaSpacePathDirectory){
            .universe = space->native.universe,
            .universe_instance = space->native.universe->instance_id,
            .universe_epoch = space->native.universe->storage_epoch,
            .prefix_epoch = space_own_prefix_epoch(space),
            .source_len = space->native.len,
            .bytes = sizeof(*directory),
            .budget = path_cache_budget(space->native.len),
        };
        space->match_backend.native.path_directory = directory;
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_ALLOC_BYTES,
                               sizeof(*directory));
    }
    directory->root = path_directory_insert(directory->root, index);
    directory->len++;
    directory->projections += path_nonprefix_projection(index);
    index->directory = directory;
    if (index->bytes > SIZE_MAX - directory->bytes)
        cetta_oom(SIZE_MAX);
    directory->bytes += index->bytes;
    PathIndexKey key = path_index_key(index);
    const PathDropped *dropped = path_dropped(directory, path_identity(&key));
    index->asked_before = dropped ? dropped->asked : 0u;
    index->asked = ++directory->questions;
    index->unread = true;
    index->budget_older = directory->newest;
    if (directory->newest)
        directory->newest->budget_newer = index;
    else
        directory->oldest = index;
    directory->newest = index;
}

static void path_directory_clear(Space *space) {
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (!directory)
        return;
    path_shapes_clear(space);
    space->match_backend.native.path_directory = NULL;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_FREE_BYTES,
                           sizeof(*directory));
    free(directory);
}

static void path_directory_remove(Space *space, CettaSpacePathIndex *index) {
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (!directory || directory->len == 0u)
        abort();
    directory->root = path_directory_erase(directory->root, index);
    directory->projections -= path_nonprefix_projection(index);
    if (index->budget_older)
        index->budget_older->budget_newer = index->budget_newer;
    else
        directory->oldest = index->budget_newer;
    if (index->budget_newer)
        index->budget_newer->budget_older = index->budget_older;
    else
        directory->newest = index->budget_older;
    directory->bytes -= index->bytes;
    index->directory = NULL;
    if (--directory->len == 0u)
        path_directory_clear(space);
}

static void path_index_unlink(Space *space, CettaSpacePathIndex *index) {
    if (index->previous)
        index->previous->next = index->next;
    else
        space->match_backend.native.path_indexes = index->next;
    if (index->next)
        index->next->previous = index->previous;
    path_directory_remove(space, index);
}

/* How many questions pass between an index's own, as far as its last two and
 * the time since tell. */
static uint64_t path_gap(const CettaSpacePathDirectory *directory,
                         const CettaSpacePathIndex *index) {
    if (!index->asked_before)
        return UINT64_MAX;
    uint64_t between = index->asked - index->asked_before;
    uint64_t since = directory->questions - index->asked;
    return between > since ? between : since;
}

/* Drop indexes until the pool holds the rest, those not in use first, the one
 * longest unasked first.  An index is in use while fewer than N questions
 * pass between its own, N the occurrences its build reads: building it for
 * each of them would cost every question more than one occurrence.  Indexes
 * in use may take PATH_POOLS_IN_USE pools.  Where they do not fit these, the
 * one with the longest gap goes, and of equals the newest: questions that go
 * round more indexes than the pools hold would otherwise each find theirs
 * just dropped for another's. */
static void path_budget_trim_slow(Space *space) {
    for (;;) {
        CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
        if (!directory || directory->bytes <= directory->budget)
            return;
        CettaSpacePathIndex *victim = directory->oldest;
        while (victim && path_gap(directory, victim) < directory->source_len)
            victim = victim->budget_newer;
        if (!victim) {
            if (directory->bytes / PATH_POOLS_IN_USE <= directory->budget)
                return;
            victim = directory->oldest;
            if (!victim)
                abort();
            for (CettaSpacePathIndex *index = victim->budget_newer; index;
                 index = index->budget_newer) {
                if (path_gap(directory, index) >= path_gap(directory, victim))
                    victim = index;
            }
        }
        PathIndexKey key = path_index_key(victim);
        uint64_t identity = path_identity(&key);
        PathDropped *dropped = path_dropped(directory, identity);
        if (!dropped)
            dropped = &directory->dropped[directory->dropped_next++ % PATH_DROPPED_KEPT];
        *dropped = (PathDropped){identity, victim->asked};
        path_index_unlink(space, victim);
        path_index_free(victim);
    }
}

static void path_charge(CettaSpacePathIndex *index, size_t added) {
    if (added > SIZE_MAX - index->bytes)
        cetta_oom(SIZE_MAX);
    index->bytes += added;
    if (index->directory) {
        if (added > SIZE_MAX - index->directory->bytes)
            cetta_oom(SIZE_MAX);
        index->directory->bytes += added;
    }
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_ALLOC_BYTES,
                           added);
}

static void path_uncharge(CettaSpacePathIndex *index, size_t freed) {
    index->bytes -= freed;
    if (index->directory)
        index->directory->bytes -= freed;
}

/* A slot holds a key once it was given one: a key whose occurrences were all
 * removed keeps its slot with an empty posting (`cap` marks it), so the
 * probe chains through it stay intact. Growth drops empty postings. */
#define PATH_POSTING_EMPTIED ((CettaCount)1)

static inline CettaCount posting_cap(const PathPosting *posting) {
    return posting->cap_log ? (CettaCount)1 << (posting->cap_log - 1u) : 0u;
}

static inline void posting_set_cap(PathPosting *posting, CettaCount cap) {
    posting->cap_log = cap ? (uint64_t)__builtin_ctzll(cap) + 1u : 0u;
}

static inline bool posting_occupied(const PathPosting *posting) {
    return posting->len != 0u || posting->cap_log != 0u;
}

static CettaIndex posting_at(const PathPosting *posting, CettaCount position) {
    return posting->len == 1u ? posting->positions.single
                             : posting->positions.many[position];
}

static CettaCount posting_before(const PathPosting *posting, CettaIndex ceiling) {
    CettaCount low = 0u, high = posting ? posting->len : 0u;
    while (low < high) {
        CettaCount middle = low + (high - low) / 2u;
        if (posting_at(posting, middle) < ceiling)
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}

static void posting_append(CettaSpacePathIndex *index, PathPosting *posting,
                           CettaIndex position) {
    if (posting->len == 0u) {
        posting->positions.single = position;
    } else if (posting->len == 1u) {
        CettaIndex first = posting->positions.single;
        posting_set_cap(posting, 4u);
        posting->positions.many = cetta_malloc(4u * sizeof(CettaIndex));
        path_charge(index, 4u * sizeof(CettaIndex));
        posting->positions.many[0] = first;
        posting->positions.many[1] = position;
    } else {
        CettaCount cap = posting_cap(posting);
        if (posting->len == cap) {
            if (cap > SIZE_MAX / sizeof(CettaIndex) / 2u)
                cetta_oom(SIZE_MAX);
            CettaCount next = cap * 2u;
            posting->positions.many = cetta_realloc(posting->positions.many,
                (size_t)next * sizeof(CettaIndex));
            path_charge(index, (size_t)(next - cap) * sizeof(CettaIndex));
            posting_set_cap(posting, next);
        }
        posting->positions.many[posting->len] = position;
    }
    posting->len++;
}

static inline __attribute__((always_inline))
PathPosting *path_table_slot(PathPosting *table, size_t cap, uint64_t key,
                             uint64_t placement) {
    size_t slot = (size_t)path_key_hash(key ^ placement) & (cap - 1u);
    while (posting_occupied(&table[slot]) && table[slot].key != key) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_KEY_PROBE);
        slot = (slot + 1u) & (cap - 1u);
    }
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_KEY_PROBE);
    return &table[slot];
}

/* Past every occurrence: an exhausted posting never wins the merge. */
#define PATH_POSITION_END ((CettaIndex)-1)

static PathPosting *path_key_slot(CettaSpacePathIndex *index, uint64_t key) {
    return path_table_slot(index->keys, index->key_cap, key, index->placement);
}

static void path_grow_table(CettaSpacePathIndex *index, PathPosting **table,
                            size_t *cap, size_t *occupied) {
    size_t next = *cap ? *cap * 2u : 16u;
    if (next < *cap || next > SIZE_MAX / sizeof(PathPosting))
        cetta_oom(SIZE_MAX);
    PathPosting *old = *table;
    size_t old_cap = *cap;
    PathPosting *grown = cetta_malloc(next * sizeof(*grown));
    memset(grown, 0, next * sizeof(*grown));
    path_charge(index, (next - old_cap) * sizeof(*grown));
    size_t kept = 0u;
    for (size_t slot = 0u; slot < old_cap; slot++) {
        if (old[slot].len != 0u) {
            *path_table_slot(grown, next, old[slot].key, index->placement) =
                old[slot];
            kept++;
        }
    }
    *occupied = kept;
    free(old);
    *table = grown;
    *cap = next;
}

static void path_free_table(PathPosting *table, size_t cap) {
    for (size_t slot = 0u; slot < cap; slot++) {
        if (table[slot].len > 1u)
            free(table[slot].positions.many);
    }
    free(table);
}

static void path_grow_keys(CettaSpacePathIndex *index) {
    path_grow_table(index, &index->keys, &index->key_cap, &index->key_len);
}

typedef enum { PATH_MISS, PATH_KEY, PATH_UNCERTAIN } PathProjection;

static inline uint64_t path_term_key(uint32_t hash) {
#ifdef CETTA_TEST_PATH_TERM_KEY_COLLISIONS
    (void)hash;
    return 0u;
#else
    return hash;
#endif
}

/* A float's number key.  A float exactly equal to an int64 has that
 * integer's key: HE matches the two (cetta_he_promoted_kind_equal), and in
 * PeTTa, where they differ, sharing a key only offers a candidate.  Any
 * other float is keyed by its bits, with one key for every NaN, which
 * matches nothing.  Numbers that can match always share a key. */
static inline uint64_t path_float_key(double value) {
    if (value >= -0x1p63 && value < 0x1p63) {
        int64_t integer = (int64_t)value;
        if ((double)integer == value)
            return (uint64_t)integer;
    }
    if (isnan(value))
        return UINT64_C(0x7ff8000000000000);
    union { double value; uint64_t bits; } conversion = {.value = value};
    return conversion.bits;
}

/* An ordinary finite ground tree with exact leaves. Other representations
 * stay in the uncertain posting, including numbers that may meet these
 * integers by promotion. Equal admitted trees have equal structural hashes;
 * a hash collision only offers an extra candidate to the matcher. */
static bool path_exact_atom(const Atom *atom) {
    return atom && (atom->structural_facts & ATOM_STRUCTURAL_EXACT) != 0u;
}

/* A scoped image already supplies its Atom tree. Read only the selected
 * fields; no image or native-handle lease is kept by this derived index. */
static PathProjection path_project_atom(const CettaSpacePathIndex *index,
                                        const Atom *atom, size_t depth,
                                        uint64_t *key) {
    for (;;) {
        if (!atom || atom->kind == ATOM_VAR || atom_is_carrier(atom) ||
            atom_structural_has_rational(atom))
            return PATH_UNCERTAIN;
        if (depth == index->path_len)
            break;
        if (atom->kind != ATOM_EXPR || index->path[depth] >= atom->expr.len)
            return PATH_MISS;
        atom = atom->expr.elems[index->path[depth++]];
    }
    if (index->kind == CETTA_SPACE_PATH_VARIABLE_KEY)
        return PATH_MISS;  /* Image variables were retained as uncertain. */
    if (index->kind == CETTA_SPACE_PATH_TERM_KEY) {
        if (!path_exact_atom(atom))
            return PATH_UNCERTAIN;
        *key = path_term_key(atom_hash((Atom *)atom));
        return PATH_KEY;
    }
    if (index->kind == CETTA_SPACE_PATH_SYMBOL_KEY) {
        if (atom->kind != ATOM_SYMBOL)
            return PATH_MISS;
        *key = atom_symbol_current_id(atom);
        return *key == SYMBOL_ID_NONE ? PATH_UNCERTAIN : PATH_KEY;
    }
    if (atom->kind != ATOM_GROUNDED)
        return PATH_MISS;
    if (atom->ground.gkind == GV_FLOAT) {
        *key = path_float_key(atom->ground.fval);
        return PATH_KEY;
    }
    if (atom->ground.gkind != GV_INT)
        return PATH_UNCERTAIN;
    *key = (uint64_t)atom->ground.ival;
    return PATH_KEY;
}

/* A bound prefix's key: its columns' ids mixed in order. */
#define PATH_PREFIX_SEED UINT64_C(0x6a09e667f3bcc909)

static uint64_t path_prefix_mix(uint64_t mixed, AtomId id) {
    return path_key_hash(mixed ^ ((uint64_t)id + UINT64_C(0x9e3779b97f4a7c15)));
}

/* Terms deeper than this are not keyed by a prefix: their occurrences stay open. */
#define PATH_PREFIX_DEPTH 4096u

/* A stored expression has no fact of its exactness, so it is walked.  Parts
 * may be shared, and a term of few parts may hold them in exponentially many
 * places: past PATH_WALK_PLAIN expressions the walk keeps those it found
 * exact and passes them by. */
enum { PATH_WALK_PLAIN = 256u };

typedef struct {
    CettaU64Index exact;
    unsigned met;
} PathExactWalk;

static inline bool path_exact_leaf(const CettaTermHdr *header) {
    return header->tag == ATOM_SYMBOL ||
        (header->tag == ATOM_GROUNDED &&
         atom_ground_kind_has_exact_key((GroundedKind)header->subtag));
}

static bool path_walk_exact(const TermUniverse *universe, AtomId id,
                            unsigned depth, PathExactWalk *walk) {
    const CettaTermHdr *header = tu_hdr(universe, id);
    if (!header)
        return false;
    if (header->tag != ATOM_EXPR)
        return path_exact_leaf(header);
    if (depth == PATH_PREFIX_DEPTH || tu_has_vars(universe, id))
        return false;
    CettaExprLen arity = tu_arity(universe, id);
    if (arity != 0u && tu_internal_tag(universe, tu_child(universe, id, 0u)) != 0)
        return false;
    uint32_t unused;
    bool keep = walk->met == PATH_WALK_PLAIN;
    if (keep && cetta_u64_index_find(&walk->exact, id, &unused))
        return true;
    walk->met += !keep;
    for (CettaExprIndex child = 0u; child < arity; child++) {
        if (!path_walk_exact(universe, tu_child(universe, id, child), depth + 1u, walk))
            return false;
    }
    /* A failed insertion only lets the part be walked again. */
    if (keep)
        (void)cetta_u64_index_insert(&walk->exact, id, 0u);
    return true;
}

/* Whether a stored term is equal only to itself: a symbol, an integer, a
 * string, a truth value, or an expression of them, however nested. */
static bool path_prefix_exact_term(const TermUniverse *universe, AtomId id) {
    const CettaTermHdr *header = tu_hdr(universe, id);
    if (header && header->tag != ATOM_EXPR)
        return path_exact_leaf(header);
    PathExactWalk walk = {.met = 0u};
    bool exact = path_walk_exact(universe, id, 0u, &walk);
    if (walk.met == PATH_WALK_PLAIN)
        cetta_u64_index_free(&walk.exact);
    return exact;
}

/* An occurrence's column under a prefix key: its id when only a query's equal
 * value meets it; NONE when the occurrence may meet a query there without holding
 * the query's id: a variable, or a number another number may equal. */
static AtomId path_prefix_column(const TermUniverse *universe, AtomId column) {
    return path_prefix_exact_term(universe, column) ? column
                                                    : CETTA_ATOM_ID_NONE;
}


/* An occurrence under a key of rigid columns, kept out of line: the projection of
 * every other index stays small.  OCCURRENCE is the occurrence's header (tu_hdr). */
static __attribute__((noinline)) PathProjection path_project_prefix(
    const CettaSpacePathIndex *index, const CettaTermHdr *occurrence, uint64_t *key) {
    const TermUniverse *universe = index->universe;
    if (!occurrence || occurrence->tag == ATOM_VAR)
        return PATH_UNCERTAIN;
    if (occurrence->tag != ATOM_EXPR)
        return PATH_MISS;
    CettaExprLen arity = (CettaExprLen)(occurrence->aux32 & CETTA_TERM_HDR_DATA_MASK);
    if (tu_hdr_is_carrier(universe, occurrence))
        return PATH_UNCERTAIN;
    if (arity <= index->path[index->path_len - 1u])
        return PATH_MISS;
    uint64_t mixed = PATH_PREFIX_SEED;
    for (size_t field = 0u; field < index->path_len; field++) {
        AtomId value = path_prefix_column(universe,
            tu_child_from_header(universe, occurrence, index->path[field]));
        if (value == CETTA_ATOM_ID_NONE)
            return PATH_UNCERTAIN;
        mixed = path_prefix_mix(mixed, value);
    }
    *key = mixed;
    return PATH_KEY;
}

/* An occurrence's key at an index's path, whatever heads the occurrence.  HEADER is the
 * occurrence's (tu_hdr), each read once as the path descends. */
static PathProjection path_project_column(const CettaSpacePathIndex *index,
                                          AtomId id, const CettaTermHdr *header,
                                          uint64_t *key) {
    const TermUniverse *universe = index->universe;
    if (__builtin_expect(index->kind == CETTA_SPACE_PATH_PREFIX_KEY, 0))
        return path_project_prefix(index, header, key);
    for (size_t depth = 0u; depth < index->path_len; depth++) {
        if (!header)
            return path_project_atom(index, term_universe_peek_atom(universe, id),
                                     depth, key);
        if (header->tag == ATOM_VAR)
            return PATH_UNCERTAIN;
        if (header->tag != ATOM_EXPR)
            return PATH_MISS;
        CettaExprLen arity = (CettaExprLen)(header->aux32 & CETTA_TERM_HDR_DATA_MASK);
        /* Private list/callable/compound carriers can have a logical shape
         * different from their expression encoding. Never prune through one.
         * A head recorded as a symbol is none, which needs no child read. */
        if (tu_hdr_is_carrier(universe, header))
            return PATH_UNCERTAIN;
        if (index->path[depth] >= arity)
            return PATH_MISS;
        id = tu_child_from_header(universe, header, index->path[depth]);
        header = tu_hdr(universe, id);
    }
    if (!header)
        return path_project_atom(index, term_universe_peek_atom(universe, id),
                                 index->path_len, key);
    if (index->kind == CETTA_SPACE_PATH_VARIABLE_KEY) {
        if (header->tag != ATOM_VAR)
            return tu_hdr_is_carrier(universe, header) ? PATH_UNCERTAIN : PATH_MISS;
        *key = var_id_mix(tu_var_id(universe, id));
        return PATH_KEY;
    }
    if (header->tag == ATOM_VAR)
        return PATH_UNCERTAIN;
    if (index->kind == CETTA_SPACE_PATH_TERM_KEY) {
        if (!path_prefix_exact_term(universe, id))
            return PATH_UNCERTAIN;
        /* Decoded atoms adopt this exact structural hash. Keep encoded
         * coordinates encoded rather than materializing their key trees. */
        *key = path_term_key(header->hash32);
        return PATH_KEY;
    }
    if (index->kind == CETTA_SPACE_PATH_SYMBOL_KEY) {
        if (header->tag != ATOM_SYMBOL)
            return PATH_MISS;
        *key = header->sym_or_head;
        return PATH_KEY;
    }
    if (header->tag != ATOM_GROUNDED)
        return PATH_MISS;
    /* A record's grounded kind is its subtag (tu_ground_kind). */
    GroundedKind kind = (GroundedKind)header->subtag;
    if (kind == GV_FLOAT) {
        *key = path_float_key(tu_float(universe, id));
        return PATH_KEY;
    }
    if (kind != GV_INT)
        return PATH_UNCERTAIN;
    *key = (uint64_t)tu_int(universe, id);
    return PATH_KEY;
}

typedef enum { PATH_HEAD_MISS, PATH_HEAD_OPEN, PATH_HEAD_SYMBOL } PathOccurrenceHead;

/* What a headed index files an occurrence under, read as the head index reads it
 * (head_occurrence_kind): the symbol heading it, over its length; open, for an occurrence
 * a query of any head may meet (a variable, an expression a variable heads,
 * a private carrier, whose encoding is not its shape, or an occurrence whose head
 * cannot be read), which every query reads; or a miss, for an occurrence no query
 * a symbol heads meets (not an expression, or one a number, a string or an
 * expression heads). */
static PathOccurrenceHead path_occurrence_head(const TermUniverse *universe, AtomId id,
                                 const CettaTermHdr *occurrence, SymbolId *head,
                                 CettaExprLen *length) {
    if (!occurrence) {
        /* An occurrence kept only as its atom (one holding a space or another
         * identity-bearing value) is read from that atom. */
        const Atom *atom = term_universe_peek_atom(universe, id);
        if (!atom || atom->kind == ATOM_VAR || atom_structural_has_rational(atom) ||
            atom_is_carrier(atom))
            return PATH_HEAD_OPEN;
        if (atom->kind != ATOM_EXPR || atom->expr.len == 0u)
            return PATH_HEAD_MISS;
        const Atom *first = atom->expr.elems[0];
        if (first->kind == ATOM_SYMBOL && atom_symbol_current_id(first) != SYMBOL_ID_NONE) {
            *head = atom_symbol_current_id(first);
            *length = atom->expr.len;
            return PATH_HEAD_SYMBOL;
        }
        return PATH_HEAD_OPEN;
    }
    if (occurrence->tag == ATOM_VAR)
        return PATH_HEAD_OPEN;
    if (occurrence->tag != ATOM_EXPR)
        return PATH_HEAD_MISS;
    CettaExprLen arity = (CettaExprLen)(occurrence->aux32 & CETTA_TERM_HDR_DATA_MASK);
    if (occurrence->sym_or_head != SYMBOL_ID_NONE) {
        *head = occurrence->sym_or_head;
        *length = arity;
        return PATH_HEAD_SYMBOL;
    }
    if (arity == 0u)
        return PATH_HEAD_MISS;
    AtomId first = tu_child_from_header(universe, occurrence, 0u);
    if (tu_internal_tag(universe, first) != 0)
        return PATH_HEAD_OPEN;
    const CettaTermHdr *first_header = tu_hdr(universe, first);
    return !first_header || first_header->tag == ATOM_VAR ? PATH_HEAD_OPEN
                                                          : PATH_HEAD_MISS;
}

/* The key a headed index files a key under for a head symbol and a length.
 * It is a function of the three, so every occurrence a query can meet that is
 * keyed at all holds the query's key: matching implies equal heads, equal
 * lengths and equal keys at the path, three sound filters whose conjunction
 * is sound, re-encoded as one key (Mettapedia's ColumnKeys: Sound.and,
 * Keys.map).  Distinct triples may share it, which only offers the matcher
 * another candidate; the index's placement key, multiplied through the head
 * and length, keeps a program from choosing keys that do, and the slot's
 * hash mixes the result again. */
static inline uint64_t path_headed_key(const CettaSpacePathIndex *index,
                                       SymbolId head, CettaExprLen length,
                                       uint64_t key) {
    return key ^ ((index->placement ^ ((uint64_t)head << 32) ^ (uint64_t)length) *
                  UINT64_C(0x9e3779b97f4a7c15));
}

/* An occurrence as an index files it: under a key, open, or a miss.  *OPEN_HEAD is
 * the symbol whose open occurrences keep an open occurrence of a headed index, and
 * SYMBOL_ID_NONE for the open occurrences every query reads. */
static PathProjection path_project(const CettaSpacePathIndex *index,
                                   AtomId id, uint64_t *key,
                                   SymbolId *open_head) {
    *open_head = SYMBOL_ID_NONE;
    const CettaTermHdr *occurrence = tu_hdr(index->universe, id);
    if (!index->headed)
        return path_project_column(index, id, occurrence, key);
    SymbolId head = SYMBOL_ID_NONE;
    CettaExprLen length = 0u;
    PathOccurrenceHead occurrence_head = path_occurrence_head(index->universe, id, occurrence, &head,
                                         &length);
    if (occurrence_head == PATH_HEAD_MISS)
        return PATH_MISS;
    PathProjection column = path_project_column(index, id, occurrence, key);
    if (column == PATH_MISS)
        return PATH_MISS;
    if (occurrence_head == PATH_HEAD_OPEN)
        return PATH_UNCERTAIN;
    if (column == PATH_UNCERTAIN) {
        *open_head = head;
        return PATH_UNCERTAIN;
    }
    *key = path_headed_key(index, head, length, *key);
    return PATH_KEY;
}

/* The posting that holds an occurrence: its key's, its head's open occurrences, or the open
 * occurrences every query reads; NULL for an occurrence the index does not hold (a miss,
 * or a posting that does not exist when `create` is false). */
static inline __attribute__((always_inline))
PathPosting *path_occurrence_posting(CettaSpacePathIndex *index, AtomId id,
                                     bool create, PathProjection *projection_out) {
    uint64_t key = 0u;
    SymbolId head = SYMBOL_ID_NONE;
    PathProjection projection = path_project(index, id, &key, &head);
    *projection_out = projection;
    if (projection == PATH_MISS)
        return NULL;
    if (projection == PATH_UNCERTAIN) {
        if (head == SYMBOL_ID_NONE)
            return &index->uncertain;
        if (create && (index->uncertain_head_cap == 0u ||
                index->uncertain_head_len >=
                    index->uncertain_head_cap - index->uncertain_head_cap / 4u)) {
            path_grow_table(index, &index->uncertain_heads,
                            &index->uncertain_head_cap, &index->uncertain_head_len);
            index->probed_head = SYMBOL_ID_NONE;
        }
        if (index->uncertain_head_cap == 0u)
            return NULL;
        PathPosting *posting = path_table_slot(index->uncertain_heads,
            index->uncertain_head_cap, head, index->placement);
        if (!posting_occupied(posting)) {
            if (!create)
                return NULL;
            posting->key = head;
            index->uncertain_head_len++;
            /* The slot may be the empty one a query of another head last
             * probed: that query's head has no posting there. */
            index->probed_head = SYMBOL_ID_NONE;
        }
        return posting;
    }
    if (create && (index->key_cap == 0u ||
            index->key_len >= index->key_cap - index->key_cap / 4u))
        path_grow_keys(index);
    if (index->key_cap == 0u)
        return NULL;
    PathPosting *posting = path_key_slot(index, key);
    if (!posting_occupied(posting)) {
        if (!create)
            return NULL;
        posting->key = key;
        index->key_len++;
    }
    return posting;
}

/* Remove an occurrence from a posting kept in slot order. */
static bool posting_remove(CettaSpacePathIndex *index, PathPosting *posting,
                           CettaIndex position) {
    if (posting->len == 0u)
        return false;
    if (posting->len == 1u) {
        if (posting->positions.single != position)
            return false;
        posting->len = 0u;
        posting_set_cap(posting, PATH_POSTING_EMPTIED);
        return true;
    }
    CettaIndex *items = posting->positions.many;
    CettaCount low = posting_before(posting, position);
    if (low == posting->len || items[low] != position)
        return false;
    memmove(items + low, items + low + 1u,
            (size_t)(posting->len - low - 1u) * sizeof(*items));
    posting->len--;
    if (posting->len == 1u) {
        CettaIndex only = items[0];
        size_t freed = (size_t)posting_cap(posting) * sizeof(*items);
        free(items);
        path_uncharge(index, freed);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_FREE_BYTES,
                               freed);
        posting->positions.single = only;
        posting_set_cap(posting, 0u);
    }
    return true;
}

/* Insert an occurrence into a posting kept in slot order. */
static void posting_insert(CettaSpacePathIndex *index, PathPosting *posting,
                           CettaIndex position) {
    if (posting->len == 0u ||
        posting_at(posting, posting->len - 1u) < position) {
        posting_append(index, posting, position);
        return;
    }
    if (posting->len == 1u) {
        CettaIndex later = posting->positions.single;
        posting->positions.single = position;
        posting_append(index, posting, later);
        return;
    }
    posting_append(index, posting, position);
    CettaIndex *items = posting->positions.many;
    CettaCount at = posting->len - 1u;
    while (at > 0u && items[at - 1u] > position) {
        items[at] = items[at - 1u];
        at--;
    }
    items[at] = position;
}

static void path_append_occurrence(CettaSpacePathIndex *index, AtomId id,
                            CettaIndex position) {
    PathProjection projection;
    PathPosting *posting = path_occurrence_posting(index, id, true, &projection);
    if (posting)
        posting_append(index, posting, position);
    if (projection == PATH_UNCERTAIN)
        index->uncertain_len++;
    else if (projection == PATH_KEY)
        index->keyed_len++;
}

static bool path_query_key(const Atom *atom, CettaSpacePathKeyKind *kind,
                            uint64_t *key) {
    if (atom && atom->kind == ATOM_SYMBOL) {
        *kind = CETTA_SPACE_PATH_SYMBOL_KEY;
        *key = atom_symbol_current_id(atom);
        return true;
    }
    if (atom && atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_INT) {
        *kind = CETTA_SPACE_PATH_NUMBER_KEY;
        *key = (uint64_t)atom->ground.ival;
        return true;
    }
    if (atom && atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_FLOAT) {
        *kind = CETTA_SPACE_PATH_NUMBER_KEY;
        *key = path_float_key(atom->ground.fval);
        return true;
    }
    /* Strings and truth values use the same structural key as ground terms
     * that contain them. */
    if (atom && atom->kind == ATOM_GROUNDED &&
        (atom->ground.gkind == GV_STRING || atom->ground.gkind == GV_BOOL)) {
        *kind = CETTA_SPACE_PATH_TERM_KEY;
        *key = path_term_key(atom_hash((Atom *)atom));
        return true;
    }
    return false;
}

bool space_path_index_term_key_admits(const Atom *element) {
    return element && element->kind == ATOM_EXPR && path_exact_atom(element);
}

/* The same structural key for encoded and image-backed occurrence parts. The
 * matcher's equality still decides every candidate, including collisions. */
static bool path_query_term_key(const TermUniverse *universe, const Atom *element,
                                uint64_t *key) {
    (void)universe;
    if (!space_path_index_term_key_admits(element))
        return false;
    *key = path_term_key(atom_hash((Atom *)element));
    return true;
}

typedef struct {
    Atom *term;
    CettaExprIndex child;
    size_t passed;
    uint64_t begun;
} PathQueryFrame;

static bool path_term_holds_term(const Atom *term) {
    for (CettaExprIndex index = 0u; index < term->expr.len; index++) {
        if (term->expr.elems[index]->kind == ATOM_EXPR)
            return true;
    }
    return false;
}

/* The shape of a flat pattern: its length, then two bits per element
 * (variable; symbol or string; integer or float; other leaf). Coordinate selection reads only
 * this shape. 0 for a nested or long pattern. */
static uint64_t path_flat_shape(const Atom *pattern) {
    if (!pattern || pattern->kind != ATOM_EXPR || pattern->expr.len == 0u ||
        pattern->expr.len > 28u)
        return 0u;
    uint64_t shape = pattern->expr.len;
    for (CettaExprIndex index = 0u; index < pattern->expr.len; index++) {
        const Atom *element = pattern->expr.elems[index];
        uint64_t code;
        if (!element || element->kind == ATOM_EXPR)
            return 0u;
        if (element->kind == ATOM_VAR)
            code = 1u;
        else if (element->kind == ATOM_SYMBOL ||
                 (element->kind == ATOM_GROUNDED &&
                  (element->ground.gkind == GV_STRING || element->ground.gkind == GV_BOOL)))
            code = 2u;
        else if (element->kind == ATOM_GROUNDED &&
                 (element->ground.gkind == GV_INT || element->ground.gkind == GV_FLOAT))
            code = 3u;
        else
            code = 0u;
        shape |= code << (8u + 2u * index);
    }
    return shape;
}

/* The Space's index of `kind` at `path`, headed or not, if it keeps one. */
static inline __attribute__((always_inline)) CettaSpacePathIndex *path_index_find(
    Space *space, CettaSpacePathKeyKind kind, const CettaExprIndex *path,
    size_t depth, bool headed) {
    const CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    CettaSpacePathIndex *index = directory ? directory->root : NULL;
    PathIndexKey key = {headed, kind, depth, path};
    size_t probes = 0u;
    while (index) {
        probes++;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_DIRECTORY_PROBE);
        int order = path_directory_compare(&key, index);
        if (order == 0) {
            cetta_runtime_stats_update_max(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_DIRECTORY_PROBE_PEAK, probes);
            return index;
        }
        index = order < 0 ? index->directory_left : index->directory_right;
    }
    cetta_runtime_stats_update_max(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_DIRECTORY_PROBE_PEAK, probes);
    return NULL;
}

static CettaSpacePathIndex *path_index_create(
    Space *space, CettaSpacePathKeyKind kind, const CettaExprIndex *path,
    size_t depth, bool headed) {
    size_t description = path_scaled_budget(space->native.len, 16u, 32u * 1024u);
    if (description < sizeof(CettaSpacePathIndex) ||
        depth > (description - sizeof(CettaSpacePathIndex)) / sizeof(CettaExprIndex))
        return NULL;
    CettaSpacePathIndex *index = cetta_malloc(sizeof(*index));
    *index = (CettaSpacePathIndex){
        .universe = space->native.universe,
        .path_len = depth, .kind = kind, .headed = headed,
        .placement = cetta_placement_key_next(),
    };
    index->path = cetta_malloc(depth * sizeof(*index->path));
    path_charge(index, sizeof(*index) + depth * sizeof(*index->path));
    memcpy(index->path, path, depth * sizeof(*index->path));
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_BUILD);
    return index;
}

static void path_index_fill(Space *space, CettaSpacePathIndex *index,
                            CettaCount first, CettaCount end) {
    /* While occurrences are marked a posting holds occurrences, not logical positions
     * (space_path_indexes_note_mark): every live occurrence, at its occurrence.  Unmarked
     * occurrences are read where the space stores their ids, as the head index
     * reads them (head_index_build). */
    bool marked = space->native.marked != 0u;
    size_t width = cetta_atom_id_storage_width_bytes_from_bits(
        space->native.atom_id_width_bits);
    const uint8_t *ids = !marked && width != 0u ? space->native.atom_ids : NULL;
    for (CettaCount next = first; next < end; next++) {
        CettaIndex position = (CettaIndex)next;
        AtomId id = ids
            ? cetta_atom_id_storage_load_bits(
                  ids + (size_t)(space->native.start + position) * width,
                  space->native.atom_id_width_bits)
            : space_get_atom_id_at64(space, position);
        path_append_occurrence(index, id,
                        marked ? space_marks_select(space, position) : position);
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_BUILD_OCCURRENCE);
    }
}

/* Install an index of the whole current occurrence inventory. The caller
 * holds maintenance access and has checked that its description is absent. */
static CettaSpacePathIndex *path_index_install(Space *space, CettaSpacePathIndex *index) {
    index->next = space->match_backend.native.path_indexes;
    if (path_nonprefix_projection(index)) {
        const CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
        size_t fixed = directory ? directory->bytes : sizeof(CettaSpacePathDirectory);
        for (const CettaSpacePathIndex *entry = index->next; entry; entry = entry->next)
            fixed -= entry->bytes;
        size_t budget = path_cache_budget(space->native.len);
        if (fixed > budget || index->bytes > budget - fixed) {
            path_index_free(index);
            return NULL;
        }
    }
    if (index->next)
        index->next->previous = index;
    space->match_backend.native.path_indexes = index;
    path_directory_add(space, index);
    return index;
}

/* A new index of `kind` at `path`, headed or not, built from every occurrence. */
static __attribute__((noinline)) CettaSpacePathIndex *path_index_build(
    Space *space, CettaSpacePathKeyKind kind, const CettaExprIndex *path,
    size_t depth, bool headed) {
    CettaSpacePathIndex *index = path_index_create(space, kind, path, depth, headed);
    if (!index) return NULL;
    path_index_fill(space, index, 0u, space->native.len - space->native.marked);
    return path_index_install(space, index);
}

/* The Space's index of `kind` at `path`, headed or not, built from every
 * occurrence when it has none and `build` asks for one.  A build reads each live
 * occurrence once and serves every head.  Its rent is paid where lookups read
 * without it, which their callers count: an ordered read's walks
 * (space_path_index_rent), a flat shape's other columns
 * (path_choose_column), the cold scans before a bound prefix's lookups.  No
 * lookup reads a head's occurrences from the head index in its stead: that index's
 * own build reads each occurrence once, as this one's does. */
static inline CettaSpacePathIndex *path_index_for(Space *space, CettaSpacePathKeyKind kind,
                                                  const CettaExprIndex *path, size_t depth,
                                                  bool headed, bool build) {
    CettaSpacePathIndex *index = path_index_find(space, kind, path, depth, headed);
    return index || !build
        ? index : path_index_build(space, kind, path, depth, headed);
}

/* Whether a query of this head is read from headed indexes: a symbol heads
 * it.  Any other head (a variable, a number, a string, an expression) reads
 * unheaded ones. */
static inline bool path_query_headed(const Atom *pattern) {
    return pattern->expr.len != 0u && pattern->expr.elems[0] &&
        pattern->expr.elems[0]->kind == ATOM_SYMBOL &&
        atom_symbol_current_id(pattern->expr.elems[0]) != SYMBOL_ID_NONE;
}

static inline SymbolId path_query_head(const Atom *pattern) {
    return path_query_headed(pattern) ? atom_symbol_current_id(pattern->expr.elems[0])
                                      : SYMBOL_ID_NONE;
}

/* The posting an index files a query's KEY under: in a headed index, mixed
 * with the query's head symbol and length. */
static inline PathPosting *path_query_posting(CettaSpacePathIndex *index,
                                              uint64_t key, SymbolId query_head,
                                              CettaExprLen query_len) {
    if (!index->key_cap)
        return NULL;
    if (index->headed)
        key = path_headed_key(index, query_head, query_len, key);
    return path_key_slot(index, key);
}

/* The occurrences an index offers a query under `key` before its open occurrences are
 * refuted: the key's posting, the open occurrences every query reads, and, in a
 * headed index, the open occurrences of the query's head.  A headed index is read
 * by queries a symbol heads, QUERY_HEAD; an unheaded one by the others,
 * with QUERY_HEAD SYMBOL_ID_NONE. */
static inline __attribute__((always_inline))
CettaCount path_offer(CettaSpacePathIndex *index, uint64_t key,
                      SymbolId query_head, CettaExprLen query_len,
                      PathPosting **posting_out, PathPosting **headed_out,
                      CettaCount *headed_len_out) {
    PathPosting *posting = path_query_posting(index, key, query_head, query_len);
    PathPosting *headed = NULL;
    CettaCount headed_len = 0u;
    if (index->headed && index->uncertain_head_cap) {
        if (index->probed_head != query_head) {
            index->probed_slot = path_table_slot(index->uncertain_heads,
                index->uncertain_head_cap, query_head, index->placement);
            index->probed_head = query_head;
        }
        headed = index->probed_slot;
        headed_len = headed->len;
    }
    *posting_out = posting;
    *headed_out = headed;
    *headed_len_out = headed_len;
    return (posting ? posting->len : 0u) + index->uncertain.len + headed_len;
}

static bool head_index_occurrences(Space *space, SymbolId head, CettaExprLen length,
                            CettaIndex **out, CettaCount *count);

/* Choose a wide query's scalar coordinate by its sampled offer, rather
 * than by position. Sampling only selects an index; path_project and the
 * authoritative unifier still decide which occurrences can be excluded.
 * Existing indexes are reused, so sampling and head enumeration are paid
 * once when a query needs a new access path.  The sample is of the head's
 * occurrences, which the head index holds: a query a symbol heads. */
static CettaSpacePathIndex *path_wide_index(Space *space, Atom *pattern,
                                            uint64_t *key, bool build) {
    if (!path_query_headed(pattern))
        return NULL;
    SymbolId head = atom_symbol_current_id(pattern->expr.elems[0]);
    CettaSpacePathIndex *best = NULL;
    CettaCount best_offer = UINT64_MAX;
    for (CettaSpacePathIndex *index = space->match_backend.native.path_indexes;
         index; index = index->next) {
        if (!index->headed || index->path_len != 1u ||
            index->path[0] < CETTA_INDEX_CHILD_TOKEN_LIMIT ||
            index->path[0] >= pattern->expr.len)
            continue;
        CettaSpacePathKeyKind kind;
        uint64_t query_key;
        if (!path_query_key(pattern->expr.elems[index->path[0]], &kind,
                             &query_key) || kind != index->kind)
            continue;
        PathPosting *posting, *headed;
        CettaCount headed_len;
        CettaCount offer = path_offer(index, query_key, head, pattern->expr.len,
                                      &posting, &headed, &headed_len);
        if (!best || offer < best_offer) {
            best = index;
            best_offer = offer;
            *key = query_key;
        }
    }
    if (best)
        return best;
    CettaIndex *slots = NULL;
    CettaCount slot_count = 0u;
    if (!head_index_occurrences(space, head, pattern->expr.len, &slots, &slot_count))
        return NULL;
    CettaExprIndex selected = 0u;
    CettaSpacePathKeyKind selected_kind = CETTA_SPACE_PATH_SYMBOL_KEY;
    unsigned samples = slot_count < 16u ? (unsigned)slot_count : 16u;
    unsigned shortest = UINT32_MAX;
    for (CettaExprIndex column = CETTA_INDEX_CHILD_TOKEN_LIMIT;
         column < pattern->expr.len; column++) {
        CettaSpacePathKeyKind kind;
        uint64_t query_key;
        if (!path_query_key(pattern->expr.elems[column], &kind, &query_key))
            continue;
        /* The sampled occurrences are the head's: their keys at the column alone. */
        CettaSpacePathIndex probe = {
            .universe = space->native.universe, .kind = kind,
            .path = &column, .path_len = 1u,
        };
        unsigned offered = 0u;
        for (unsigned sample = 0u; sample < samples; sample++) {
            AtomId id = space_get_atom_id_at64(
                space, slots[(slot_count / samples) * sample]);
            uint64_t stored_key = 0u;
            SymbolId open_head;
            PathProjection projection = path_project(&probe, id, &stored_key,
                                                     &open_head);
            offered += projection == PATH_UNCERTAIN ||
                (projection == PATH_KEY && stored_key == query_key);
        }
        if (offered < shortest) {
            shortest = offered;
            selected = column;
            selected_kind = kind;
            *key = query_key;
        }
    }
    free(slots);
    return selected
        ? path_index_for(space, selected_kind, &selected, 1u, true, build)
        : NULL;
}

#define PATH_RENT_FREE_OCCURRENCES 8u
/* How many coordinates of a nested pattern are compared. */
#define PATH_COORDINATES_COMPARED 10u

/* A broad posting hands order back to the original search. In
 * particular, a trie can deliver a different first occurrence from
 * a scan in slot order. Preserve this boundary after warming a key. */
static inline bool path_offer_too_broad(const Space *space, CettaCount count) {
    return count >= space->native.len - space->native.len / 4u;
}

/* Choose a rigid coordinate after a variable in the trie's structural order,
 * the one after the first PASSED (*CHOSEN: whether there is one), and its
 * index, built when `build` asks: headed for a pattern a symbol heads,
 * unheaded for any other.  Past a ground term come the values inside it.
 * Prefix-selective patterns keep their existing access path. Explicit frames
 * make the coordinate search independent of the C call stack.  A term walked
 * after a variable without passing a coordinate holds none, wherever the
 * pattern shares it. */
static CettaSpacePathIndex *path_coordinate(Space *space, Atom *pattern, size_t passed,
                                          uint64_t *key, bool build, bool *chosen) {
    *chosen = false;
    bool later = passed != 0u;
    if (!pattern || pattern->kind != ATOM_EXPR || !atom_has_vars(pattern) ||
        atom_structural_may_have_list_carrier(pattern) ||
        atom_structural_may_have_internal_tag(pattern))
        return NULL;
    if (!later && pattern->expr.len > CETTA_INDEX_CHILD_TOKEN_LIMIT) {
        CettaSpacePathIndex *wide = path_wide_index(space, pattern, key, build);
        if (wide) {
            *chosen = true;
            return wide;
        }
    }
    PathQueryFrame local[16];
    PathQueryFrame *frames = local;
    size_t depth = 1u, capacity = 16u;
    frames[0] = (PathQueryFrame){.term = pattern, .passed = SIZE_MAX};
    AtomPairMemory without = {0};
    bool unbound = false;
    CettaSpacePathKeyKind kind = CETTA_SPACE_PATH_SYMBOL_KEY;
    CettaExprIndex local_head_path[16];
    CettaExprIndex *head_path = NULL;
    size_t head_depth = 0u;
    CettaSpacePathKeyKind head_kind = CETTA_SPACE_PATH_SYMBOL_KEY;
    uint64_t head_key = 0u;
    bool found = false;
    while (depth != 0u) {
        PathQueryFrame *frame = &frames[depth - 1u];
        if (frame->child == frame->term->expr.len) {
            if (frame->passed == passed)
                atom_pair_memory_finish(&without,
                                        atom_pair(frame->term, frame->term),
                                        frame->begun);
            depth--;
            if (depth != 0u)
                frames[depth - 1u].child++;
            continue;
        }
        Atom *child = frame->term->expr.elems[frame->child];
        if (child && child->kind == ATOM_VAR)
            unbound = true;
        /* Past the trie's levels a bound value is keyed though no variable
         * precedes it: the trie holds every occurrence below there in one leaf. */
        if ((unbound || depth > CETTA_INDEX_DEPTH_LIMIT) &&
            path_query_key(child, &kind, key)) {
            if (frame->child != 0u) {
                if (passed-- == 0u) {
                    found = true;
                    break;
                }
            }
            /* A rigid nested head is useful when no later value is bound.
             * Prefer the first bound value over its surrounding constructor. */
            else if (!head_path) {
                head_depth = depth;
                head_kind = kind;
                head_key = *key;
                head_path = depth <= 16u ? local_head_path
                    : cetta_malloc(depth * sizeof(*head_path));
                for (size_t position = 0u; position < depth; position++)
                    head_path[position] = frames[position].child;
            }
        }
        if (child && child->kind == ATOM_EXPR && !atom_has_vars(child)) {
            /* An exact ground tree has one structural key however
             * deep: after a variable a term holding a term is the coordinate
             * itself, where its deepest leaf would ask for a path as deep as
             * the term.  A flat one is keyed by its first leaf after its
             * head: an occurrence whose term there holds variables is then a miss
             * unless the leaf the key reads is open in it, where keyed whole
             * it would stay a candidate.  Before any variable a ground term
             * holds no coordinate to find. */
            if (unbound && frame->child != 0u && path_term_holds_term(child) &&
                path_query_term_key(space->native.universe, child, key) &&
                passed-- == 0u) {
                kind = CETTA_SPACE_PATH_TERM_KEY;
                found = true;
                break;
            }
            if (!unbound) {
                frame->child++;
                continue;
            }
        }
        if (child && child->kind == ATOM_EXPR &&
            !atom_pair_memory_knows(&without, atom_pair(child, child))) {
            if (depth == capacity) {
                if (capacity > SIZE_MAX / sizeof(*frames) / 2u)
                    cetta_oom(SIZE_MAX);
                capacity *= 2u;
                PathQueryFrame *next = cetta_malloc(capacity * sizeof(*next));
                memcpy(next, frames, depth * sizeof(*next));
                if (frames != local)
                    free(frames);
                frames = next;
            }
            frames[depth++] = (PathQueryFrame){
                .term = child, .passed = unbound ? passed : SIZE_MAX,
                .begun = atom_pair_memory_begin(&without, child->expr.len)};
        } else {
            frame->child++;
        }
    }
    /* A pattern whose bound scalars all lead: its first one.  A pattern
     * wider than the elements the trie reads is keyed by a bound value past
     * them, which the trie cannot select by: the last before its first
     * variable there, nearest the values that tell such occurrences apart; then by
     * its first bound value, as any other. */
    CettaExprIndex lead_first =
        pattern->expr.len > CETTA_INDEX_CHILD_TOKEN_LIMIT
            ? CETTA_INDEX_CHILD_TOKEN_LIMIT : 1u;
    CettaExprIndex lead_last = pattern->expr.len;
    for (CettaExprIndex position = lead_first;
         lead_first > 1u && position < pattern->expr.len; position++) {
        if (pattern->expr.elems[position]->kind == ATOM_VAR) {
            lead_last = position;
            break;
        }
    }
    for (unsigned round = 0u; !found && !later && !head_path && round < 2u; round++) {
        CettaExprIndex from = round == 0u ? lead_first : 1u;
        CettaExprIndex to = round == 0u ? lead_last : lead_first;
        for (CettaExprIndex step = from; step < to; step++) {
            /* Past the window, from the last bound value back. */
            CettaExprIndex position = round == 0u && lead_first > 1u
                ? (CettaExprIndex)(to - 1u - (step - from)) : step;
            bool keyed = path_query_key(pattern->expr.elems[position], &kind, key);
            if (!keyed && path_query_term_key(space->native.universe,
                                              pattern->expr.elems[position], key)) {
                kind = CETTA_SPACE_PATH_TERM_KEY;
                keyed = true;
            }
            if (keyed) {
                frames[0] = (PathQueryFrame){.term = pattern, .child = position};
                depth = 1u;
                found = true;
                break;
            }
        }
    }
    /* With nothing else bound, a bound number head is the coordinate: the
     * head trie selects by symbol heads only. */
    if (!found && !later && !head_path &&
        path_query_key(pattern->expr.elems[0], &kind, key) &&
        kind == CETTA_SPACE_PATH_NUMBER_KEY) {
        frames[0] = (PathQueryFrame){.term = pattern, .child = 0u};
        depth = 1u;
        found = true;
    }
    bool selected_head = !found && !later && head_path;
    if (selected_head) {
        depth = head_depth;
        kind = head_kind;
        *key = head_key;
        found = true;
    }
    CettaSpacePathIndex *index = NULL;
    *chosen = found;
    if (found) {
        /* Lookups borrow this path only for the call; a new index copies
         * its description. Deep paths keep the dynamically sized buffer. */
        CettaExprIndex local_path[16];
        CettaExprIndex *path = depth <= 16u ? local_path
            : cetta_malloc(depth * sizeof(*path));
        for (size_t position = 0u; position < depth; position++)
            path[position] = selected_head
                ? head_path[position] : frames[position].child;
        index = path_index_for(space, kind, path, depth,
                               path_query_headed(pattern), build);
        if (path != local_path)
            free(path);
    }
    if (frames != local)
        free(frames);
    if (head_path != local_head_path)
        free(head_path);
    atom_pair_memory_end(&without);
    return index;
}

/* The index of a nested pattern's coordinate NUMBER: 1 its leading scalar,
 * then those after its first.  *EXISTS: whether there is one. */
static CettaSpacePathIndex *path_numbered_coordinate(Space *space, Atom *pattern,
        size_t number, uint64_t *key, bool build, bool *exists) {
    if (number != 1u)
        return path_coordinate(space, pattern, number - 1u, key, build, exists);
    CettaSpacePathKeyKind kind = CETTA_SPACE_PATH_SYMBOL_KEY;
    CettaExprIndex lead = 1u;
    *exists = path_query_headed(pattern) && pattern->expr.len > 1u &&
        path_query_key(pattern->expr.elems[1], &kind, key);
    return *exists ? path_index_for(space, kind, &lead, 1u, true, build) : NULL;
}

/* The index of a pattern's first coordinate. */
static inline CettaSpacePathIndex *path_demand(Space *space, Atom *pattern,
                                             uint64_t *key, bool build, bool *chosen) {
    return path_coordinate(space, pattern, 0u, key, build, chosen);
}

/* The first coordinate of a nested pattern need not tell the occurrences
 * apart: the stored terms may hold variables there, or all hold one value.
 * Where its index FIRST offers N occurrences, open ones counted, the index of
 * a later coordinate offering fewer serves, with its key in *KEY.  Another
 * index is built, when `build` asks, once broad reads have read as many
 * occurrences as its build reads. */
static __attribute__((noinline)) CettaSpacePathIndex *path_narrower_index(
        Space *space, Atom *pattern, CettaSpacePathIndex *first, CettaCount n,
        uint64_t *key, bool build) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *ref = getenv("CETTA_NESTED_LEAD_REFERENCE");
        enabled = !ref || !*ref || strcmp(ref, "0") == 0;
    }
    if (!enabled || path_flat_shape(pattern) != 0u)
        return first;
    PathPosting *posting, *open;
    CettaCount open_len;
    SymbolId head = path_query_head(pattern);
    CettaSpacePathIndex *best = first;
    for (size_t number = 1u; number < PATH_COORDINATES_COMPARED &&
                             n > PATH_RENT_FREE_OCCURRENCES; number++) {
        uint64_t other_key = 0u;
        bool exists = false;
        CettaSpacePathIndex *other = path_numbered_coordinate(space, pattern, number,
                                                              &other_key, false, &exists);
        if (!exists && number != 1u)
            break;
        if (exists && !other) {
            first->lead_rent += n - PATH_RENT_FREE_OCCURRENCES;
            if (!build || first->lead_rent < space->native.len - space->native.marked)
                break;
            first->lead_rent = 0u;
            other = path_numbered_coordinate(space, pattern, number, &other_key, true, &exists);
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NESTED_LEAD_BUILD);
        }
        CettaCount offer = other ? path_offer(other, other_key, head, pattern->expr.len,
                                              &posting, &open, &open_len) : n;
        if (offer < n) {
            best = other;
            n = offer;
            *key = other_key;
        }
    }
    if (best != first)
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NESTED_LEAD_CHOSEN);
    return best;
}

static bool path_generation_current(const Space *space) {
    return path_directory_current(space, space->native.len);
}

/* A term hash cannot select among rows open somewhere in the term.
 * Compare a bounded number of rigid constructors of these rows, in
 * their original order (ScopedRigidPaths.refine_exact). Every recursive
 * call spends one unit, including a visit through a shared subterm.
 * Numeric equality and variable constraints stay with the matcher. */
enum { PATH_RIGID_VISITS = 24u };

static bool path_rigid_clash(const TermUniverse *universe, const CettaTermHdr *row,
                             const Atom *query, unsigned *remaining) {
    if (!row || !query || !*remaining)
        return false;
    --*remaining;
    if (row->tag == ATOM_SYMBOL && query->kind == ATOM_SYMBOL)
        return row->sym_or_head != atom_symbol_current_id(query);
    if (row->tag == ATOM_VAR || query->kind == ATOM_VAR)
        return false;
    if (tu_hdr_is_carrier(universe, row) || atom_is_carrier(query))
        return false;
    if (row->tag != ATOM_EXPR || query->kind != ATOM_EXPR)
        return (row->tag == ATOM_SYMBOL && query->kind == ATOM_EXPR) ||
               (query->kind == ATOM_SYMBOL && row->tag == ATOM_EXPR);
    if ((row->aux32 & CETTA_TERM_HDR_DATA_MASK) != query->expr.len)
        return true;
    CettaExprIndex first = 0u;
    if (row->sym_or_head != SYMBOL_ID_NONE && query->expr.len &&
        query->expr.elems[0] && query->expr.elems[0]->kind == ATOM_SYMBOL) {
        if (row->sym_or_head != atom_symbol_current_id(query->expr.elems[0]))
            return true;
        first = 1u;
    }
    for (CettaExprIndex i = first; *remaining && i < query->expr.len; ++i) {
        const Atom *child = query->expr.elems[i];
        if (!child || child->kind == ATOM_VAR) {
            --*remaining;
            continue;
        }
        AtomId id = tu_child_from_header(universe, row, i);
        if (path_rigid_clash(universe, tu_hdr(universe, id), child, remaining))
            return true;
    }
    return false;
}

/* The candidates of a query that reads open occurrences: its key's posting merged
 * in source order with the open occurrences every query reads and, in a headed
 * index, the open occurrences of its head, each open occurrence every query reads
 * refuted by its head where it has one. */
static __attribute__((noinline)) CettaCount path_merge_open_occurrences(
    Space *space, CettaSpacePathIndex *index, PathPosting *posting,
    CettaCount known, PathPosting *headed, CettaCount headed_len,
    SymbolId query_head, CettaCount candidates, CettaIndex *positions, const Atom *probe) {
    CettaCount exact_next = 0u, general_next = 0u, own_next = 0u;
    CettaCount retained = 0u;
    for (CettaCount position = 0u; position < candidates; position++) {
        CettaIndex exact = exact_next < known
            ? posting_at(posting, exact_next) : PATH_POSITION_END;
        CettaIndex general = general_next < index->uncertain.len
            ? posting_at(&index->uncertain, general_next) : PATH_POSITION_END;
        CettaIndex own = headed && own_next < headed_len
            ? posting_at(headed, own_next) : PATH_POSITION_END;
        CettaIndex source_position;
        bool uncertain = true;
        if (exact <= general && exact <= own) {
            source_position = exact;
            exact_next++;
            uncertain = false;
        } else if (general <= own) {
            source_position = general;
            general_next++;
        } else {
            source_position = own;
            own_next++;
        }
        /* Uncertainty at the selected field does not erase a rigid outer
         * symbol. Refute its clash without entering the full matcher; variable
         * heads, tag-headed private carriers and unrecorded occurrences stay candidates.
         * Keyed postings keep their existing canonical check without a second
         * occurrence read. TermPathPostingRefinement proves that selectively refining
         * uncertain postings preserves the ordered matching occurrences. */
        if (uncertain && query_head != SYMBOL_ID_NONE) {
            AtomId occurrence_id = space_get_atom_id_at64(space, source_position);
            const CettaTermHdr *header = tu_hdr(space->native.universe, occurrence_id);
            if (header && header->tag == ATOM_EXPR &&
                header->sym_or_head != SYMBOL_ID_NONE &&
                header->sym_or_head != query_head)
                continue;
            if (probe) {
                unsigned remaining = PATH_RIGID_VISITS;
                if (path_rigid_clash(space->native.universe, header, probe, &remaining))
                    continue;
            }
            /* An occurrence kept only in decoded form (one holding a space or another
             * identity-bearing value) refutes by its head the same way. */
            if (!header) {
                const Atom *atom = term_universe_peek_atom(
                    space->native.universe, occurrence_id);
                if (atom && atom->kind == ATOM_EXPR && atom->expr.len > 0u &&
                    atom->expr.elems[0]->kind == ATOM_SYMBOL &&
                    atom_symbol_current_id(atom->expr.elems[0]) != query_head)
                    continue;
            }
        }
        positions[retained++] = source_position;
    }
    return retained;
}

/* ── Choosing among a flat shape's columns ─────────────────────────────── */

/* A flat shape whose lookups bind several columns after its first variable
 * reads, of the indexes the space keeps for those columns, the one whose
 * posting for the lookup's key is shortest.  The occurrences its lookups read
 * beyond a few each, while some column has no index, are rent toward one:
 * once the rent reaches the occurrences a build reads, the space's live occurrences, the
 * next column is built, a column whose key has changed between lookups (a
 * value bound from outside) before a constant one.  A lookup that reads a
 * few occurrences pays nothing, so a shape already served by a selective column
 * builds nothing more.
 *
 * The index bought serves every head of the shape, as one index of the
 * column does, and its build reads each live occurrence once; the shape's rent is
 * paid by the lookups of every head, which the purchase serves alike, so
 * the rent is weighed against exactly the occurrences the purchase reads.
 * Counted in occurrences beyond the few a lookup reads free, and when the built
 * column serves the shape's lookups within those few, buying when the rent
 * reaches the build costs at most twice the cheaper of building at the
 * shape's first lookup and never building, plus one lookup's occurrences
 * (rentOrBuyVar_le_two_mul_opt_add, Mettapedia's RelationStoreRentOrBuy):
 * however many lookups come, of however many heads. */
#define PATH_SHAPES_KEPT 16u

struct CettaSpacePathShape {
    CettaSpacePathShape *next;
    uint64_t shape;
    CettaCount rent;
    /* Bit p: the key at position p changed between two lookups. */
    uint32_t varied;
    /* The key each column held at the last lookup. */
    uint64_t last[];
};

static void path_shapes_clear(Space *space) {
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    CettaSpacePathShape *shape = space->match_backend.native.path_shapes;
    space->match_backend.native.path_shapes = NULL;
    while (shape) {
        CettaSpacePathShape *next = shape->next;
        size_t bytes = sizeof(*shape) + (size_t)(shape->shape & 0xffu) * sizeof(shape->last[0]);
        if (directory)
            directory->bytes -= bytes;
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_FREE_BYTES, bytes);
        free(shape);
        shape = next;
    }
}


/* A flat shape's columns after its first variable: bit p for a value keyed
 * by itself at position p.  A bound number head is a column too: a symbol
 * head already restricts every offer to its occurrences, but nothing selects by a
 * number head unless its own position is keyed, and it can be the most
 * selective value of the pattern. */
static uint32_t path_shape_columns(uint64_t shape) {
    size_t len = (size_t)(shape & 0xffu);
    uint32_t columns = 0u;
    bool unbound = false;
    if (len > 0u && ((shape >> 8u) & 3u) == 3u)
        columns |= UINT32_C(1);
    for (size_t position = 0u; position < len; position++) {
        uint64_t code = (shape >> (8u + 2u * position)) & 3u;
        if (code == 1u)
            unbound = true;
        else if (unbound && (code == 2u || code == 3u))
            columns |= UINT32_C(1) << position;
    }
    return columns;
}

/* A flat shape's keyed columns after its head, bound before or after its
 * variables: bit p for a value keyed by itself at position p. */
static uint32_t path_shape_keyed_columns(uint64_t shape) {
    size_t len = (size_t)(shape & 0xffu);
    uint32_t columns = 0u;
    for (size_t position = 1u; position < len; position++) {
        uint64_t code = (shape >> (8u + 2u * position)) & 3u;
        if (code == 2u || code == 3u)
            columns |= UINT32_C(1) << position;
    }
    return columns;
}

static uint64_t path_column_key(const Atom *pattern, unsigned position) {
    CettaSpacePathKeyKind kind;
    uint64_t key = 0u;
    (void)path_query_key(pattern->expr.elems[position], &kind, &key);
    return key;
}

/* The state of a flat shape, made at its first lookup with an unserved
 * column; NULL once the space keeps PATH_SHAPES_KEPT shapes. */
static CettaSpacePathShape *path_shape_state(Space *space, uint64_t shape,
                                            const Atom *pattern, uint32_t columns) {
    size_t kept = 0u;
    for (CettaSpacePathShape *state = space->match_backend.native.path_shapes;
         state; state = state->next, kept++) {
        if (state->shape == shape)
            return state;
    }
    if (kept >= PATH_SHAPES_KEPT)
        return NULL;
    CettaSpacePathShape *state = cetta_malloc(
        sizeof(*state) + (size_t)pattern->expr.len * sizeof(state->last[0]));
    *state = (CettaSpacePathShape){
        .next = space->match_backend.native.path_shapes, .shape = shape,
    };
    for (CettaExprIndex position = 0u; position < pattern->expr.len; position++)
        state->last[position] = (columns >> position) & 1u
            ? path_column_key(pattern, (unsigned)position) : 0u;
    space->match_backend.native.path_shapes = state;
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (!directory)
        abort();
    size_t bytes = sizeof(*state) + (size_t)pattern->expr.len * sizeof(state->last[0]);
    if (bytes > SIZE_MAX - directory->bytes)
        cetta_oom(SIZE_MAX);
    directory->bytes += bytes;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_ALLOC_BYTES, bytes);
    return state;
}

/* Of the indexes the space keeps for a flat pattern's columns, headed or
 * not as its head asks (path_query_headed), the one offering the fewest
 * occurrences, with its key and offer (only indexes without open occurrences when
 * `closed`).  `served` gets a bit for each column some index keeps.  NULL
 * when none qualifies. */
static CettaSpacePathIndex *path_shortest_offer(Space *space, const Atom *pattern,
                                                uint32_t columns, bool closed,
                                                uint64_t *key_out, CettaCount *offer_out,
                                                uint32_t *served_out) {
    bool headed = path_query_headed(pattern);
    SymbolId head = path_query_head(pattern);
    CettaSpacePathIndex *best = NULL;
    CettaCount best_offer = 0u;
    uint32_t served = 0u;
    for (CettaSpacePathIndex *index = space->match_backend.native.path_indexes;
         index; index = index->next) {
        if (index->headed != headed || index->path_len != 1u ||
            index->path[0] >= 32u || !((columns >> index->path[0]) & 1u))
            continue;
        CettaSpacePathKeyKind kind;
        uint64_t key = 0u;
        if (!path_query_key(pattern->expr.elems[index->path[0]], &kind, &key) ||
            kind != index->kind)
            continue;
        served |= UINT32_C(1) << index->path[0];
        if (closed && index->uncertain_len != 0u)
            continue;
        PathPosting *posting, *open;
        CettaCount open_len;
        CettaCount offer = path_offer(index, key, head, pattern->expr.len,
                                      &posting, &open, &open_len);
        if (!best || offer < best_offer) {
            best = index;
            best_offer = offer;
            *key_out = key;
        }
    }
    *offer_out = best_offer;
    *served_out = served;
    return best;
}

/* A lookup of a flat shape with several columns: its shortest offer, after
 * the rent its lookups have paid has bought the next column's index, when
 * `build` lets it.  NULL while no column has one: the first is the one its
 * caller builds. */
static CettaSpacePathIndex *path_choose_column(Space *space, Atom *pattern,
                                               uint64_t shape, uint32_t columns,
                                               uint64_t *key, bool build) {
    CettaCount offer = 0u;
    uint32_t served = 0u;
    CettaSpacePathIndex *index = path_shortest_offer(space, pattern, columns, false,
                                                     key, &offer, &served);
    uint32_t unserved = columns & ~served;
    if (!index || !unserved || !build || offer <= PATH_RENT_FREE_OCCURRENCES)
        return index;
    CettaSpacePathShape *state = path_shape_state(space, shape, pattern, columns);
    if (!state)
        return index;
    for (uint32_t rest = columns; rest; rest &= rest - 1u) {
        unsigned position = (unsigned)__builtin_ctz(rest);
        uint64_t column_key = path_column_key(pattern, position);
        if (state->last[position] != column_key)
            state->varied |= UINT32_C(1) << position;
        state->last[position] = column_key;
    }
    state->rent += offer - PATH_RENT_FREE_OCCURRENCES;
    if (state->rent < space->native.len - space->native.marked)
        return index;
    state->rent = 0u;
    uint32_t next = unserved & state->varied ? unserved & state->varied : unserved;
    unsigned position = (unsigned)__builtin_ctz(next);
    CettaSpacePathKeyKind kind = CETTA_SPACE_PATH_SYMBOL_KEY;
    uint64_t next_key = 0u;
    (void)path_query_key(pattern->expr.elems[position], &kind, &next_key);
    CettaExprIndex path[1] = {position};
    CettaSpacePathIndex *bought = path_index_for(space, kind, path, 1u,
        path_query_headed(pattern), true);
    if (!bought)
        return index;
    PathPosting *posting, *open;
    CettaCount open_len;
    if (path_offer(bought, next_key, path_query_head(pattern), pattern->expr.len,
                   &posting, &open, &open_len) < offer) {
        *key = next_key;
        return bought;
    }
    return index;
}

static bool path_candidates(Space *space, CettaSpacePathIndex *index, Atom *pattern,
                            uint64_t key, bool broad, CettaIndex **out,
                            CettaIndex *count);
static bool path_prepared_projection(Space *space, Atom *pattern,
                                     CettaIndex **out, CettaIndex *count);

bool space_path_index_candidates(Space *space, Atom *pattern,
                                CettaIndex **out, CettaIndex *count) {
    SPACE_MAINTAIN(maintenance, space);
    space_dense_settle_for_pattern(space, pattern);
    if (!space || !space->native.universe || !out || !count || space->overlay_base ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        !space_path_index_may_select(pattern))
        return false;
    Space *budget_space __attribute__((cleanup(path_budget_query_leave))) = space;
    if (space->match_backend.native.path_query_depth == UINT32_MAX)
        abort();
    space->match_backend.native.path_query_depth++;
    if (!path_generation_current(space))
        space_path_indexes_retire(space);
    if (space->match_backend.native.path_directory &&
        space->match_backend.native.path_directory->projections &&
        path_prepared_projection(space, pattern, out, count))
        return true;
    uint64_t key = 0u;
    uint64_t shape = path_flat_shape(pattern);
    uint32_t columns = shape ? path_shape_columns(shape) : 0u;
    CettaSpacePathIndex *index = columns & (columns - 1u)
        ? path_choose_column(space, pattern, shape, columns, &key, true) : NULL;
    bool headed = path_query_headed(pattern);
    if (shape && !index) {
        for (CettaSpacePathIndex *known = space->match_backend.native.path_indexes;
             known; known = known->next) {
            if (known->shape != shape || known->path_len != 1u ||
                known->headed != headed)
                continue;
            CettaSpacePathKeyKind kind;
            if (path_query_key(pattern->expr.elems[known->path[0]], &kind, &key) &&
                kind == known->kind)
                index = known;
            break;
        }
    }
    if (!index) {
        bool chosen = false;
        index = path_demand(space, pattern, &key, true, &chosen);
        if (index && shape)
            index->shape = shape;
    }
    if (!index)
        return false;
    return path_candidates(space, index, pattern, key, false, out, count);
}

/* The occurrences an index offers a query under `key`: the key's posting and the
 * open occurrences the query reads, in slot order, for a query headed by
 * QUERY_HEAD over QUERY_LEN elements (SYMBOL_ID_NONE, for an unheaded
 * index, when no symbol heads it).  A broad offer, three quarters of the
 * occurrences or more, is declined unless `broad` admits it. */
static bool path_candidates_head(Space *space, const Atom *probe, CettaSpacePathIndex *index,
                                 SymbolId query_head, CettaExprLen query_len,
                                 uint64_t key, bool broad,
                                 CettaIndex **out, CettaIndex *count) {
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_LOOKUP);
    PathPosting *posting, *headed;
    CettaCount headed_len;
    CettaCount candidates = path_offer(index, key, query_head, query_len,
                                       &posting, &headed, &headed_len);
    if (probe && candidates > PATH_RENT_FREE_OCCURRENCES) {
        CettaSpacePathIndex *narrower = path_narrower_index(space, (Atom *)probe, index,
                                                            candidates, &key, true);
        if (narrower != index) {
            index = narrower;
            candidates = path_offer(index, key, query_head, query_len,
                                    &posting, &headed, &headed_len);
        }
    }
    path_budget_touch(index);
    CettaCount known = posting ? posting->len : 0u;
    if (!broad && path_offer_too_broad(space, candidates)) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_BROAD_DECLINE);
        return false;
    }
    if (candidates > SIZE_MAX / sizeof(CettaIndex))
        cetta_oom(SIZE_MAX);
    CettaIndex *positions = candidates
        ? cetta_malloc((size_t)candidates * sizeof(*positions)) : NULL;
    CettaCount open_len = index->uncertain.len + headed_len;
    if (open_len == 0u) {
        for (CettaCount next = 0u; next < known; next++)
            positions[next] = posting_at(posting, next);
        *out = positions;
        *count = known;
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_CANDIDATE,
                               known);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES, known);
        return true;
    }
    /* Refine only when open rows dominate. Captured demands carry a key
     * instead of a live query and retain their original posting. */
    const Atom *refine = NULL;
    if (probe && index->kind == CETTA_SPACE_PATH_TERM_KEY &&
        open_len > known + PATH_RENT_FREE_OCCURRENCES) {
        static _Thread_local int enabled = -1;
        if (enabled < 0) {
            const char *ref = getenv("CETTA_RIGID_PATH_REFERENCE");
            enabled = !ref || !*ref || strcmp(ref, "0") == 0;
        }
        if (enabled)
            refine = probe;
    }
    CettaCount retained = path_merge_open_occurrences(space, index, posting, known,
        headed, headed_len, query_head, candidates, positions, refine);
    *out = positions;
    *count = retained;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_CANDIDATE,
                           retained);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES, retained);
    return true;
}

static bool path_candidates(Space *space, CettaSpacePathIndex *index, Atom *pattern,
                            uint64_t key, bool broad, CettaIndex **out,
                            CettaIndex *count) {
    return path_candidates_head(space, broad ? NULL : pattern, index, path_query_head(pattern),
                                pattern->expr.len, key, broad, out, count);
}

/* A read's demand of an index: the index, its key, and the head and length
 * of the query, which a headed index mixes into the key and whose head
 * refutes its open occurrences.  One allocation, the path after it. */
struct CettaSpacePathDemand {
    CettaSpacePathKeyKind kind;
    bool headed;
    SymbolId query_head;
    CettaExprLen query_len;
    uint64_t key;
    size_t depth;
    CettaExprIndex path[];
};

static size_t path_demand_bytes(size_t depth) {
    return sizeof(CettaSpacePathDemand) + depth * sizeof(CettaExprIndex);
}

CettaSpacePathDemand *space_path_index_offer(Space *space, Atom *pattern,
                                             CettaCount *price, bool *wanted) {
    SPACE_MAINTAIN(maintenance, space);
    *wanted = false;
    if (!space || !space->native.universe || !pattern || space->overlay_base ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        !space_path_index_may_select(pattern))
        return NULL;
    SpaceMatchNativeState *st = &space->match_backend.native;
    Space *budget_space __attribute__((cleanup(path_budget_query_leave))) = space;
    if (st->path_query_depth == UINT32_MAX)
        abort();
    st->path_query_depth++;
    if (!path_generation_current(space))
        space_path_indexes_retire(space);
    uint64_t key = 0u, shape = path_flat_shape(pattern);
    uint32_t columns = shape ? path_shape_columns(shape) : 0u, served = 0u;
    CettaCount offer = 0u;
    CettaSpacePathIndex *index = columns & (columns - 1u)
        ? path_shortest_offer(space, pattern, columns, false, &key, &offer,
                              &served)
        : NULL;
    bool chosen = index != NULL;
    if (!index)
        index = path_demand(space, pattern, &key, false, &chosen);
    /* Reads have walked as many occurrences for want of an index as a build reads:
     * this read's is built. */
    if (!index && chosen &&
        st->path_rent >= space->native.len - space->native.marked) {
        st->path_rent = 0u;
        index = path_demand(space, pattern, &key, true, &chosen);
    }
    *wanted = chosen;
    if (!index)
        return NULL;
    SymbolId query_head = path_query_head(pattern);
    PathPosting *posting, *headed;
    CettaCount headed_len;
    *price = path_offer(index, key, query_head, pattern->expr.len, &posting,
                        &headed, &headed_len);
    if (*price > PATH_RENT_FREE_OCCURRENCES) {
        index = path_narrower_index(space, pattern, index, *price, &key, false);
        *price = path_offer(index, key, query_head, pattern->expr.len, &posting,
                            &headed, &headed_len);
    }
    CettaSpacePathDemand *demand = cetta_malloc(path_demand_bytes(index->path_len));
    *demand = (CettaSpacePathDemand){
        .kind = index->kind, .headed = index->headed, .query_head = query_head,
        .query_len = pattern->expr.len, .key = key, .depth = index->path_len,
    };
    memcpy(demand->path, index->path, index->path_len * sizeof(*index->path));
    return demand;
}

bool space_path_index_demand_occurrences(Space *space,
                                  const CettaSpacePathDemand *demand,
                                  CettaIndex **out, CettaCount *count) {
    SPACE_MAINTAIN(maintenance, space);
    *out = NULL;
    *count = 0u;
    if (!path_generation_current(space))
        return false;
    Space *budget_space __attribute__((cleanup(path_budget_query_leave))) = space;
    if (space->match_backend.native.path_query_depth == UINT32_MAX)
        abort();
    space->match_backend.native.path_query_depth++;
    CettaSpacePathIndex *index = path_index_find(
        space, demand->kind, demand->path, demand->depth, demand->headed);
    /* An open occurrence is refuted by its head, read at its logical position
     * (path_merge_open_occurrences): not while occurrences are marked. */
    if (!index || (space->native.marked != 0u && index->uncertain_len != 0u))
        return false;
    return path_candidates_head(space, NULL, index, demand->query_head,
                                demand->query_len, demand->key, true, out,
                                count);
}

CettaSpacePathDemand *space_path_index_demand_copy(
        const CettaSpacePathDemand *demand) {
    size_t bytes = path_demand_bytes(demand->depth);
    CettaSpacePathDemand *copy = cetta_malloc(bytes);
    memcpy(copy, demand, bytes);
    return copy;
}

void space_path_index_rent(Space *space, CettaCount occurrence_count) {
    SPACE_MAINTAIN(maintenance, space);
    CettaCount *rent = &space->match_backend.native.path_rent;
    *rent = occurrence_count > UINT64_MAX - *rent ? UINT64_MAX : *rent + occurrence_count;
}

static bool path_lead_candidates(Space *space, Atom *pattern, bool build,
                                 bool rigid_variables, CettaIndex **out, CettaIndex *count) {
    SPACE_MAINTAIN(maintenance, space);
    space_dense_settle_for_pattern(space, pattern);
    if (!space || !space->native.universe || !out || !count || space->overlay_base ||
        space->native.marked != 0u ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        !pattern || pattern->kind != ATOM_EXPR || pattern->expr.len < 2u ||
        !pattern->expr.elems[0] || pattern->expr.elems[0]->kind != ATOM_SYMBOL ||
        atom_structural_may_have_list_carrier(pattern) ||
        atom_structural_may_have_internal_tag(pattern))
        return false;
    Space *budget_space __attribute__((cleanup(path_budget_query_leave))) = space;
    if (space->match_backend.native.path_query_depth == UINT32_MAX)
        abort();
    space->match_backend.native.path_query_depth++;
    if (!path_generation_current(space))
        space_path_indexes_retire(space);
    if (rigid_variables && atom_has_vars(pattern)) {
        for (CettaExprIndex p = 1u; p < pattern->expr.len; p++) {
            const Atom *column = pattern->expr.elems[p];
            if (!column || column->kind != ATOM_VAR)
                continue;
            CettaSpacePathIndex *index = path_index_for(space, CETTA_SPACE_PATH_VARIABLE_KEY,
                                                        &p, 1u, true, build);
            return index && path_candidates(space, index, pattern, var_id_mix(column->var_id),
                                             true, out, count);
        }
    }
    if (build && pattern->expr.len > CETTA_INDEX_CHILD_TOKEN_LIMIT) {
        uint64_t key = 0u;
        CettaSpacePathIndex *wide = path_wide_index(space, pattern, &key, true);
        if (wide)
            return path_candidates(space, wide, pattern, key, true, out, count);
    }
    /* A flat pattern binding several columns reads the one whose posting is
     * shortest, as a lookup of its shape does. */
    uint64_t shape = path_flat_shape(pattern);
    uint32_t columns = shape ? path_shape_keyed_columns(shape) : 0u;
    if (columns & (columns - 1u)) {
        uint64_t key = 0u;
        CettaSpacePathIndex *index = path_choose_column(space, pattern, shape,
                                                        columns, &key, build);
        if (index)
            return path_candidates(space, index, pattern, key, true, out, count);
    }
    for (CettaExprIndex position = 1u; position < pattern->expr.len; position++) {
        CettaSpacePathKeyKind kind;
        uint64_t key = 0u;
        bool keyed = path_query_key(pattern->expr.elems[position], &kind, &key);
        if (!keyed && path_query_term_key(space->native.universe,
                                          pattern->expr.elems[position], &key)) {
            kind = CETTA_SPACE_PATH_TERM_KEY;
            keyed = true;
        }
        if (!keyed)
            continue;
        CettaExprIndex path[1] = {position};
        CettaSpacePathIndex *index = path_index_for(space, kind, path, 1u,
                                                    true, build);
        return index && path_candidates(space, index, pattern, key, true, out, count);
    }
    return false;
}

bool space_path_index_lead_candidates(Space *space, Atom *pattern, bool build,
                                      CettaIndex **out, CettaIndex *count) {
    return path_lead_candidates(space, pattern, build, false, out, count);
}

bool space_path_index_equal_candidates(Space *space, Atom *term, bool build,
                                       CettaIndex **out, CettaIndex *count) {
    return path_lead_candidates(space, term, build, true, out, count);
}

/* The index that has the occurrences of READ's key alone in a posting, or in none:
 * they are *posting, NULL for none. */
static CettaSpacePathIndex *path_posting_find(Space *space, const CettaSpacePostingRead *read,
                                              CettaSpacePathKeyKind *kind, uint64_t *key,
                                              PathPosting **posting) {
    if (!space || !read || !space->native.universe || space->overlay_base ||
        space->native.marked || !path_generation_current(space))
        return NULL;
    if (!read->column || read->column >= read->length || read->head == SYMBOL_ID_NONE)
        return NULL;
    *kind = read->form == CETTA_SPACE_POSTING_INTEGER
        ? CETTA_SPACE_PATH_NUMBER_KEY : CETTA_SPACE_PATH_SYMBOL_KEY;
    *key = read->word;
    if (read->form == CETTA_SPACE_POSTING_ATOM && !path_query_key(read->key, kind, key))
        return NULL;
    CettaSpacePathIndex *index = path_index_find(space, *kind, &read->column, 1u, true);
    if (!index && (read->form != CETTA_SPACE_POSTING_ATOM || path_exact_atom(read->key))) {
        const TermUniverse *universe = space->native.universe;
        *kind = CETTA_SPACE_PATH_PREFIX_KEY;
        index = path_index_find(space, *kind, &read->column, 1u, true);
        if (index)
            *key = path_prefix_mix(PATH_PREFIX_SEED,
                read->form == CETTA_SPACE_POSTING_INTEGER
                    ? tu_lookup_int(universe, (int64_t)read->word)
                    : term_universe_lookup_atom_id(universe,
                          read->form == CETTA_SPACE_POSTING_SYMBOL
                              ? atom_symbol_canonical((SymbolId)read->word) : read->key));
    }
    if (!index) return NULL;
    PathPosting *open;
    CettaCount open_len;
    CettaCount offer = path_offer(index, *key, read->head, read->length,
                                  posting, &open, &open_len);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_LOOKUP);
    if (offer != (*posting ? (*posting)->len : 0u)) return NULL;
    path_budget_touch(index);
    return index;
}

bool space_path_index_posting_open(Space *space, const CettaSpacePostingRead *read,
    CettaSpacePostingCursor *cursor) {
    SPACE_MAINTAIN(maintenance, space);
    if (!cursor) return false;
    CettaSpacePathKeyKind kind;
    uint64_t key;
    PathPosting *posting;
    CettaSpacePathIndex *index = path_posting_find(space, read, &kind, &key, &posting);
    if (!index) return false;
    *cursor = (CettaSpacePostingCursor){
        .placement = index->placement, .key = key,
        .head = read->head, .length = read->length, .column = read->column, .kind = kind,
        .ceiling = read->ceiling, .upper = posting ? posting->len : 0u,
    };
    return true;
}

uint32_t space_path_index_posting_few(Space *space, const CettaSpacePostingRead *read,
                                      CettaIndex *out, uint32_t most) {
    SPACE_MAINTAIN(maintenance, space);
    CettaSpacePathKeyKind kind;
    uint64_t key;
    PathPosting *posting;
    if (!path_posting_find(space, read, &kind, &key, &posting) ||
        (posting && posting->len > most))
        return UINT32_MAX;
    uint32_t count = 0u;
    while (posting && count < posting->len && posting_at(posting, count) < read->ceiling) {
        out[count] = posting_at(posting, count);
        count++;
    }
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_CANDIDATE, count);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES, count);
    return count;
}

static const PathPosting *path_posting_resume(Space *space, const CettaSpacePostingCursor *cursor) {
    if (space->native.marked || !path_generation_current(space)) return NULL;
    CettaSpacePathIndex *index = path_index_find(space, cursor->kind, &cursor->column, 1u, true);
    if (!index || index->placement != cursor->placement) return NULL;
    path_budget_newest(index);
    return path_query_posting(index, cursor->key, cursor->head, cursor->length);
}

bool space_path_index_posting_clip(Space *space, CettaSpacePostingCursor *cursor) {
    if (!space || !cursor || cursor->lower > cursor->upper) return false;
    SPACE_MAINTAIN(maintenance, space);
    if (cursor->lower == cursor->upper) return true;
    const PathPosting *posting = path_posting_resume(space, cursor);
    if (!posting || posting->len < cursor->upper) return false;
    CettaCount middle = cursor->lower + (cursor->upper - cursor->lower) / 2u;
    if (posting_at(posting, middle) < cursor->ceiling)
        cursor->lower = middle + 1u;
    else cursor->upper = middle;
    return true;
}

CettaSpacePostingStep space_path_index_posting_next(Space *space,
    CettaSpacePostingCursor *cursor, CettaIndex *out) {
    if (!space || !cursor || !out) return CETTA_SPACE_POSTING_STALE;
    SPACE_MAINTAIN(maintenance, space);
    if (cursor->lower != cursor->upper || cursor->next > cursor->upper)
        return CETTA_SPACE_POSTING_STALE;
    if (cursor->next == cursor->upper) return CETTA_SPACE_POSTING_END;
    const PathPosting *posting = path_posting_resume(space, cursor);
    if (!posting || posting->len < cursor->upper) return CETTA_SPACE_POSTING_STALE;
    *out = posting_at(posting, cursor->next++);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_CANDIDATE);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES);
    return CETTA_SPACE_POSTING_ITEM;
}

/* The columns of a bound prefix are exact: values only an equal one meets,
 * whose ids the universe looks up. */
enum { PATH_PREFIX_COLUMNS = 16u };

/* A bound prefix's occurrences from its headed index, for a query headed by HEAD
 * over LEN elements.  Occurrences open in the prefix are read by every probe of
 * their head: a probe that would read more of them than occurrences its key
 * holds, beyond the few a lookup reads free, is left to the trie, which
 * descends open occurrences by their shape. */
static bool path_prefix_offer(CettaSpacePathIndex *index, SymbolId head,
                              CettaExprLen len, uint64_t key, CettaCount *count) {
    PathPosting *posting, *open;
    CettaCount open_len;
    CettaCount offer = path_offer(index, key, head, len, &posting, &open, &open_len);
    CettaCount keyed = posting ? posting->len : 0u;
    if (offer - keyed > keyed + PATH_RENT_FREE_OCCURRENCES)
        return false;
    *count = offer;
    return true;
}

static bool path_prefix_occurrences(Space *space, CettaSpacePathIndex *index,
                             SymbolId head, CettaExprLen len, uint64_t key,
                             CettaIndex **out, CettaIndex *count) {
    CettaCount offer;
    return path_prefix_offer(index, head, len, key, &offer) &&
        path_candidates_head(space, NULL, index, head, len, key, true, out, count);
}

static bool path_projection_columns(const CettaExprIndex *columns, size_t count) {
    if (!columns || count < 2u || count > PATH_PREFIX_COLUMNS ||
        !columns[0] || columns[count - 1u] <= count)
        return false;
    for (size_t i = 1u; i < count; ++i)
        if (columns[i - 1u] >= columns[i]) return false;
    return true;
}

static bool path_projection_space(const Space *space) {
    return space && space->native.universe && !space->overlay_base && !space->native.marked &&
        (space->match_backend.kind == SPACE_ENGINE_NATIVE ||
         space->match_backend.kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT);
}

bool space_path_index_prepare_projection(Space *space, const CettaExprIndex *columns,
                                         size_t count) {
    if (!space || !path_projection_columns(columns, count)) return false;
    SPACE_MAINTAIN(maintenance, space);
    if (!path_projection_space(space)) return false;
    if (!path_generation_current(space)) space_path_indexes_retire(space);
    if (!path_index_for(space, CETTA_SPACE_PATH_PREFIX_KEY, columns, count, true, true))
        return false;
    path_budget_trim(space);
    return path_index_find(space, CETTA_SPACE_PATH_PREFIX_KEY, columns, count, true) != NULL;
}

struct CettaSpaceProjectionBuild {
    SpaceReadToken read;
    CettaSpacePathIndex *index;
    uint64_t universe_instance, universe_epoch;
    CettaCount next, end;
};

CettaSpaceProjectionBuild *space_path_index_projection_build_open(
    Space *space, const CettaExprIndex *columns, size_t count) {
    if (!space || !path_projection_columns(columns, count)) return NULL;
    SPACE_MAINTAIN(maintenance, space);
    if (!path_projection_space(space)) return NULL;
    if (!path_generation_current(space)) space_path_indexes_retire(space);
    if (path_index_find(space, CETTA_SPACE_PATH_PREFIX_KEY, columns, count, true)) return NULL;
    CettaSpaceProjectionBuild *build = cetta_fallible_malloc(sizeof(*build));
    if (!build) return NULL;
    CettaSpacePathIndex *index = path_index_create(
        space, CETTA_SPACE_PATH_PREFIX_KEY, columns, count, true);
    if (!index) {
        free(build);
        return NULL;
    }
    TermUniverse *universe = space->native.universe;
    *build = (CettaSpaceProjectionBuild){
        .read = space_read_token(space), .index = index,
        .universe_instance = universe->instance_id, .universe_epoch = universe->storage_epoch,
        .end = space->native.len,
    };
    return build;
}

void space_path_index_projection_build_free(CettaSpaceProjectionBuild *build) {
    if (!build) return;
    if (build->index) path_index_free(build->index);
    free(build);
}

uint64_t space_path_index_projection_build_advance(
    Space *space, CettaSpaceProjectionBuild **pending, uint64_t allowance) {
    if (!pending || !*pending || !allowance) return 0u;
    CettaSpaceProjectionBuild *build = *pending;
    CettaSpacePathIndex *index = build->index;
    SPACE_MAINTAIN(maintenance, space);
    uint64_t work = 0u;
    if (path_projection_space(space) && build->read.space == space &&
        space_read_token_is_current(build->read) && build->end == space->native.len &&
        index->universe == space->native.universe &&
        build->universe_instance == index->universe->instance_id &&
        build->universe_epoch == index->universe->storage_epoch) {
        CettaCount left = build->end - build->next;
        work = left < allowance ? left : allowance;
        path_index_fill(space, index, build->next, build->next + work);
        build->next += work;
        if (work == allowance) return work;
        if (!path_generation_current(space)) space_path_indexes_retire(space);
        /* Another ordinary reader could have bought this index during a cut. */
        if (!path_index_find(space, index->kind, index->path, index->path_len, index->headed)) {
            build->index = NULL;
            (void)path_index_install(space, index);
            path_budget_trim(space);
        }
    }
    space_path_index_projection_build_free(build);
    *pending = NULL;
    return work + 1u;
}

static uint64_t path_projection_key(const TermUniverse *universe, const Atom *pattern,
    const CettaExprIndex *columns, size_t count) {
    uint64_t key = PATH_PREFIX_SEED;
    for (size_t i = 0u; i < count; ++i) {
        AtomId id = term_universe_lookup_atom_id(universe, pattern->expr.elems[columns[i]]);
        key = path_prefix_mix(key, id);
    }
    return key;
}

static CettaSpacePathIndex *path_prepared_projection_offer(
    Space *space, const Atom *pattern, uint64_t *wanted) {
    if (!path_query_headed(pattern) || space->native.marked ||
        atom_structural_may_have_list_carrier(pattern) ||
        atom_structural_may_have_internal_tag(pattern)) return NULL;
    CettaExprIndex columns[PATH_PREFIX_COLUMNS];
    size_t ncolumns = 0u;
    for (CettaExprIndex i = 1u; i < pattern->expr.len; ++i) {
        if (!path_exact_atom(pattern->expr.elems[i])) continue;
        if (ncolumns == PATH_PREFIX_COLUMNS) return NULL;
        columns[ncolumns++] = i;
    }
    if (ncolumns < 2u || columns[ncolumns - 1u] <= ncolumns) return NULL;
    SymbolId head = path_query_head(pattern);
    CettaSpacePathIndex *index = path_index_find(space, CETTA_SPACE_PATH_PREFIX_KEY,
                                                columns, ncolumns, true);
    if (index) {
        uint64_t key = path_projection_key(space->native.universe, pattern, columns, ncolumns);
        CettaCount offer;
        if (path_prefix_offer(index, head, pattern->expr.len, key, &offer)) {
            *wanted = key;
            return index;
        }
        index = NULL;
    }

    /* A posting for a subset of the bound coordinates is still a sound
     * candidate filter. Compare its actual offer with the resident single
     * columns and keep every check in the authoritative matcher. */
    uint64_t best_key = 0u;
    CettaCount best_offer = UINT64_MAX;
    for (CettaSpacePathIndex *candidate = space->match_backend.native.path_indexes;
         candidate; candidate = candidate->next) {
        if (candidate->kind != CETTA_SPACE_PATH_PREFIX_KEY || !candidate->headed ||
            candidate->path_len < 2u || candidate->path_len >= ncolumns)
            continue;
        size_t bound = 0u, field = 0u;
        for (; field < candidate->path_len; ++field) {
            while (bound < ncolumns && columns[bound] < candidate->path[field]) ++bound;
            if (bound == ncolumns || columns[bound] != candidate->path[field]) break;
        }
        if (field != candidate->path_len) continue;
        uint64_t key = path_projection_key(space->native.universe, pattern, candidate->path, field);
        CettaCount offer;
        if (!path_prefix_offer(candidate, head, pattern->expr.len, key, &offer) ||
            offer >= best_offer) continue;
        index = candidate;
        best_key = key;
        best_offer = offer;
    }
    if (!index) return NULL;
    if (best_offer) {
        uint64_t key;
        CettaCount single_offer;
        uint32_t served;
        uint32_t scalar_columns = path_shape_keyed_columns(path_flat_shape(pattern));
        if (path_shortest_offer(space, pattern, scalar_columns, false, &key, &single_offer, &served) &&
            single_offer < best_offer)
            return NULL;
    }
    *wanted = best_key;
    return index;
}

static bool path_prepared_projection(Space *space, Atom *pattern,
                                     CettaIndex **out, CettaIndex *count) {
    uint64_t key;
    CettaSpacePathIndex *index = path_prepared_projection_offer(space, pattern, &key);
    return index && path_candidates_head(
        space, NULL, index, path_query_head(pattern), pattern->expr.len, key, true, out, count);
}

uint32_t space_path_index_projection_refine(Space *space, const Atom *pattern,
                                            uint32_t bound, uint32_t rejected) {
    SPACE_MAINTAIN(maintenance, space);
    if (!path_query_headed(pattern) || !path_projection_space(space) ||
        !path_generation_current(space)) return bound;
    uint64_t key;
    CettaSpacePathIndex *base = path_prepared_projection_offer(space, pattern, &key);
    if (!base) {
        CettaCount offer;
        uint32_t served;
        base = path_shortest_offer(space, pattern, bound, false, &key, &offer, &served);
    }
    if (!base) return bound;
    uint32_t columns = 0u;
    for (size_t field = 0u; field < base->path_len; ++field) {
        if (base->path[field] >= 32u) return bound;
        columns |= UINT32_C(1) << base->path[field];
    }
    if (columns & ~bound) return bound;
    uint32_t extra = rejected & bound & ~columns;
    while (extra) {
        unsigned field = 31u - (unsigned)__builtin_clz(extra);
        uint32_t added = UINT32_C(1) << field;
        extra &= ~added;
        if (field >= pattern->expr.len) continue;
        uint32_t refined = columns | added;
        /* A contiguous prefix from column one already has an access path. */
        size_t width = (size_t)__builtin_popcount(refined);
        unsigned last = 31u - (unsigned)__builtin_clz(refined);
        if (last > width) return refined;
    }
    return bound;
}

size_t space_path_index_prefix_bound(const Atom *pattern) {
    if (!pattern || pattern->kind != ATOM_EXPR || pattern->expr.len < 2u ||
        !pattern->expr.elems[0] || pattern->expr.elems[0]->kind != ATOM_SYMBOL)
        return 0u;
    size_t bound = 0u;
    while (bound < PATH_PREFIX_COLUMNS && bound + 1u < pattern->expr.len &&
           path_exact_atom(pattern->expr.elems[bound + 1u]))
        bound++;
    /* The prefix holds all the pattern's bound content: a column after it
     * that binds structure, such as (REG 2 $v), is descended by the trie to
     * the occurrences it names, where the prefix's index would offer every occurrence of
     * the prefix. */
    for (CettaExprIndex rest = bound + 1u; rest < pattern->expr.len; rest++) {
        if (!pattern->expr.elems[rest] || pattern->expr.elems[rest]->kind != ATOM_VAR)
            return 0u;
    }
    return bound;
}

bool space_path_index_prefix_candidates(Space *space, Atom *pattern, bool build,
                                        CettaIndex **out, CettaIndex *count) {
    SPACE_MAINTAIN(maintenance, space);
    space_dense_settle_for_pattern(space, pattern);
    if (!space || !space->native.universe || !out || !count || space->overlay_base ||
        space->native.marked != 0u ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        !pattern || pattern->kind != ATOM_EXPR || pattern->expr.len < 2u ||
        !pattern->expr.elems[0] || pattern->expr.elems[0]->kind != ATOM_SYMBOL ||
        !atom_has_vars(pattern) ||
        atom_structural_may_have_list_carrier(pattern) ||
        atom_structural_may_have_internal_tag(pattern))
        return false;
    size_t bound = space_path_index_prefix_bound(pattern);
    if (bound == 0u)
        return false;
    Space *budget_space __attribute__((cleanup(path_budget_query_leave))) = space;
    if (space->match_backend.native.path_query_depth == UINT32_MAX)
        abort();
    space->match_backend.native.path_query_depth++;
    if (!path_generation_current(space))
        space_path_indexes_retire(space);
    CettaExprIndex path[PATH_PREFIX_COLUMNS];
    for (size_t column = 0u; column < bound; column++)
        path[column] = column + 1u;
    CettaSpacePathIndex *index = path_index_for(space,
        CETTA_SPACE_PATH_PREFIX_KEY, path, bound, true, build);
    if (!index)
        return false;
    /* A value the universe never made is held by no occurrence: its key is one no
     * occurrence's mix of ids is meant to take, and the open occurrences remain. */
    uint64_t key = path_projection_key(space->native.universe, pattern, path, bound);
    return path_prefix_occurrences(space, index, atom_symbol_current_id(pattern->expr.elems[0]),
                            pattern->expr.len, key, out, count);
}

bool space_path_index_prefix_candidates_ids(Space *space, SymbolId head,
                                            const AtomId *columns,
                                            CettaExprLen len,
                                            CettaIndex **out,
                                            CettaIndex *count) {
    SPACE_MAINTAIN(maintenance, space);
    space_dense_settle_for_head(space, head, len);
    if (!space || !space->native.universe || !out || !count || space->overlay_base ||
        space->native.marked != 0u ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT) ||
        !columns || len < 2u || head == SYMBOL_ID_NONE)
        return false;
    /* The bound prefix, as space_path_index_prefix_bound reads it: every
     * column after it free, and one at least. */
    size_t bound = 0u;
    while (bound < PATH_PREFIX_COLUMNS && bound + 1u < len &&
           columns[bound + 1u] != CETTA_ATOM_ID_NONE)
        bound++;
    if (bound == 0u || bound + 1u >= len)
        return false;
    for (CettaExprIndex rest = bound + 1u; rest < len; rest++) {
        if (columns[rest] != CETTA_ATOM_ID_NONE)
            return false;
    }
    Space *budget_space __attribute__((cleanup(path_budget_query_leave))) = space;
    if (space->match_backend.native.path_query_depth == UINT32_MAX)
        abort();
    space->match_backend.native.path_query_depth++;
    if (!path_generation_current(space))
        space_path_indexes_retire(space);
    CettaExprIndex path[PATH_PREFIX_COLUMNS];
    for (size_t column = 0u; column < bound; column++)
        path[column] = column + 1u;
    CettaSpacePathIndex *index = path_index_for(space,
        CETTA_SPACE_PATH_PREFIX_KEY, path, bound, true, true);
    if (!index)
        return false;
    uint64_t key = PATH_PREFIX_SEED;
    for (size_t column = 1u; column <= bound; column++)
        key = path_prefix_mix(key, columns[column]);
    return path_prefix_occurrences(space, index, head, len, key, out, count);
}

/* A trie and a posting can enumerate a bag in different orders. Taking
 * at most one candidate preserves both orders, even for an open row.
 * This only returns physical slots. Check the captured marks before
 * reading their contents, which may already have been reclaimed. */
bool space_path_index_marked_singleton(Space *space, Atom *pattern,
                                        CettaIndex **out, CettaIndex *count) {
    SPACE_MAINTAIN(maintenance, space);
    if (!space_has_marks(space) || !pattern || pattern->kind != ATOM_EXPR ||
        !out || !count || !path_generation_current(space) ||
        atom_structural_may_have_list_carrier(pattern) ||
        atom_structural_may_have_internal_tag(pattern))
        return false;
    bool headed = path_query_headed(pattern);
    for (CettaExprIndex i = 1u; i < pattern->expr.len; ++i) {
        Atom *column = pattern->expr.elems[i];
        if (!space_path_index_term_key_admits(column))
            continue;
        CettaSpacePathIndex *index = path_index_find(
            space, CETTA_SPACE_PATH_TERM_KEY, &i, 1u, headed);
        if (!index)
            continue;
        PathPosting *rigid, *open;
        CettaCount extra;
        CettaCount n = path_offer(index, path_term_key(atom_hash(column)),
                                  path_query_head(pattern), pattern->expr.len,
                                  &rigid, &open, &extra);
        if (n > 1u)
            continue;
        CettaIndex *slots = NULL;
        if (n) {
            PathPosting *one = rigid && rigid->len ? rigid
                             : extra ? open : &index->uncertain;
            slots = cetta_fallible_malloc(sizeof(*slots));
            if (!slots)
                return false;
            slots[0] = posting_at(one, 0u);
        }
        path_budget_touch(index);
        *out = slots;
        *count = n;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_LOOKUP);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_CANDIDATE, n);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_NATIVE_CANDIDATES, n);
        return true;
    }
    return false;
}

bool space_path_index_existing_candidates(Space *space, Atom *pattern,
                                          CettaIndex **out, CettaIndex *count) {
    SPACE_MAINTAIN(maintenance, space);
    space_dense_settle_for_pattern(space, pattern);
    if (!space || !out || !count || !space_path_index_may_select(pattern) ||
        !path_generation_current(space))
        return false;
    Space *budget_space __attribute__((cleanup(path_budget_query_leave))) = space;
    if (space->match_backend.native.path_query_depth == UINT32_MAX)
        abort();
    space->match_backend.native.path_query_depth++;
    uint64_t shape = path_flat_shape(pattern);
    if (!shape)
        return false;
    uint32_t columns = path_shape_columns(shape);
    CettaSpacePathIndex *found = NULL;
    uint64_t key = 0u;
    if (columns & (columns - 1u)) {
        CettaCount offer;
        uint32_t served;
        found = path_shortest_offer(space, pattern, columns, true, &key, &offer,
                                    &served);
    }
    bool headed = path_query_headed(pattern);
    if (!found) {
        for (CettaSpacePathIndex *index = space->match_backend.native.path_indexes;
             index; index = index->next) {
            if (index->shape != shape || index->path_len != 1u ||
                index->headed != headed)
                continue;
            CettaSpacePathKeyKind kind;
            if (!path_query_key(pattern->expr.elems[index->path[0]], &kind, &key) ||
                kind != index->kind || index->uncertain_len != 0u)
                return false;
            found = index;
            break;
        }
    }
    if (!found)
        return false;
    path_budget_touch(found);
    PathPosting *posting = path_query_posting(found, key, path_query_head(pattern),
                                              pattern->expr.len);
    CettaCount known = posting ? posting->len : 0u;
    CettaIndex *positions = cetta_malloc(
        (size_t)(known ? known : 1u) * sizeof(*positions));
    for (CettaCount next = 0u; next < known; next++)
        positions[next] = posting_at(posting, next);
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_LOOKUP);
    *out = positions;
    *count = known;
    return true;
}

void space_path_indexes_note_add(Space *space, AtomId id, CettaIndex position) {
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (!directory)
        return;
    if (!path_directory_current(space, position)) {
        space_path_indexes_retire(space);
        return;
    }
    for (CettaSpacePathIndex *index = space->match_backend.native.path_indexes;
         index; index = index->next) {
        path_append_occurrence(index, id, position);
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_APPEND_OCCURRENCE);
    }
    directory->source_len = position + 1u;
    directory->budget = path_cache_budget(directory->source_len);
    path_budget_trim(space);
}

/* An unordered removal: the occurrence at `removed_occurrence` leaves and the last occurrence,
 * at `moved_from`, takes its place. Every index keeps both occurrences' postings in
 * slot order; an index it cannot keep is retired. */
void space_path_indexes_note_swap_remove(Space *space, CettaIndex removed_occurrence,
                                         AtomId removed_id, CettaIndex moved_from,
                                         AtomId moved_id) {
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (!directory)
        return;
    if (!path_directory_current(space, moved_from + 1u)) {
        space_path_indexes_retire(space);
        return;
    }
    for (CettaSpacePathIndex *index = space->match_backend.native.path_indexes;
         index; index = index->next) {
        PathProjection removed_class;
        PathPosting *removed = path_occurrence_posting(index, removed_id, false,
                                                &removed_class);
        if (removed_class != PATH_MISS &&
            (!removed || !posting_remove(index, removed, removed_occurrence))) {
            space_path_indexes_retire(space);
            return;
        }
        if (removed_class == PATH_KEY)
            index->keyed_len--;
        else if (removed_class == PATH_UNCERTAIN)
            index->uncertain_len--;
        if (moved_from != removed_occurrence) {
            PathProjection moved_class;
            PathPosting *moved = path_occurrence_posting(index, moved_id, false,
                                                  &moved_class);
            if (moved_class != PATH_MISS) {
                if (!moved || !posting_remove(index, moved, moved_from)) {
                    space_path_indexes_retire(space);
                    return;
                }
                moved = path_occurrence_posting(index, moved_id, true, &moved_class);
                posting_insert(index, moved, removed_occurrence);
            }
        }
    }
    directory->source_len = moved_from;
    directory->budget = path_cache_budget(directory->source_len);
    path_budget_trim(space);
}

/* A posting's surviving occurrences, renumbered in place; false when an occurrence lies
 * outside the contraction. */
static bool posting_transport(CettaSpacePathIndex *index, PathPosting *posting,
                              const CettaIndex *source_to_target,
                              CettaCount source_len, CettaCount *removed) {
    if (posting->len == 0u)
        return true;
    if (posting->len == 1u) {
        CettaIndex source = posting->positions.single;
        if (source >= source_len)
            return false;
        CettaIndex target = source_to_target[source];
        if (target == SPACE_OCCURRENCE_COORDINATE_REMOVED) {
            posting->len = 0u;
            posting_set_cap(posting, PATH_POSTING_EMPTIED);
            (*removed)++;
        } else {
            posting->positions.single = target;
        }
        return true;
    }
    CettaIndex *items = posting->positions.many;
    CettaCount write = 0u;
    for (CettaCount read = 0u; read < posting->len; read++) {
        if (items[read] >= source_len)
            return false;
        CettaIndex target = source_to_target[items[read]];
        if (target == SPACE_OCCURRENCE_COORDINATE_REMOVED) {
            (*removed)++;
            continue;
        }
        items[write++] = target;
    }
    posting->len = write;
    if (write <= 1u) {
        CettaIndex only = write ? items[0] : 0u;
        size_t freed = (size_t)posting_cap(posting) * sizeof(*items);
        free(items);
        path_uncharge(index, freed);
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_FREE_BYTES,
                               freed);
        posting->positions.single = only;
        posting_set_cap(posting, write ? 0u : PATH_POSTING_EMPTIED);
    }
    return true;
}

void space_path_indexes_transport(Space *space, const CettaIndex *source_to_target,
                                  CettaCount source_len, CettaCount target_len) {
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (!directory)
        return;
    if (!path_directory_current(space, source_len) || (source_len && !source_to_target)) {
        space_path_indexes_retire(space);
        return;
    }
    for (CettaSpacePathIndex *index = space->match_backend.native.path_indexes;
         index; index = index->next) {
        bool kept = true;
        CettaCount removed = 0u;
        for (size_t slot = 0u; kept && slot < index->key_cap; slot++)
            kept = posting_transport(index, &index->keys[slot],
                                     source_to_target, source_len, &removed);
        index->keyed_len -= removed;
        removed = 0u;
        kept = kept && posting_transport(index, &index->uncertain,
                                         source_to_target, source_len, &removed);
        for (size_t slot = 0u; kept && slot < index->uncertain_head_cap; slot++)
            kept = posting_transport(index, &index->uncertain_heads[slot],
                                     source_to_target, source_len, &removed);
        index->uncertain_len -= removed;
        if (!kept) {
            space_path_indexes_retire(space);
            return;
        }
    }
    directory->source_len = target_len;
    directory->budget = path_cache_budget(directory->source_len);
    path_budget_trim(space);
}

/* An occurrence marked removed stays in the position indexes until the marks
 * settle. Existing postings give physical slots. A batch read contracts them
 * to logical positions, and a cursor reads them through its captured marks.
 * The settle's transport drops the marked occurrences from every
 * posting in one pass and corrects the counts of keyed and open occurrences.
 * Taking each occurrence out at its mark shifted the posting's later occurrences down a
 * slot, so removing a long posting's occurrences in ascending order cost its
 * length squared. */
void space_path_indexes_note_mark(Space *space, CettaIndex slot, AtomId id) {
    (void)slot;
    (void)id;
    if (!path_directory_current(space, space->native.len))
        space_path_indexes_retire(space);
}

void space_head_index_adopt_prefix_epoch(Space *space, uint64_t followed);

void space_path_indexes_adopt_prefix_epoch(Space *space, uint64_t followed) {
    CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (directory && directory->prefix_epoch == followed &&
        directory->source_len == space->native.len)
        directory->prefix_epoch = space_own_prefix_epoch(space);
    space_head_index_adopt_prefix_epoch(space, followed);
    path_budget_trim(space);
}

static void path_index_free(CettaSpacePathIndex *index) {
    for (size_t slot = 0u; slot < index->key_cap; slot++) {
        if (index->keys[slot].len > 1u)
            free(index->keys[slot].positions.many);
    }
    if (index->uncertain.len > 1u)
        free(index->uncertain.positions.many);
    path_free_table(index->uncertain_heads, index->uncertain_head_cap);
    free(index->keys);
    free(index->path);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_MATCH_POSITION_INDEX_FREE_BYTES,
                           index->bytes);
    free(index);
}

void space_path_indexes_retire_prefixes(Space *space) {
    CettaSpacePathIndex *index = space->match_backend.native.path_indexes;
    while (index) {
        CettaSpacePathIndex *next = index->next;
        if (index->kind == CETTA_SPACE_PATH_PREFIX_KEY && !path_nonprefix_projection(index)) {
            path_index_unlink(space, index);
            path_index_free(index);
        }
        index = next;
    }
}

void space_path_indexes_retire(Space *space) {
    CettaSpacePathIndex *index = space->match_backend.native.path_indexes;
    space->match_backend.native.path_indexes = NULL;
    while (index) {
        CettaSpacePathIndex *next = index->next;
        index->directory = NULL;
        path_index_free(index);
        index = next;
    }
    path_directory_clear(space);
}

bool space_path_indexes_info(const Space *space, CettaSpacePathIndexInfo *out) {
    SPACE_MAINTAIN(maintenance, space);
    if (!space || !out || !space->match_backend.native.path_indexes)
        return false;
    const CettaSpacePathIndex *first = space->match_backend.native.path_indexes;
    const CettaSpacePathDirectory *directory = space->match_backend.native.path_directory;
    if (!directory)
        return false;
    *out = (CettaSpacePathIndexInfo){
        .source_occurrences = directory->source_len, .keyed_occurrences = first->keyed_len,
        .uncertain_occurrences = first->uncertain_len, .distinct_keys = first->key_len,
        .path_length = first->path_len, .key_kind = first->kind,
        .universe_instance = directory->universe_instance,
        .universe_epoch = directory->universe_epoch,
        .prefix_epoch = directory->prefix_epoch,
    };
    out->index_count = directory->len;
    out->retained_bytes = directory->bytes;
    out->budget_bytes = directory->budget;
    out->limit_bytes = directory->budget > SIZE_MAX / PATH_POOLS_IN_USE
        ? SIZE_MAX : directory->budget * PATH_POOLS_IN_USE;
    return true;
}

/* ── The head index ──────────────────────────────────────────────────── */

typedef struct {
    uint64_t key;
    CettaIndex *slots;
    CettaCount len, cap;
    /* Leading occurrences known removed by mark. */
    CettaCount front;
    uint32_t i32;  /* bit zero marks a computed universal property */
    /* A completed projection check certified these leading slots. New
     * appends extend len only. A changed slot shortens the certificate. */
    CettaCount scalar_prefix;
} HeadPosting;

struct CettaSpaceHeadIndex {
    TermUniverse *universe;
    uint64_t universe_instance, universe_epoch, prefix_epoch;
    CettaCount source_len;
    /* Postings by id: HEAD_EVERY holds the occurrences every query reads. */
    HeadPosting *postings;
    uint32_t posting_len, posting_cap;
    /* Open addressing from a key to its posting's id plus one. */
    uint32_t *slots;
    size_t slot_cap, slot_len;
    /* Retired indexes cursors still read, freed with this one. */
    CettaSpaceHeadIndex *next_stale;
};

#define HEAD_EVERY 0u
#define HEAD_NONE UINT32_MAX
#define HEAD_OCCURRENCE_END ((CettaIndex)-1)

/* A head symbol over `length` elements; SYMBOL_ID_NONE for an open head. */
static uint64_t head_key(SymbolId head, CettaExprLen length) {
    return ((uint64_t)length << 32) | (uint64_t)head;
}

typedef enum {
    HEAD_OCCURRENCE_NONE = 0, /* no head-selected query meets it */
    HEAD_OCCURRENCE_KEYED,    /* its head is a symbol */
    HEAD_OCCURRENCE_OPEN,     /* its head is a variable, or cannot be read */
    HEAD_OCCURRENCE_EVERY,    /* a variable, a private carrier or unread */
} HeadOccurrenceKind;

/* An occurrence the universe keeps without a record, as an opaque image (a term
 * holding a sealed, native or mutable value) or a term with an open list
 * tail, is read from its atom, which stands as long as the occurrence: an
 * expression a symbol or a variable heads is filed under that head as its
 * record would be, so a query by another head never reads it.  Anything
 * else, a carrier at the head or a rational term included, stays where
 * every query reads it. */
static HeadOccurrenceKind head_occurrence_kind_of_atom(const Atom *atom, uint64_t *key) {
    if (!atom || atom->kind == ATOM_VAR || atom_structural_has_rational(atom))
        return HEAD_OCCURRENCE_EVERY;
    if (atom->kind == ATOM_SYMBOL) {
        *key = head_key(atom_symbol_current_id(atom), 0u);
        return HEAD_OCCURRENCE_KEYED;
    }
    if (atom->kind != ATOM_EXPR || atom->expr.len == 0u ||
        atom->expr.len > UINT32_MAX)
        return HEAD_OCCURRENCE_EVERY;
    const Atom *head = atom->expr.elems[0];
    if (head->kind == ATOM_SYMBOL) {
        *key = head_key(atom_symbol_current_id(head), atom_authored_len(atom));
        return HEAD_OCCURRENCE_KEYED;
    }
    if (head->kind == ATOM_VAR) {
        *key = head_key(SYMBOL_ID_NONE, atom->expr.len);
        return HEAD_OCCURRENCE_OPEN;
    }
    return HEAD_OCCURRENCE_EVERY;
}

static HeadOccurrenceKind head_occurrence_kind(const TermUniverse *universe, AtomId id,
                                 uint64_t *key) {
    const CettaTermHdr *header = tu_hdr(universe, id);
    if (!header)
        return head_occurrence_kind_of_atom(term_universe_peek_atom(universe, id),
                                     key);
    if (header->tag == ATOM_VAR)
        return HEAD_OCCURRENCE_EVERY;
    if (header->tag == ATOM_SYMBOL) {
        *key = head_key(header->sym_or_head, 0u);
        return HEAD_OCCURRENCE_KEYED;
    }
    if (header->tag != ATOM_EXPR)
        return HEAD_OCCURRENCE_NONE;
    CettaExprLen arity = tu_authored_arity(universe, id);
    if (arity == 0u)
        return HEAD_OCCURRENCE_NONE;
    /* Private list, callable and compound carriers spell a logical shape
     * other than their encoding. */
    if ((header->sym_or_head == SYMBOL_ID_NONE &&
         tu_internal_tag(universe, tu_child_from_header(universe, header, 0u)) != 0) ||
        arity > UINT32_MAX)
        return HEAD_OCCURRENCE_EVERY;
    *key = head_key(header->sym_or_head, arity);
    if (header->sym_or_head != SYMBOL_ID_NONE)
        return HEAD_OCCURRENCE_KEYED;
    /* No symbol heads it.  A query by a symbol head meets it only where a
     * variable heads it: a number, a string, another value or an
     * expression at its head matches no symbol, so no such query reads it
     * (space_occurrence_outer_open decides the same for the occurrences). */
    const CettaTermHdr *head =
        tu_hdr(universe, tu_child_from_header(universe, header, 0u));
    return !head || head->tag == ATOM_VAR ? HEAD_OCCURRENCE_OPEN : HEAD_OCCURRENCE_NONE;
}

static uint32_t head_posting_find(const CettaSpaceHeadIndex *index,
                                  uint64_t key) {
    if (index->slot_cap == 0u)
        return HEAD_NONE;
    size_t slot = (size_t)path_key_hash(key) & (index->slot_cap - 1u);
    while (index->slots[slot] != 0u) {
        uint32_t id = index->slots[slot] - 1u;
        if (index->postings[id].key == key)
            return id;
        slot = (slot + 1u) & (index->slot_cap - 1u);
    }
    return HEAD_NONE;
}

static uint32_t head_posting_push(CettaSpaceHeadIndex *index, uint64_t key) {
    if (index->posting_len == index->posting_cap) {
        uint32_t next = index->posting_cap ? index->posting_cap * 2u : 8u;
        if (next <= index->posting_cap)
            cetta_oom(SIZE_MAX);
        HeadPosting *postings = cetta_realloc(index->postings,
                                        (size_t)next * sizeof(*index->postings));
        if (!postings) return HEAD_NONE;
        index->postings = postings;
        index->posting_cap = next;
    }
    uint32_t id = index->posting_len++;
    index->postings[id] = (HeadPosting){.key = key};
    return id;
}

static bool head_slots_grow(CettaSpaceHeadIndex *index) {
    size_t next = index->slot_cap ? index->slot_cap * 2u : 16u;
    if (next < index->slot_cap || next > SIZE_MAX / sizeof(*index->slots))
        cetta_oom(SIZE_MAX);
    uint32_t *slots = cetta_malloc(next * sizeof(*slots));
    if (!slots) return false;
    memset(slots, 0, next * sizeof(*slots));
    for (size_t old = 0u; old < index->slot_cap; old++) {
        if (index->slots[old] == 0u)
            continue;
        uint64_t key = index->postings[index->slots[old] - 1u].key;
        size_t slot = (size_t)path_key_hash(key) & (next - 1u);
        while (slots[slot] != 0u)
            slot = (slot + 1u) & (next - 1u);
        slots[slot] = index->slots[old];
    }
    free(index->slots);
    index->slots = slots;
    index->slot_cap = next;
    return true;
}

static uint32_t head_posting_get(CettaSpaceHeadIndex *index, uint64_t key) {
    uint32_t id = head_posting_find(index, key);
    if (id != HEAD_NONE)
        return id;
    if ((index->slot_cap == 0u ||
        index->slot_len >= index->slot_cap - index->slot_cap / 4u) &&
        !head_slots_grow(index)) return HEAD_NONE;
    id = head_posting_push(index, key);
    if (id == HEAD_NONE) return HEAD_NONE;
    size_t slot = (size_t)path_key_hash(key) & (index->slot_cap - 1u);
    while (index->slots[slot] != 0u)
        slot = (slot + 1u) & (index->slot_cap - 1u);
    index->slots[slot] = id + 1u;
    index->slot_len++;
    return id;
}

static bool head_posting_append(HeadPosting *posting, CettaIndex slot) {
    if (posting->len == posting->cap) {
        CettaCount next = posting->cap ? posting->cap * 2u : 4u;
        if (next <= posting->cap || next > SIZE_MAX / sizeof(CettaIndex))
            cetta_oom(SIZE_MAX);
        CettaIndex *slots = cetta_realloc(posting->slots,
                                      (size_t)next * sizeof(CettaIndex));
        if (!slots) return false;
        posting->slots = slots;
        posting->cap = next;
    }
    posting->slots[posting->len++] = slot;
    return true;
}

static bool head_index_add_occurrence(CettaSpaceHeadIndex *index, AtomId id,
                               CettaIndex slot) {
    uint64_t key = 0u;
    switch (head_occurrence_kind(index->universe, id, &key)) {
    case HEAD_OCCURRENCE_NONE:
        return true;
    case HEAD_OCCURRENCE_EVERY:
        return head_posting_append(&index->postings[HEAD_EVERY], slot);
    case HEAD_OCCURRENCE_KEYED:
    case HEAD_OCCURRENCE_OPEN: {
        /* Finding the posting may grow the postings. */
        uint32_t posting = head_posting_get(index, key);
        if (posting == HEAD_NONE) return false;
        index->postings[posting].i32 = 0;
        return head_posting_append(&index->postings[posting], slot);
    }
    }
    return false;
}

bool space_head_index_admits(const Atom *pattern) {
    if (!pattern || pattern->kind != ATOM_EXPR || pattern->expr.len < 2u ||
        pattern->expr.len > UINT32_MAX ||
        pattern->expr.elems[0]->kind != ATOM_SYMBOL ||
        atom_structural_may_have_list_carrier(pattern) ||
        atom_structural_may_have_internal_tag(pattern))
        return false;
    for (CettaExprIndex position = 1u; position < pattern->expr.len; position++) {
        if (pattern->expr.elems[position]->kind != ATOM_VAR)
            return false;
    }
    return true;
}

static bool head_index_current(const Space *space,
                               const CettaSpaceHeadIndex *index) {
    return index->universe == space->native.universe &&
        index->universe_instance == space->native.universe->instance_id &&
        index->universe_epoch == space->native.universe->storage_epoch &&
        index->prefix_epoch == space_own_prefix_epoch(space) &&
        index->source_len == space->native.len;
}

static bool head_index_extend(Space *space, CettaSpaceHeadIndex *index) {
    if (space->native.marked || space->match_backend.native.match_trie_pins ||
        index->universe != space->native.universe ||
        index->universe_instance != space->native.universe->instance_id ||
        index->universe_epoch != space->native.universe->storage_epoch ||
        index->prefix_epoch != space_own_prefix_epoch(space) ||
        index->source_len > space->native.len)
        return false;
    size_t width = cetta_atom_id_storage_width_bytes_from_bits(space->native.atom_id_width_bits);
    if (!width || !space->native.atom_ids) return false;
    /* Only the authenticated physical suffix is missing. Publishing the new
     * ceiling last prevents a partially extended index from being current. */
    for (CettaIndex row = index->source_len; row < space->native.len; row++) {
        AtomId id = cetta_atom_id_storage_load_bits(space->native.atom_ids + (size_t)row * width,
            space->native.atom_id_width_bits);
        if (!head_index_add_occurrence(index, id, row)) return false;
    }
    index->source_len = space->native.len;
    return true;
}

static CettaSpaceHeadIndex *head_index_build(Space *space) {
    size_t width = cetta_atom_id_storage_width_bytes_from_bits(
        space->native.atom_id_width_bits);
    if (space->native.len != 0u && (width == 0u || !space->native.atom_ids))
        return NULL;
    CettaSpaceHeadIndex *index = cetta_malloc(sizeof(*index));
    if (!index) return NULL;
    *index = (CettaSpaceHeadIndex){
        .universe = space->native.universe,
        .universe_instance = space->native.universe->instance_id,
        .universe_epoch = space->native.universe->storage_epoch,
        .prefix_epoch = space_own_prefix_epoch(space),
    };
    if (head_posting_push(index, 0u) == HEAD_NONE) goto fail;
    /* The occurrences as they stand.  An occurrence removed by mark is left out: its
     * readers skip it by the marks, and its term a collection may since have
     * reclaimed, so it is not read. */
    const uint64_t *marks = space->native.marked ? space->native.marks : NULL;
    for (CettaIndex slot = 0u; slot < space->native.len; slot++) {
        if (marks && slot < space->native.mark_occurrences &&
            ((marks[slot >> 6] >> (slot & 63u)) & 1u) != 0u)
            continue;
        AtomId id = cetta_atom_id_storage_load_bits(
            space->native.atom_ids + (size_t)slot * width,
            space->native.atom_id_width_bits);
        if (!head_index_add_occurrence(index, id, slot)) goto fail;
    }
    index->source_len = space->native.len;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_SPACE_HEAD_INDEX_BUILD);
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_SPACE_HEAD_INDEX_BUILD_OCCURRENCE,
                            space->native.len);
    return index;
fail:
    space_head_index_free(index);
    return NULL;
}

CettaSpaceHeadIndex *space_head_index_prepare(Space *space) {
    SPACE_MAINTAIN(maintenance, space);
    if (!space || !space->native.universe || space->overlay_base ||
        !space_plan_plain_bag(space) ||
        space->native.start != 0u ||
        (space->match_backend.kind != SPACE_ENGINE_NATIVE &&
         space->match_backend.kind != SPACE_ENGINE_NATIVE_CANDIDATE_EXACT))
        return NULL;
    SpaceMatchNativeState *state = &space->match_backend.native;
    if (state->head_index && !head_index_current(space, state->head_index) &&
        !head_index_extend(space, state->head_index))
        space_head_index_retire(space);
    if (!state->head_index)
        state->head_index = head_index_build(space);
    return state->head_index;
}

static bool int32_field(const TermUniverse *u, AtomId id) {
    const CettaTermHdr *h = tu_hdr(u, id);
    if (!h || h->tag != ATOM_GROUNDED || h->subtag != GV_INT) return false;
    int64_t value = tu_int(u, id);
    return value >= INT32_MIN && value <= INT32_MAX;
}

/* Intersect observations of the indexed rows. Removing any subset
 * preserves the result, even if a swap changes positions. A new row
 * invalidates its head, and an open candidate blocks specialization.
 * Compaction and replacement use the index's usual invalidation law. */
uint32_t space_head_i32_columns(Space *space, SymbolId head, CettaExprLen length) {
    if (!space || head == SYMBOL_ID_NONE || length < 2 || length > 32 ||
        CETTA_COORDINATION_ACTIVE() || space->renamed_view || space->imported_len ||
        space_has_dependencies(space) || space_has_proof_image(space, SYMBOL_ID_NONE))
        return 0;
    CettaSpaceHeadIndex *idx = space_head_index_prepare(space);
    if (!idx || idx->postings[HEAD_EVERY].len) return 0;
    uint32_t open = head_posting_find(idx, head_key(SYMBOL_ID_NONE, length));
    if (open != HEAD_NONE && idx->postings[open].len) return 0;
    const TermUniverse *u = idx->universe;
    uint32_t mask = (UINT32_MAX >> (32u - length)) & ~UINT32_C(1);
    uint32_t pos = head_posting_find(idx, head_key(head, length));
    if (pos != HEAD_NONE) {
        HeadPosting *p = &idx->postings[pos];
        if (!p->i32) {
            size_t width = cetta_atom_id_storage_width_bytes_from_bits(space->native.atom_id_width_bits);
            const uint64_t *marks = space->native.marked ? space->native.marks : NULL;
            for (CettaCount n = p->front; mask && n < p->len; ++n) {
                CettaIndex at = p->slots[n];
                if (marks && at < space->native.mark_occurrences &&
                    ((marks[at >> 6] >> (at & 63u)) & 1u)) continue;
                AtomId id = cetta_atom_id_storage_load_bits(
                    space->native.atom_ids + (size_t)at * width, space->native.atom_id_width_bits);
                const CettaTermHdr *row = tu_hdr(u, id);
                if (!row || row->tag != ATOM_EXPR || row->sym_or_head != head ||
                    (row->aux32 & CETTA_TERM_HDR_DATA_MASK) != length) return 0;
                for (uint32_t k = 1; k < length; ++k)
                    if ((mask & (1u << k)) && !int32_field(u, tu_child_from_header(u, row, k)))
                        mask &= ~(1u << k);
            }
            p->i32 = mask | 1u;
        }
        mask &= p->i32;
    }
    if (!mask || !space_dense_facts(space)) return mask;
    /* Kept facts are disjoint from the ordinary posting. Their shared
     * dictionary is an over-approximation of every column. */
    SpaceDenseForm form;
    if (!space_dense_form(space, head, &form) || form.deep ||
        form.arity != length - 1 || !form.table) return 0;
    for (uint32_t i = 0; i < form.table->len; ++i)
        if (!int32_field(u, form.table->ids[i])) return 0;
    return mask;
}

static int head_occurrence_compare(const void *left, const void *right) {
    CettaIndex a=*(const CettaIndex *)left, b=*(const CettaIndex *)right;
    return a<b?-1:a>b?1:0;
}

static CettaCount head_posting_lower_bound(const HeadPosting *posting, CettaIndex slot);

bool space_head_index_select_heads_from(const CettaSpaceHeadIndex *index,
    const SymbolId *heads, size_t count, CettaIndex first, CettaIndex ceiling,
    CettaIndex **occurrences_out, CettaCount *count_out) {
    if(!index||!occurrences_out||!count_out||(!heads&&count))return false;
    *occurrences_out=NULL;*count_out=0u;
    CettaCount length=0u,capacity=0u;CettaIndex *slots=NULL;
    for(uint32_t p=0u;count&&p<index->posting_len;p++) {
        const HeadPosting *posting=&index->postings[p];
        SymbolId head=(SymbolId)(posting->key&UINT32_MAX);
        bool selected=p==HEAD_EVERY;
        for(size_t i=0u;!selected&&i<count;i++)selected=head==heads[i];
        if(!selected)continue;
        /* Marks are applied by the captured reader. It may still see slots
         * before the posting's current live front. */
        CettaCount start = first ? head_posting_lower_bound(posting, first) : 0u;
        for(CettaCount i=start;i<posting->len&&posting->slots[i]<ceiling;i++) {
            if(length==capacity) {
                CettaCount next=capacity?capacity*2u:16u;
                if(next<capacity||next>SIZE_MAX/sizeof(*slots)){free(slots);return false;}
                CettaIndex *grown=realloc(slots,(size_t)next*sizeof(*slots));
                if(!grown){free(slots);return false;}slots=grown;capacity=next;
            }
            slots[length++]=posting->slots[i];
        }
    }
    if(length>1u)qsort(slots,(size_t)length,sizeof(*slots),head_occurrence_compare);
    CettaCount unique=0u;
    for(CettaCount i=0u;i<length;i++)
        if(!unique||slots[i]!=slots[unique-1u])slots[unique++]=slots[i];
    *occurrences_out=slots;*count_out=unique;return true;
}

bool space_head_index_select_heads(const CettaSpaceHeadIndex *index,
    const SymbolId *heads, size_t count, CettaIndex ceiling,
    CettaIndex **occurrences_out, CettaCount *count_out) {
    return space_head_index_select_heads_from(index, heads, count, 0u, ceiling,
        occurrences_out, count_out);
}

static CettaCount head_posting_lower_bound(const HeadPosting *posting, CettaIndex slot) {
    CettaCount low = 0u, high = posting->len;
    while (low < high) {
        CettaCount middle = low + (high - low) / 2u;
        if (posting->slots[middle] < slot)
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}

void space_head_index_open_captured(CettaSpaceHeadIndex *index, SymbolId head,
    CettaExprLen length, CettaIndex first, CettaSpaceHeadCursor *cursor) {
    *cursor = (CettaSpaceHeadCursor){
        .index = index,
        .keyed = head_posting_find(index, head_key(head, length)),
        .open = head_posting_find(index, head_key(SYMBOL_ID_NONE, length)),
    };
    if (cursor->keyed == cursor->open) cursor->keyed = HEAD_NONE;
    if (first) {
        if (cursor->keyed != HEAD_NONE)
            cursor->keyed_next = head_posting_lower_bound(&index->postings[cursor->keyed], first);
        if (cursor->open != HEAD_NONE)
            cursor->open_next = head_posting_lower_bound(&index->postings[cursor->open], first);
        cursor->every_next = head_posting_lower_bound(&index->postings[HEAD_EVERY], first);
    }
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_SPACE_HEAD_INDEX_CURSOR);
}

/* HEAD is SYMBOL_ID_NONE for a symbol no row names: only the rows that may
 * begin with any head are its candidates. */
static bool space_head_index_open_length(Space *space, SymbolId head,
                                         CettaExprLen length,
                                         CettaSpaceHeadCursor *cursor) {
    SPACE_MAINTAIN(maintenance, space);
    space_dense_settle_for_head(space, head, length);
    CettaSpaceHeadIndex *index = space_head_index_prepare(space);
    if (!index)
        return false;
    space_head_index_open_captured(index, head, length, 0u, cursor);
    cursor->keyed_next = cursor->keyed != HEAD_NONE
        ? index->postings[cursor->keyed].front : 0u;
    cursor->open_next = cursor->open != HEAD_NONE
        ? index->postings[cursor->open].front : 0u;
    cursor->every_next = index->postings[HEAD_EVERY].front;
    return true;
}

bool space_head_index_open(Space *space, const Atom *pattern,
                           CettaSpaceHeadCursor *cursor) {
    SPACE_MAINTAIN(maintenance, space);
    space_dense_settle_for_pattern(space, pattern);
    memset(cursor, 0, sizeof(*cursor));
    return space_head_index_admits(pattern) && space_head_index_open_length(
        space, atom_symbol_current_id(pattern->expr.elems[0]), pattern->expr.len, cursor);
}

bool space_head_index_open_key(Space *space, SymbolId head, CettaExprLen length,
                               CettaSpaceHeadCursor *cursor) {
    memset(cursor, 0, sizeof(*cursor));
    return head != SYMBOL_ID_NONE && length != 0u && length <= UINT32_MAX &&
        space_head_index_open_length(space, head, length, cursor);
}

static inline CettaIndex head_posting_peek(const CettaSpaceHeadIndex *index,
                                           uint32_t id, CettaCount next) {
    if (id == HEAD_NONE || next >= index->postings[id].len)
        return HEAD_OCCURRENCE_END;
    return index->postings[id].slots[next];
}

static inline CettaCount head_posting_left(const CettaSpaceHeadIndex *index,
                                           uint32_t id, CettaCount next) {
    return id == HEAD_NONE || next >= index->postings[id].len
        ? 0u : index->postings[id].len - next;
}

CettaCount space_head_index_left(const CettaSpaceHeadCursor *cursor) {
    const CettaSpaceHeadIndex *index = cursor->index;
    return !index ? 0u
        : head_posting_left(index, cursor->keyed, cursor->keyed_next) +
          head_posting_left(index, cursor->open, cursor->open_next) +
          head_posting_left(index, HEAD_EVERY, cursor->every_next);
}

void space_head_index_skip_checked_scalars(CettaSpaceHeadCursor *cursor) {
    if (cursor->keyed == HEAD_NONE) return;
    cursor->keyed_next = cursor->index->postings[cursor->keyed].scalar_prefix;
}

void space_head_index_note_checked_scalars(const CettaSpaceHeadCursor *cursor) {
    if (cursor->keyed == HEAD_NONE) return;
    HeadPosting *posting = &cursor->index->postings[cursor->keyed];
    if (posting->scalar_prefix < cursor->keyed_next)
        posting->scalar_prefix = cursor->keyed_next;
}

bool space_head_index_previous(CettaSpaceHeadCursor *cursor, CettaIndex *occurrence_out) {
    CettaSpaceHeadIndex *index = cursor->index;
    if (!index) return false;
    CettaCount *from = NULL;
    CettaIndex last = 0u;
    const uint32_t ids[] = {cursor->keyed, cursor->open, HEAD_EVERY};
    CettaCount *positions[] = {&cursor->keyed_next, &cursor->open_next, &cursor->every_next};
    for (size_t i = 0u; i < 3u; ++i) {
        if (!*positions[i]) continue;
        CettaIndex slot = head_posting_peek(index, ids[i], *positions[i] - 1u);
        if (slot != HEAD_OCCURRENCE_END && (!from || slot > last)) {
            from = positions[i];
            last = slot;
        }
    }
    if (!from) return false;
    --*from;
    *occurrence_out = last;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_SPACE_HEAD_INDEX_OCCURRENCE);
    return true;
}

bool space_head_index_next(CettaSpaceHeadCursor *cursor, CettaIndex ceiling,
                           const uint64_t *marks, CettaIndex mark_occurrences,
                           CettaIndex *occurrence_out) {
    CettaSpaceHeadIndex *index = cursor->index;
    if (!index)
        return false;
    for (;;) {
        CettaIndex keyed = head_posting_peek(index, cursor->keyed,
                                             cursor->keyed_next);
        CettaIndex open = head_posting_peek(index, cursor->open,
                                            cursor->open_next);
        CettaIndex every = head_posting_peek(index, HEAD_EVERY,
                                             cursor->every_next);
        uint32_t from;
        CettaCount *next;
        CettaIndex slot;
        if (keyed <= open && keyed <= every) {
            from = cursor->keyed;
            next = &cursor->keyed_next;
            slot = keyed;
        } else if (open <= every) {
            from = cursor->open;
            next = &cursor->open_next;
            slot = open;
        } else {
            from = HEAD_EVERY;
            next = &cursor->every_next;
            slot = every;
        }
        /* Each posting is in slot order, so the least occurrence past the ceiling
         * ends all three. */
        if (slot == HEAD_OCCURRENCE_END || slot >= ceiling)
            return false;
        bool removed = marks && slot < mark_occurrences &&
            ((marks[slot >> 6] >> (slot & 63u)) & 1u) != 0u;
        HeadPosting *posting = &index->postings[from];
        if (removed && *next == posting->front)
            posting->front++;
        (*next)++;
        if (removed)
            continue;
        *occurrence_out = slot;
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_SPACE_HEAD_INDEX_OCCURRENCE);
        return true;
    }
}

/* The occurrences of HEAD over LENGTH elements, the occurrences of an open head over
 * LENGTH and the occurrences every query reads, in slot order: every occurrence a query
 * headed by HEAD over LENGTH elements may meet, which a wide query samples
 * (path_wide_index).  From the space's head index, built once from the occurrences
 * and kept on adds and swap removals; false where the space keeps none. */
static bool head_index_occurrences(Space *space, SymbolId head, CettaExprLen length,
                            CettaIndex **out, CettaCount *count) {
    *out = NULL;
    *count = 0u;
    if (!space->native.universe || space->overlay_base ||
        !space_plan_plain_bag(space) ||
        space->native.start != 0u || space->native.marked != 0u ||
        head == SYMBOL_ID_NONE || length == 0u)
        return false;
    SpaceMatchNativeState *state = &space->match_backend.native;
    if (state->head_index && !head_index_current(space, state->head_index))
        space_head_index_retire(space);
    if (!state->head_index)
        state->head_index = head_index_build(space);
    CettaSpaceHeadIndex *index = state->head_index;
    if (!index)
        return false;
    uint32_t ids[3] = {
        head_posting_find(index, head_key(head, length)),
        head_posting_find(index, head_key(SYMBOL_ID_NONE, length)),
        HEAD_EVERY,
    };
    CettaCount next[3] = {0u, 0u, 0u};
    CettaCount total = 0u;
    for (unsigned i = 0u; i < 3u; i++) {
        if (ids[i] == HEAD_NONE)
            continue;
        next[i] = index->postings[ids[i]].front;
        total += index->postings[ids[i]].len - next[i];
    }
    CettaIndex *slots = total
        ? cetta_malloc((size_t)total * sizeof(*slots)) : NULL;
    for (CettaCount k = 0u; k < total; k++) {
        unsigned pick = 0u;
        CettaIndex least = HEAD_OCCURRENCE_END;
        for (unsigned i = 0u; i < 3u; i++) {
            CettaIndex slot = head_posting_peek(index, ids[i], next[i]);
            if (slot < least) {
                least = slot;
                pick = i;
            }
        }
        slots[k] = least;
        next[pick]++;
    }
    *out = slots;
    *count = total;
    return true;
}

/* The posting holding an occurrence of ID, NULL for an occurrence no head-selected query
 * meets; created when CREATE asks. */
static HeadPosting *head_index_occurrence_posting(CettaSpaceHeadIndex *index,
                                           AtomId id, bool create,
                                           bool *meets) {
    uint64_t key = 0u;
    *meets = true;
    switch (head_occurrence_kind(index->universe, id, &key)) {
    case HEAD_OCCURRENCE_NONE:
        *meets = false;
        return NULL;
    case HEAD_OCCURRENCE_EVERY:
        return &index->postings[HEAD_EVERY];
    case HEAD_OCCURRENCE_KEYED:
    case HEAD_OCCURRENCE_OPEN:
        break;
    }
    uint32_t found = create ? head_posting_get(index, key)
                            : head_posting_find(index, key);
    return found == HEAD_NONE ? NULL : &index->postings[found];
}

/* Take SLOT out of POSTING, kept in slot order; false where it is not there. */
static bool head_posting_drop(HeadPosting *posting, CettaIndex slot) {
    CettaCount low = head_posting_lower_bound(posting, slot);
    if (low == posting->len || posting->slots[low] != slot)
        return false;
    memmove(posting->slots + low, posting->slots + low + 1u,
            (size_t)(posting->len - low - 1u) * sizeof(*posting->slots));
    posting->len--;
    if (low < posting->scalar_prefix) posting->scalar_prefix = low;
    if (low < posting->front)
        posting->front--;
    return true;
}

/* Put SLOT into POSTING in slot order. */
static void head_posting_insert(HeadPosting *posting, CettaIndex slot) {
    head_posting_append(posting, slot);
    CettaCount at = posting->len - 1u;
    while (at > posting->front && posting->slots[at - 1u] > slot) {
        posting->slots[at] = posting->slots[at - 1u];
        at--;
    }
    posting->slots[at] = slot;
    if (at < posting->scalar_prefix) posting->scalar_prefix = at;
}

/* An unordered removal: the occurrence at REMOVED_OCCURRENCE leaves and the last occurrence, at
 * MOVED_FROM, takes its place.  Each posting stays in slot order; an index
 * that cannot find an occurrence is retired. */
void space_head_index_note_swap_remove(Space *space, CettaIndex removed_occurrence,
                                       AtomId removed_id, CettaIndex moved_from,
                                       AtomId moved_id) {
    CettaSpaceHeadIndex *index = space->match_backend.native.head_index;
    if (!index)
        return;
    bool meets = false;
    HeadPosting *removed = NULL;
    if (index->source_len != moved_from + 1u ||
        index->universe != space->native.universe ||
        index->universe_instance != space->native.universe->instance_id ||
        index->universe_epoch != space->native.universe->storage_epoch ||
        index->prefix_epoch != space_own_prefix_epoch(space) ||
        space->match_backend.native.match_trie_pins != 0u)
        goto retire;
    removed = head_index_occurrence_posting(index, removed_id, false, &meets);
    if (meets && (!removed || !head_posting_drop(removed, removed_occurrence)))
        goto retire;
    if (moved_from != removed_occurrence) {
        HeadPosting *moved = head_index_occurrence_posting(index, moved_id, false,
                                                    &meets);
        if (meets) {
            if (!moved || !head_posting_drop(moved, moved_from))
                goto retire;
            /* Creating no posting: the moved occurrence's is there. */
            head_posting_insert(moved, removed_occurrence);
        }
    }
    index->source_len--;
    return;
retire:
    space_head_index_retire(space);
}

void space_head_index_note_add(Space *space, AtomId id, CettaIndex slot) {
    CettaSpaceHeadIndex *index = space->match_backend.native.head_index;
    if (!index)
        return;
    if (index->source_len != slot || index->prefix_epoch != space_own_prefix_epoch(space)) {
        space_head_index_retire(space);
        return;
    }
    if (!head_index_add_occurrence(index, id, slot)) { space_head_index_retire(space); return; }
    index->source_len++;
}

void space_head_index_adopt_prefix_epoch(Space *space, uint64_t followed) {
    CettaSpaceHeadIndex *index = space->match_backend.native.head_index;
    if (index && index->prefix_epoch == followed &&
        index->source_len == space->native.len)
        index->prefix_epoch = space_own_prefix_epoch(space);
}

void space_head_index_free(CettaSpaceHeadIndex *index) {
    while (index) {
        CettaSpaceHeadIndex *next = index->next_stale;
        for (uint32_t id = 0u; id < index->posting_len; id++)
            free(index->postings[id].slots);
        free(index->postings);
        free(index->slots);
        free(index);
        index = next;
    }
}

void space_head_index_retire(Space *space) {
    SpaceMatchNativeState *state = &space->match_backend.native;
    CettaSpaceHeadIndex *index = state->head_index;
    if (!index)
        return;
    state->head_index = NULL;
    /* Cursors pinned to the Space's occurrences may be reading it. */
    if (state->match_trie_pins == 0u) {
        space_head_index_free(index);
        return;
    }
    index->next_stale = state->stale_head_indexes;
    state->stale_head_indexes = index;
}

CettaSpaceHeadIndex *space_head_index_take(Space *space) {
    SpaceMatchNativeState *state = &space->match_backend.native;
    CettaSpaceHeadIndex *index = state->head_index;
    state->head_index = NULL;
    if (!index) {
        index = state->stale_head_indexes;
    } else {
        index->next_stale = state->stale_head_indexes;
    }
    state->stale_head_indexes = NULL;
    return index;
}
