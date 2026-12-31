#ifndef CETTA_SPACE_H
#define CETTA_SPACE_H

#include <stdatomic.h>

#include "atom.h"
#include "rule_binding.h"
#include "generated/cetta_execution_contracts.generated.h"
#include "gslt_term_view_v1.h"
#include "name_key.h"
#include "registered_symbols.h"
#include "match.h"
#include "checkpoint_compare.h"
#include "subst_tree.h"
#include "term_universe.h"
#include "space_map.h"
#include "space_dense.h"
#include "space_tuples.h"
#include "space_skeleton.h"
#include "shared_transition.h"
#include "space_look.h"

/* ── Discrimination Trie (à la Vampire SubstitutionTree) ───────────────── */

/* The discrimination-trie representation is private to space.c.  Consumers
 * observe only the finite coordinate-map operations below; this keeps storage
 * choices such as singleton or hashed branches out of the space ABI. */
typedef struct DiscNode DiscNode;

DiscNode *disc_node_new(void);
void disc_node_free(DiscNode *n);
void disc_insert(DiscNode *root, Atom *lhs, CettaIndex eq_idx);
bool disc_insert_id(DiscNode *root, const TermUniverse *universe,
                    AtomId atom_id, CettaIndex eq_idx);
bool disc_remove_id(DiscNode *root, const TermUniverse *universe,
                    AtomId atom_id, CettaIndex coordinate);
/* Transport every retained leaf coordinate through one validated stable
 * occurrence contraction.  Returns the number of removed leaves. */
CettaCount disc_transport_stable_coordinates(
    DiscNode *root, const CettaIndex *source_to_target,
    CettaCount source_len);
/* Collect all matching equation indices into result array */
void disc_lookup(DiscNode *root, Atom *query, CettaIndex **out,
                 CettaIndex *nout, CettaIndex *cout);
/* Traverse a borrowed top-level expression coordinate vector through the same
 * matcher.  The coordinate atoms remain owned by the caller. */
void disc_lookup_expression_coordinates(
    DiscNode *root, Atom *const *coordinates,
    CettaExprLen coordinate_count, CettaIndex **out,
    CettaIndex *nout, CettaIndex *cout);
/* Count the leaf occurrences on one fully rigid query path without building a
 * candidate vector.  The observation is admitted only when no stored-variable
 * edge can match at any traversed prefix.  A missing rigid edge is an exact
 * zero; unsupported grounded values and wildcard overlap decline. */
/* Fold occurrence multiplicities for a flat expression with a rigid prefix
 * and a trailing run of distinct free variables. Stored wildcard overlap in
 * the rigid prefix, approximate paths and nested suffixes decline. */
bool disc_count_flat_trailing_wildcards(
    const DiscNode *root, const Atom *pattern, CettaIndex *out_count);
bool disc_count_flat_expression_coordinates(
    const DiscNode *root, Atom *const *coordinates,
    CettaExprLen coordinate_count, CettaIndex *out_count);
bool disc_count_rigid_exact_path(
    const DiscNode *root, const Atom *query, CettaIndex *out_count);
bool disc_count_rigid_exact_expression_coordinates(
    const DiscNode *root, Atom *const *coordinates,
    CettaExprLen coordinate_count, CettaIndex *out_count);

#include "space_match_backend.h"
#include "space_path_index.h"

/* ── Head chains: the occurrences of one projection, chained by head symbol ────── */

/* The occurrences whose head is `head`, oldest first.  Occurrence positions index the
 * SpaceHeadChains occurrence arrays. */
typedef struct {
    SymbolId head;
    uint32_t first;
    uint32_t last;
    uint32_t count;
} SpaceHeadChain;

typedef struct {
    /* Captured logical-order keys; atom_ids survive projection disposal.
     * next[r] is the following occurrence of occurrence r's chain. */
    CettaIndex *atom_indices;
    AtomId *atom_ids;
    uint32_t *next;
    CettaIndex len, cap;
    /* Open addressing by the head's spelling-stable hash. */
    SpaceHeadChain *chains;
    uint32_t chain_len, chain_cap;
    /* Occurrences without a head symbol. */
    SpaceHeadChain headless;
} SpaceHeadChains;

/* ── Equation Index (head-symbol → equations, à la Vampire LiteralIndex) ── */

#define EQ_INDEX_BUCKETS 256

typedef struct {
    /* Captured logical-order keys.  Backend-primary spaces may discard the
     * tuple projection; atom_ids remain the authority for later resolution. */
    CettaIndex *atom_indices;
    AtomId *atom_ids; /* stable equation ids for backend-primary views */
    CettaIndex len, cap;
    DiscNode *trie; /* discrimination trie over LHS patterns */
    SubstBucket subst; /* substitution tree selecting LHS patterns by position */
    SymbolId head; /* exact head if the hash bucket is homogeneous */
    bool mixed_heads; /* true when distinct exact heads share this bucket */
    bool subst_safe; /* all LHS atoms are safe for the subst-tree fast path */
    /* Only writers set this flag. The first ordered reader publishes both
     * refreshed indexes together under the space's maintenance lock. */
    _Atomic bool pending_order;
} EqBucket;

typedef struct {
    /* Open-addressed exact membership set for named equation heads.
     * Bucket collisions in the pattern index must not turn a callable-head
     * existence check into a scan and decode of every colliding equation. */
    SymbolId *slots;
    CettaIndex len;
    CettaIndex cap;
} EqHeadSet;

typedef struct {
    /* EQ_INDEX_BUCKETS buckets, allocated when the first headed equation is
     * filed; until then every bucket reads as empty. */
    EqBucket *buckets;
    EqBucket wildcard; /* equations with variable/structured LHS head */
    /* Each exact head's equations.  Bucket collisions in the pattern index
     * must not turn a head-scoped question into a scan of colliding occurrences. */
    SpaceHeadChains head_occurrences;
    /* Allocated on the first `=%` occurrence. Ordinary readers need only
     * the unifying equation projection. */
    SpaceHeadChains *directional;
    bool directional_present;
    uint32_t retired; /* coordinate retirements since the last complete build */
} EqIndex;

/* ── Type Annotation Index (: subject type) by subject head ─────────────── */

/* Declarations chained by their subject's head: the symbol itself, or the
 * symbol heading an expression subject. */
typedef struct {
    SpaceHeadChains chains;
    /* Occurrences with an open outer constructor can match a declaration without
     * being syntactically headed by ':'. They prohibit negative exclusion. */
    bool has_open_occurrences;
    bool has_non_symbol_subjects;
    /* A declaration atom (: or :<) holds an identity-carrying value, such as
     * a state cell, whose observation can change while the declaration
     * revision stands still: typings computed through it are not kept. */
    bool has_identity_occurrences;
} TypeAnnIndex;

/* One exact occurrence: its AtomId and its position, in 32 bits each while every
 * id and occurrence fits there (UINT32_MAX marks an empty narrow slot), in 64 bits
 * otherwise (CETTA_ATOM_ID_NONE marks an empty wide slot).  An occurrence occurring
 * several times holds one slot per occurrence. */
typedef struct {
    uint32_t id;
    uint32_t slot;
} ExactAtomNarrowSlot;

typedef struct {
    AtomId id;
    CettaIndex slot;
} ExactAtomSlot;

/* How many non-exact occurrences (occurrences with variables, among others) one head
 * symbol leads. */
typedef struct {
    SymbolId head;      /* SYMBOL_ID_NONE marks an empty slot */
    CettaCount occurrence_count;
} ExactIndexInexactHead;

/* Exact occurrences by AtomId, in a table that grows with the space (linear
 * probing, an occurrence per slot), built by its first reader.  The occurrences the index
 * cannot hold, the non-exact ones, are counted by head symbol instead, and
 * apart when they have none: a ground pattern whose head counts none, while
 * no non-exact occurrence lacks a head, can match only an exact occurrence, and only by
 * being it. */
typedef struct {
    void *slots;                    /* NULL until the first exact occurrence */
    size_t mask;                    /* slot count - 1 */
    size_t used;
    bool wide;                      /* ExactAtomSlot, else ExactAtomNarrowSlot */
    size_t noncanonical;            /* indexed occurrences needing equality by content */
    ExactIndexInexactHead *inexact_heads;
    size_t inexact_head_mask;
    size_t inexact_head_used;
    CettaCount inexact_unheaded;
} ExactAtomIndex;

/* ── Kinds as plans over engines ────────────────────────────────────────
 *
 * An engine stores a space's atoms through four operations: an empty store,
 * appending an atom, erasing one occurrence of an atom, and its occurrences, the
 * occurrences it holds (Mettapedia SpaceKindEngine, `Engine`).  It declares
 * the laws its occurrences keep: a bag's, in no order a read may rely on
 * (`BagLaws`), or a log's, in insertion order, an erasure closing up
 * (`LogLaws`), which are a bag's too.  Whatever indexes an engine keeps
 * accelerate its reads and never change an answer.
 *
 *   native atom ids (space.c)   log: an erasure closes up, a queue's first
 *                               by moving its front on; under a plan that
 *                               needs a bag's laws only, the last occurrence
 *                               moves into the gap instead, the cheaper
 *                               erasure `swapEngine` names, which keeps a
 *                               bag's laws and not a log's (space_occurrences_erase).
 *                               An erasure may also mark the occurrence and
 *                               close up later, all marked at once: a stable
 *                               erasure, so it keeps either laws
 *                               (space_marks_admit)
 *   kept relations (space.c,    bag: a fact is counted in its head's relation
 *     space_dense.c)            and listed after the native ones
 *   PathMap, MORK bridges       bag: the bridge's trie lists what it holds in
 *     (space_match_backend.c)   its own order
 *
 * A kind is a plan over an engine (`Plan`): what add-atom and remove-atom do
 * with the engine's operations, and the order its reads give the occurrences.  The
 * plan names the laws it needs, and runs over any engine that keeps them
 * (space_engine_carries).  An overlay is two stores of one engine
 * (`overlayOver`), a module's view of its own atoms a view of its store. */
typedef enum {
    SPACE_KIND_ATOM = 0,
    SPACE_KIND_STACK = 1,
    SPACE_KIND_QUEUE = 2,
    SPACE_KIND_HASH = 3,
    SPACE_KIND_SET = 4,
    SPACE_KIND_PRIORITY = 5,
    /* At most one atom for each key, the atoms in the order their keys were
     * first added (space.c, "Map spaces"): an add whose key another atom
     * holds is refused or replaces that atom in place, by the space's
     * declared policy. */
    SPACE_KIND_MAP = 6,
    SPACE_KIND_COUNT
} SpaceKind;

/* What a map space does with an atom whose key another atom holds. */
typedef enum {
    SPACE_MAP_REFUSE = 0,  /* the space stays as it was: DuplicateKey */
    SPACE_MAP_REPLACE = 1, /* the atom takes the other atom's place */
} SpaceMapPolicy;

/* The sequence a kind's own operations (peek, pop, get, truncate) address:
 * none, the log's insertion order, or the standard order of terms over a
 * bag (petta_semantics_term_compare), kept as an index. */
typedef enum {
    SPACE_SEQUENCE_NONE = 0,
    SPACE_SEQUENCE_INSERTION,
    SPACE_SEQUENCE_TERMS,
} SpaceSequence;

typedef struct {
    const char *name;     /* its name in new-space, and its type (Space NAME) */
    SpaceLaws laws;       /* the laws it needs of its engine */
    SpaceSequence sequence;
    /* Reads and pops take the sequence from its newest end; get and
     * truncate count from its oldest. */
    bool newest_first;
    /* An add of an atom it holds, or of an alpha-variant of one, changes
     * nothing (`setPlan`). */
    bool once;
    /* At most one atom for each key, an expression's first element when it
     * has two or more, else the atom itself, up to variables' names
     * (`mapPlan`): an add whose key another atom holds is resolved by the
     * space's policy (SpaceMapPolicy), refused or put in that atom's place;
     * an add of the held atom, or of an alpha-variant of it, changes
     * nothing. */
    bool keyed;
    /* Keeps the exact index though strict: its lookups are its own. */
    bool exact_index;
    /* Its add reads the native occurrences first (the set, and the map by
     * its key index) or its order is an index over them (the priority
     * space): no bridge carries it. */
    bool native_only;
    bool strict;          /* strict unless made full */
    const char *empty;    /* what peek and pop raise on an empty space */
} SpaceKindPlan;

/* The plans (space.c).  Every kind's add-atom appends, the set's unless it
 * holds the atom, the map's as its key decides; its remove-atom erases one
 * occurrence, the atom itself where held, else the one alpha-variant of it
 * held, over a log the oldest. */
extern const SpaceKindPlan space_kind_plans[SPACE_KIND_COUNT];
/* Whether ENGINE carries KIND's plan: it keeps the laws the plan needs, and
 * is native where the plan reads the native occurrences. */
bool space_engine_carries(SpaceEngine engine, SpaceKind kind);

/* ── Space ──────────────────────────────────────────────────────────────── */

#define MATCH_TRIE_THRESHOLD 16

/* An interval in the append-only case, a slot map after moves.
 * The issued range survives erasures, even when the space empties. */
typedef struct {
    uint64_t next, limit;
    uint64_t first;
    uint64_t *slots;
    size_t capacity;
} SpaceBirths;

typedef struct {
    uint8_t *atom_ids;
    uint8_t atom_id_width_bits;
    bool has_graded_equations;
    CettaIndex start;
    CettaIndex len, cap;
    TermUniverse *universe;
    EqIndex eq_idx;      /* indexed equations for fast lookup */
    TypeAnnIndex ty_idx; /* indexed type annotations for fast lookup */
    ExactAtomIndex exact_idx; /* exact stable-atom membership index */
    /* The occurrences' presence keys, in the form their density allows
     * (PresenceSetForm): a table of the keys (open addressing,
     * CETTA_ATOM_ID_NONE empty) while it is smaller than a bitset over the
     * ids it covers, then that bitset. */
    uint8_t *id_present;      /* the bitset, or NULL while the keys are a table */
    uint64_t id_present_bits; /* its capacity in bits */
    AtomId *id_present_table;
    uint32_t id_present_table_cap, id_present_table_used;
    CettaIndex id_present_synced_len; /* logical prefix already reflected in id_present (lazy catch-up) */
    _Atomic bool id_present_dirty;    /* removal/bulk invalidated bits: clear + full resync on next membership query */
    bool id_present_incomplete; /* pointer-backed rows omitted from the canonical projection */
    /* Two synced occurrences share a key: a removal then marks the bits stale
     * rather than taking its occurrence's key out, which the other occurrence still has. */
    bool id_present_shared;
    /* The bitset's keys that are no occurrence's id, the alpha-canonical forms of
     * occurrences with variables: the bitset holds them, one reference a key set. */
    AtomId *id_present_keys;
    CettaIndex id_present_key_len, id_present_key_cap;
    TermUniverseResourceOwner *resource_owner;
    /* The heads whose ground facts the space keeps in relations (space.c,
     * "Relations kept as bits or tables"); NULL while it keeps none.  The
     * facts they hold, over every head, which every positional read past the
     * occurrences asks.  The epoch moves whenever a head is made, takes its
     * relation or gives it back: a reader that keeps a head's relation
     * between uses checks it. */
    struct SpaceDense *dense;
    CettaCount dense_facts;
    uint64_t dense_epoch;
    /* The head last found to keep occurrences, whose facts an add asks no more
     * than their header. */
    SymbolId dense_occurrences_head;
    _Atomic bool eq_idx_dirty;
    _Atomic bool ty_idx_dirty;
    _Atomic bool exact_idx_dirty;
    _Atomic bool has_non_exact_atoms;
    _Atomic bool has_non_exact_atoms_dirty;
    /* Cached representation presence; occupies existing flag padding. */
    _Atomic bool has_proof_image;
    uint32_t secondary_index_deferral_depth;
    /* Occurrences removed and not yet contracted away (space_mark_occurrences): one bit
     * per occurrence, their number, and a Fenwick tree of the live occurrences of each
     * 64-occurrence word, which maps logical positions to occurrences while any occurrence is
     * marked. */
    uint64_t *marks;
    CettaIndex *mark_tree;
    CettaIndex marked;
    CettaIndex mark_occurrences;
    CettaIndex mark_cap;
    /* Beside each stored term holding partial values that carry type
     * evidence, the evidence of each copy held (space.c, "Type evidence
     * beside stored terms"); NULL while there is none. */
    struct SpaceDecorations *decorations;
    SpaceBirths births;
} SpaceNativeStorage;

/* Optional header/storage lifetime, independent of mutation authority. The
 * owner and operation table stay stable through every issued hold. Retain and
 * release are thread-safe and infallible; current is a nonallocating currency
 * check, not protection against concurrent mutation. Legacy caller-owned
 * Spaces leave this empty. Payload moves never move the header's owner. */
typedef struct {
    void (*retain)(void *owner);
    void (*release)(void *owner);
    bool (*current)(const void *owner);
    CettaStorageVisitor storage;
} SpaceOwnerOps;
typedef struct { void *owner; const SpaceOwnerOps *ops; } SpaceOwner;

typedef struct Space {
    union {
        SpaceNativeStorage native;
        struct {
            uint8_t *atom_ids;
            uint8_t atom_id_width_bits;
            bool has_graded_equations;
            CettaIndex start;
            CettaIndex len, cap;
            TermUniverse *universe;
            EqIndex eq_idx;
            TypeAnnIndex ty_idx;
            ExactAtomIndex exact_idx;
            uint8_t *id_present;
            uint64_t id_present_bits;
            AtomId *id_present_table;
            uint32_t id_present_table_cap, id_present_table_used;
            CettaIndex id_present_synced_len;
            _Atomic bool id_present_dirty;
            bool id_present_incomplete;
            bool id_present_shared;
            AtomId *id_present_keys;
            CettaIndex id_present_key_len, id_present_key_cap;
            TermUniverseResourceOwner *resource_owner;
            struct SpaceDense *dense;
            CettaCount dense_facts;
            uint64_t dense_epoch;
            SymbolId dense_occurrences_head;
            _Atomic bool eq_idx_dirty;
            _Atomic bool ty_idx_dirty;
            _Atomic bool exact_idx_dirty;
            _Atomic bool has_non_exact_atoms;
            _Atomic bool has_non_exact_atoms_dirty;
            _Atomic bool has_proof_image;
            uint32_t secondary_index_deferral_depth;
            uint64_t *marks;
            CettaIndex *mark_tree;
            CettaIndex marked;
            CettaIndex mark_occurrences;
            CettaIndex mark_cap;
            struct SpaceDecorations *decorations;
            SpaceBirths births;
        };
    };
    SpaceKind kind;
    /* The space's channel guard (shared_transition.h): readers of the space
     * share it, a writer excludes them.  It covers every field of this
     * struct and everything the space owns: occurrences, indexes, overlay chain,
     * declarations, revisions, journals, pinned occurrences and proof
     * images.  Its key, fixed at initialization, orders it among the
     * guards a section takes together. */
    CettaGuard guard;
    /* Readers that build the space's derived state under the read guard
     * (indexes, the match trie, cursor and journal registrations) hold this;
     * a writer, who excludes every reader, needs it not.  A flag announcing
     * derived state is atomic and turns clean only after the state is
     * built: a reader that finds it clean reads what it announces, and no
     * reader rebuilds what another reads, since only a writer dirties it. */
    CettaLeafRwLock maintenance;
    /* Strict: the space keeps only what its kind needs, and a general match
     * reads its occurrences in turn; full: it keeps the general indexes too.  Both
     * answer every operation alike. */
    bool strict;
    /* Heads take their relations from their first fact
     * (space_dense_threshold), as under CETTA_SPACE_DENSE=eager. */
    bool dense_from_first;
    /* A live projection of a module's own storage, not a writable overlay. */
    bool module_own_view;
    /* Process-local lifetime identity.  A revision identifies a state only
       within one Space lifetime; instance_id prevents pointer reuse from
       reviving cached state from a freed Space at the same address. */
    _Atomic uint64_t instance_id;
    _Atomic uint64_t revision;
    /* Currency for captured read views. Never copied with storage or reused
       after retirement; readers hold the header's existing lifetime owner. */
    _Atomic uint64_t read_stamp;
    /* Revision of the ordered equation-occurrence projection only.  Data-only
       mutations leave this coordinate unchanged; mutations whose projection
       effect is opaque advance it conservatively. */
    _Atomic uint64_t equation_revision;
    /* Revision of the declaration projection: `(: subject type)` occurrences
       only.  Callability, named arity, and effect classification read the
       equation and declaration projections together and nothing else, so
       caches of those facts key on this pair rather than on `revision`. */
    _Atomic uint64_t declaration_revision;
    /* How often what the equations and declarations say has changed.  The two
       revisions above also advance when an equation only takes the place of a
       removed atom, or is derived from the others (space_theory_keep_begin). */
    _Atomic uint64_t theory_revision;
    /* A `(:< sub super)` occurrence, or a mutation that could not be classified, has
       been published here. Never cleared: a read that finds it false knows
       the space has no subtype occurrences. */
    bool declares_subtypes;
    /* Nonzero once any non-prelude equation, module dependency, or overlay has
       been attached to this space; zero for pure data/mutation spaces so the
       compiled-route check is a single relaxed byte load. */
    _Atomic uint8_t has_user_theory;
    /* Equation revision recorded when `space_mark_imported_prefix` sealed the
       prelude prefix (packed in the alignment gap before `prefix_epoch`), so
       spaces with no user definitions stay O(1) to test at zero size cost. */
    uint32_t imported_equation_revision;
    /* Process-wide unique prefix stamp, refreshed at initialization and when
       a publication may rewrite an already visible prefix.  Append-only
       publications preserve it: the occurrences keep their positions and new occurrences
       follow them, while the facts kept in relations, which follow the
       occurrences, move as occurrences are appended (space_rule_occurrences64).  An overlay
       folds the stamps of its actual base chain into projection currency,
       so unrelated Spaces cannot invalidate its equation view. */
    _Atomic uint64_t prefix_epoch;
    /* prefix_epoch as the space's own atoms last ended it: a cursor over them
     * reads on while a linked module changes. */
    _Atomic uint64_t own_prefix_epoch;
    /* Space engine state is explicit so native, PathMap, and MORK lanes can
       share one runtime seam without confusing storage with execution. */
    SpaceMatchBackend match_backend;
    const struct Space *overlay_base;
    CettaIndex overlay_base_visible_len;
    CettaIndex *overlay_removed_base_indices;
    CettaIndex overlay_removed_base_len;
    CettaIndex overlay_removed_base_cap;
    /* What being a layer has cost: the occurrences beneath that were passed over because
     * it shows them no more, and what else that took, in these terms; and its reading. */
    _Atomic uint64_t layer_detours;
    /* The base's equation and declaration revisions, added, when the overlay
     * was made: while the sum stands, the base has the rules and declarations
     * that the overlay shows of it (space_theory_source). */
    uint64_t overlay_base_theory;
    uint64_t payload_owner_epoch;
    uint64_t payload_export_owner_epoch;
    /* The first imported_len logical atoms belong to modules this space
       imports (HE's standard library).  As in HE's module space, a query
       sees them after the space's own atoms, while listing, counting and
       removal through this space see only its own atoms.  Zero when every
       atom is the space's own. */
    CettaIndex imported_len;
    /* Modules this space imports (HE's ModuleSpace): ordered, non-owning
       handles to their spaces.  A query answers this space's own atoms, then
       each dependency's own atoms, in order; adding, removing, listing and
       counting see this space's own atoms only.  The module table owns the
       dependency spaces. */
    struct Space **deps;
    uint32_t dep_count, dep_cap;
    /* Spaces importing this one: a mutation here advances their revisions,
       so caches over their composed view go stale. */
    struct Space **importers;
    uint32_t importer_count, importer_cap;
    /* Unique stamp of changes read through the live module handles.
       Dependency appends change this, but preserve the storage prefix. */
    _Atomic uint64_t module_dependency_epoch;
    SpaceOwner lifetime;
    /* Set when the space lives only while an arena holds an atom of it: the
       evaluator's record of those holds.  NULL for a space its owner frees. */
    struct SpaceHold *arena_hold;
    /* A priority space's order over its occurrences (space.c, "Order index"); NULL
       for every other kind, and until an ordered read first asks for it. */
    struct SpaceOrder *order;
    /* A map space's key index (space_map.h) and its policy for a held key
     * (SpaceMapPolicy); the index is NULL for every other kind, and until
     * the space first reads it. */
    struct SpaceMapIndex *map_index;
    uint8_t map_policy;
    /* A replacement in place, whose leaving atom keeps its key. */
    bool map_replacing;
    /* Charged to the resource ledger's space gauges at initialization. */
    bool ledger_counted;
    /* A view import-as! made is among its dependencies: a write here that
     * spells a name the view gives is refused
     * (cetta_library_import_as_collision). */
    bool links_import_as_views;
    /* The engine's own, which no program can name: what comes to it or leaves
     * it is nobody's act, and what is read there is nobody's condition; where it is
     * laid over another space, it is read of that one. */
    bool inner;
    /* A transaction's, laid over the space that it stands for there: who is in the
     * transaction asks it for itself, and who is outside hears of that space. */
    bool laid_by_transaction;
    /* The atoms added and removed while a reader reads the space as it
       stood when it began (space.c, "Entry reads"); NULL while none does. */
    struct SpaceJournal *journal;
    /* The generated name &space(N) a PeTTa program sees for a space
       new-space made, drawn from the name supply (name_supply.h); no name
       for any other space.  The name is the space's identity, not its text:
       text spelled the same is another symbol.  Given once; no collection
       changes it.  The space holds the name's block until space_free. */
    CettaGeneratedName generated_name;
    /* The number a space no name reaches prints by, <space N>: 0 until it
       is first printed, then the next of one counter of the run, so a term
       that holds it prints the same in every run of the program
       (space_print_ordinal).  The space's identity keeps it, as it keeps
       generated_name. */
    _Atomic uint64_t print_ordinal;
    /* Strictly monotone revision of the ground equational-alias projection
       (`(=e lhs rhs)` occurrences).  Always advances on add/remove so caches
       invalidate; active-equation emptiness is read from `alias_table`, never
       from `equational_revision == 0` (LiveTheoryProjections.empty_after_edit). */
    _Atomic uint64_t equational_revision;
    /* Lazily constructed ground alias table (`src/space_alias.c`); NULL until
       an `=e` occurrence is observed so spaces without `=e` pay zero heap memory. */
    struct SpaceAliasTable *alias_table;
    /* Lazily constructed per-head clocks & seals (`src/space_theory.c`); NULL
       until a head is watched or sealed so ordinary spaces pay zero overhead. */
    struct SpaceHeadClocks *head_clocks;
    /* import-as! reads a module instance under other names (library.c).  The
     * instance's observer is told after each change of the instance is
     * published, and the views that rename it follow the change.  A view
     * holds its record here: a write addressed to the view is made to the
     * instance, in the instance's names.  NULL for every other space. */
    void (*change_observer)(struct Space *s, void *context);
    struct Space *(*change_follower)(void *context, size_t index);
    void *change_observer_context;
    void *renamed_view;
    /* Which occurrences reach a term through their parts (space_parts.h);
     * NULL until first asked, and no write of the space tends it. */
    struct SpaceContainment *containment;
    /* A step's copy, which nobody else sees, of this space: what is asked of
     * the copy is asked of the space (space_look_follow). */
    struct Space *stands_for;
    /* The list of the rules that wait at this space, NULL until one is asked
     * for; and what this space keeps of its rules if it is such a list
     * (waiting_rules.h). */
    _Atomic(struct Space *) waiting;
    struct WaitingList *rules;
    /* Its atoms that some rule remembers, their copies counted (rule_memory.h). */
    struct SpaceCopies *copies;
    /* What each file that is being loaded into it has changed there itself (library.c). */
    struct CettaOwnChanges *loads;
    /* It is a waiting list, or a transaction's copy of one. */
    bool waits;
    /* Set only on the private, immutable base of a file-backed overlay. */
    struct SpaceGroundSource *source;
} Space;

/* NativeFlatWorldV1. Source headers, their TermUniverse generation and the
 * symbol service are held and quiescent throughout these calls. This is an
 * explicit target-world image, not a clone of foreign or opaque services.
 * Encoded AtomIds remain rigid in the same held, append-only TermUniverse.
 * Neither admission nor comparison decodes a row or warms an index. */
typedef struct {
    size_t work_limit, byte_limit;
    size_t work, retained_bytes, copied_bytes, allocation_attempts;
    size_t attempted_bytes; /* includes a failed malloc request, never counted as retained */
    size_t observer_work, observer_bytes; /* actual retained observer-capacity growth */
    size_t observer_requested_bytes; /* reserved full replacement-table allocation */
    const char *refusal;
} SpaceCheckpointBudget;

typedef struct {
    uint64_t instance, prefix;
} SpaceCheckpointIssuance;

SpaceCheckpointIssuance space_checkpoint_issuance(void);
/* The Space and universe headers are independently live and quiescent.
 * Verify the actual unique format-observer edge with bounded paid reads. */
bool space_universe_registration_current(const Space *, SpaceCheckpointBudget *);
bool space_checkpoint_native_admitted(const Space *, SpaceCheckpointBudget *);
/* destination is uninitialized and *destination_ready is false on entry.
 * Once initialized it remains a real owner, including after failure. The
 * caller must retain/census/free it, and must not execute a partial image.
 * A preflight refusal leaves destination and its ready flag untouched.
 * Successful return is the completion capability; ready alone is not one. */
bool space_checkpoint_native_copy(const Space *source, Space *destination,
    bool *destination_ready, SpaceCheckpointBudget *);
bool space_checkpoint_native_compare(const Space *, const Space *,
    CettaCheckpointCompare *, SpaceCheckpointBudget *);

#ifdef CETTA_TEST_HOOKS
/* The exact-membership index, observed by its sizing tests: its slot count
 * (0 while no reader has built it), the rows it files, whether it is
 * current, how many tables were built to resize one, and how many of the
 * next table allocations fail as an exhausted allocator would. */
size_t space_exact_index_test_slots(const Space *s);
size_t space_exact_index_test_used(const Space *s);
bool space_exact_index_test_current(const Space *s);
size_t space_exact_index_test_resizes(void);
void space_exact_index_test_refuse(size_t allocations);
#endif


/* ── Space sections ─────────────────────────────────────────────────────
 *
 * A section takes the guards of exactly the spaces it touches: the space in
 * the requested mode, its mutation target (a module's own view writes its
 * module) in that mode, and, for reading, every space its composed view
 * reads (overlay base chain, module dependencies).  The extra spaces are
 * discovered by reading the space under its guard and taken in key order
 * (shared_transition.h); a section that had to take its set again reads
 * those links again before it returns.  Inside a concurrent scope only;
 * elsewhere a section is one thread-local load and a branch. */
void space_guard_section_enter(CettaGuardSection *section, const Space *s,
                               CettaGuardMode mode);
/* Several spaces at one instant: every guard is taken before anything is
 * read, so the section observes one joint cut. */
void space_guard_section_enter_spaces(CettaGuardSection *section,
                                      const Space *const *spaces,
                                      const CettaGuardMode *modes,
                                      size_t count);
/* The same for spaces that are only observed. */
void space_guard_section_observe_spaces(CettaGuardSection *section,
                                        const Space *const *spaces,
                                        size_t count);
/* Add a space found by reading (a handle read out of a held space) to a
 * section already open.  CETTA_GUARD_REACQUIRED: the section let its guards
 * go to take the set in key order; the caller revalidates what it read
 * against the spaces' revisions before using it. */
CettaGuardAcquire space_guard_section_add(CettaGuardSection *section,
                                          const Space *s,
                                          CettaGuardMode mode);
/* Whether the calling thread holds `s`'s guard (any mode). */
bool space_guard_held(const Space *s);
/* Whether the calling thread may hold `s` in MODE now: it holds it, or takes it
 * after all it holds.  A space over a source is held by who holds the world. */
bool space_guard_admits(const Space *s, CettaGuardMode mode);
/* Exclusive physical access to `s`'s derived state: nothing under the
 * space's write guard, the space's maintenance lock under its read guard. */
void space_maintenance_enter(CettaLeafRwSection *section, const Space *s);

static inline void space_guard_expect(const Space *s, CettaGuardMode mode);

static inline void space_maintenance_open(CettaLeafRwSection *section,
                                          const Space *s) {
    section->held = false;
    if (CETTA_COORDINATION_ACTIVE() && s) {
        space_guard_expect(s, CETTA_GUARD_READ);
        space_maintenance_enter(section, s);
    }
}

#define SPACE_MAINTAIN(name, space)                                       \
    __attribute__((cleanup(cetta_leaf_rw_section_close)))                 \
    CettaLeafRwSection name;                                              \
    space_maintenance_open(&(name), (space))

/* The writer of a module notes its change at a space that imports it, whose
 * own guard it does not hold: whoever reads that space holds the module for
 * reading, and the writers of two modules of one importer take turns here. */
static inline void space_importer_maintenance_open(CettaLeafRwSection *section,
                                                   const Space *importer) {
    section->held = false;
    if (CETTA_COORDINATION_ACTIVE() && importer)
        space_maintenance_enter(section, importer);
}

#define SPACE_MAINTAIN_IMPORTER(name, importer)                           \
    __attribute__((cleanup(cetta_leaf_rw_section_close)))                 \
    CettaLeafRwSection name;                                              \
    space_importer_maintenance_open(&(name), (importer))

static inline void space_guard_section_open(CettaGuardSection *section,
                                            const Space *s,
                                            CettaGuardMode mode) {
    section->held = false;
    if (CETTA_COORDINATION_ACTIVE())
        space_guard_section_enter(section, s, mode);
}

static inline void space_guard_section_open2(CettaGuardSection *section,
                                             const Space *first,
                                             CettaGuardMode first_mode,
                                             const Space *second,
                                             CettaGuardMode second_mode) {
    section->held = false;
    if (CETTA_COORDINATION_ACTIVE()) {
        const Space *spaces[2] = {first, second};
        CettaGuardMode modes[2] = {first_mode, second_mode};
        space_guard_section_enter_spaces(section, spaces, modes, 2u);
    }
}

/* Bracket one physical read (or write) of a space.  Release is part of
 * every normal C exit path through the cleanup attribute. */
#define CETTA_SCOPED_SPACE_READ(name, space)                              \
    __attribute__((cleanup(cetta_guard_section_close)))                   \
    CettaGuardSection name;                                               \
    space_guard_section_open(&(name), (space), CETTA_GUARD_READ)
#define CETTA_SCOPED_SPACE_WRITE(name, space)                             \
    __attribute__((cleanup(cetta_guard_section_close)))                   \
    CettaGuardSection name;                                               \
    space_guard_section_open(&(name), (space), CETTA_GUARD_WRITE)
/* A read of a space through its engine.  The native engine's readers build
 * derived state under the space's maintenance lock and share the guard;
 * other engines' readers build bridges and projections without it and
 * take the guard exclusively. */
static inline CettaGuardMode space_observation_mode(const Space *s) {
    SpaceEngine kind = s ? __atomic_load_n(&s->match_backend.kind,
                                           __ATOMIC_RELAXED)
                         : SPACE_ENGINE_NATIVE;
    return kind == SPACE_ENGINE_NATIVE ||
           kind == SPACE_ENGINE_NATIVE_CANDIDATE_EXACT
        ? CETTA_GUARD_READ : CETTA_GUARD_WRITE;
}

/* Add to SECTION a reader's hold of `s` and of every space its links reach,
 * each only if it is free now: false where one is being written, what was
 * taken staying the section's.  A reader under a leaf lock, which may not
 * wait for a space, asks this. */
bool space_guard_section_try_observe(CettaGuardSection *section,
                                     const Space *s);

static inline void space_guard_section_open_observe(CettaGuardSection *section,
                                                    const Space *s) {
    section->held = false;
    if (CETTA_COORDINATION_ACTIVE())
        space_guard_section_enter(section, s, space_observation_mode(s));
}

#define CETTA_SCOPED_SPACE_OBSERVE(name, space)                           \
    __attribute__((cleanup(cetta_guard_section_close)))                   \
    CettaGuardSection name;                                               \
    space_guard_section_open_observe(&(name), (space))

static inline void space_guard_section_open_observe2(
        CettaGuardSection *section, const Space *first, const Space *second) {
    section->held = false;
    if (CETTA_COORDINATION_ACTIVE()) {
        const Space *spaces[2] = {first, second};
        space_guard_section_observe_spaces(section, spaces, 2u);
    }
}

#define CETTA_SCOPED_SPACES2_OBSERVE(name, first, second)                 \
    __attribute__((cleanup(cetta_guard_section_close)))                   \
    CettaGuardSection name;                                               \
    space_guard_section_open_observe2(&(name), (first), (second))

/* A reader that says which part of the space it reads (space_look.h) opens its
 * section with one of these: a look asks for that part alone.  What it calls
 * asks for itself. */
static inline void space_guard_section_open_asked(CettaGuardSection *section,
                                                  const Space *s) {
    section->held = false;
    if (CETTA_COORDINATION_ACTIVE()) {
        CETTA_LOOK_COVER(asked);
        space_guard_section_enter(section, s, space_observation_mode(s));
    }
}

static inline void space_guard_section_open_definitions(
        CettaGuardSection *section, const Space *s) {
    space_guard_section_open_asked(section, s);
    if (__builtin_expect(cetta_look != NULL, 0))
        space_look_ask_definitions(s);
}

static inline void space_guard_section_open_matches(
        CettaGuardSection *section, const Space *s, Atom *const *patterns,
        size_t count) {
    space_guard_section_open_asked(section, s);
    if (__builtin_expect(cetta_look != NULL, 0))
        for (size_t i = 0u; i < count; i++)
            space_look_ask_matches(s, patterns[i]);
}

/* The equations and declarations, whose change moves the program's clock. */
#define CETTA_SCOPED_SPACE_DEFINITIONS(name, space)                       \
    __attribute__((cleanup(cetta_guard_section_close)))                   \
    CettaGuardSection name;                                               \
    space_guard_section_open_definitions(&(name), (space))
/* The atoms PATTERN, or one of the COUNT PATTERNS, may meet. */
#define CETTA_SCOPED_SPACE_MATCHES_EACH(name, space, patterns, count)     \
    __attribute__((cleanup(cetta_guard_section_close)))                   \
    CettaGuardSection name;                                               \
    space_guard_section_open_matches(&(name), (space), (patterns), (count))
#define CETTA_SCOPED_SPACE_MATCHES(name, space, pattern)                  \
    CETTA_SCOPED_SPACE_MATCHES_EACH(name, space,                          \
                                    ((Atom *const[]){(Atom *)(pattern)}), 1u)
/* Nothing new: what it reads was asked for when its cursor was opened. */
#define CETTA_SCOPED_SPACE_ASKED(name, space)                             \
    __attribute__((cleanup(cetta_guard_section_close)))                   \
    CettaGuardSection name;                                               \
    space_guard_section_open_asked(&(name), (space))
/* Two spaces at one instant (a copy reads one and writes the other). */
#define CETTA_SCOPED_SPACES2(name, first, first_mode, second, second_mode) \
    __attribute__((cleanup(cetta_guard_section_close)))                   \
    CettaGuardSection name;                                               \
    space_guard_section_open2(&(name), (first), (first_mode), (second),  \
                              (second_mode))

/* A new native bag initialized from ordered, ground data. */
Space *space_new_data_view(TermUniverse *universe, Atom **rows, CettaCount count);
void space_init_with_universe(Space *s, TermUniverse *universe);
/* The same for a space of the engine's own (Space.inner). */
void space_init_inner(Space *s, TermUniverse *universe);
void space_init_inner_overlay(Space *s, const Space *base);
/* Space atoms and captured views retain this owner through existing arena
 * finalizers. Closing an owner may revoke operations while holds keep its
 * header address valid. A stale owned Space never resolves as an empty one. */
bool space_owner_is_current(const Space *space);
bool space_retain_in_arena(const void *space, Arena *arena);
/* Failure leaves no registered observer/root or owned payload. */
bool space_try_init_with_universe(Space *s, TermUniverse *universe);
void space_init_overlay(Space *s, const Space *base);
/* Immutable source-backed bases require the checked local constructor. It
 * uses the source owner's captured overlay capability, where available. */
/* A public local view retains its base's admitted matching profile. Attached
 * MORK execution remains a separate service; its local view uses native
 * storage. Failure releases the initialized view's storage. */
bool space_init_overlay_local(Space *s, const Space *base);
/* Bind two fresh native spaces in the same universe as a local workspace
 * and its private read-only base. Keep the base alive for the workspace's
 * lifetime. The backing file must be immutable, as for a mapped document.
 * On failure both spaces are unchanged and the diagnostic is static. */
bool space_open_file_overlay(Space *workspace, Space *base, const char *path,
                             const char **error);
/* Borrow the module's own occurrences, excluding its imported prefix/dependencies.
 * Mutations reach the original storage. Free this view before its owner, or
 * let owner teardown detach it; the view never owns that owner's storage. */
bool space_init_module_own_view(Space *s, Space *module);
/* Tell OBSERVER, with CONTEXT, after each change of S is published (NULL
 * removes it).  FOLLOWER gives the spaces the observer writes then, by index
 * until NULL: whoever holds S for writing holds them for writing too. */
void space_set_change_observer(Space *s,
                               void (*observer)(Space *s, void *context),
                               Space *(*follower)(void *context, size_t index),
                               void *context);
/* Select observed storage without changing the view's identity. Transaction
   storage is watched until release; its previous storage remains watched so
   restoring that selection requires no allocation. */
bool space_module_own_view_select(Space *view, Space *storage);
void space_module_own_view_release(Space *view, Space *storage);
/* Whether what S stands for is storage that takes no writes: a view of a
 * snapshot, or a source without edits of its own. */
static inline bool space_is_read_only(const Space *s) {
    s = s && s->module_own_view ? s->overlay_base : s;
    return s && s->match_backend.kind == SPACE_ENGINE_SOURCE &&
           (!s->match_backend.ops || !s->match_backend.ops->source_edits);
}
/* The space whose equations and declarations S reads.  An overlay that has
 * changed none shows those of its base, while the base has changed none since
 * the overlay was made; otherwise S reads its own view.  The base has indexes
 * of them and the program has their plans.  A reader that asks the overlay
 * instead passes over every atom of the base, for each evaluated payload. */
Space *space_theory_source(const Space *s);
static inline Space *space_mutation_target(Space *s) {
    s = s && s->module_own_view ? (Space *)s->overlay_base : s;
    if (s && !space_owner_is_current(s)) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_READ_ONLY);
        return NULL;
    }
    if (space_is_read_only(s)) {
        space_match_backend_set_error(SPACE_MATCH_BACKEND_ERROR_READ_ONLY);
        return NULL;
    }
    return s;
}
void space_init(Space *s);
/* Mark the current contents as imported-module atoms.  False, leaving the
   space unchanged, for an overlay or a stack, queue or hash space. */
bool space_mark_imported_prefix(Space *s);
/* Leading logical atoms that belong to imported modules: the space's own
   count, or for an overlay the count of the space at the bottom of its
   overlay chain. */
CettaIndex space_imported_length(const Space *s);

/* Removal by marks.  A removed data occurrence is marked and left in place; the
 * logical view skips it, and one contraction later removes every marked occurrence
 * and carries the indexes once (space_settle_marks).  Marks are settled
 * before any reader that reads occurrences directly. */
CettaIndex space_marks_select(const Space *s, CettaIndex logical);
CettaIndex space_marks_physical_to_logical(const Space *s, CettaIndex *slots,
                                           CettaIndex count);
bool space_remove_logical_positions(Space *s, const CettaIndex *positions,
                                    CettaCount count);
/* Erase one occurrence in the public order, retaining the relative
 * order of the survivors also on stores that cannot mark a position. */
bool space_erase_position(Space *s, CettaIndex position);
/* Erase the first copy of a closed fact in an ordinary local bag,
 * preserving survivor order. Missing is a successful, empty edit. */
bool space_erase_first_id(Space *s, AtomId id, bool *removed);
void space_settle_marks_slow(Space *s);
static inline bool space_has_marks(const Space *s) {
    return s && s->native.marked != 0u;
}
static inline void space_settle_marks(Space *s) {
    if (space_has_marks(s))
        space_settle_marks_slow(s);
}
/* Append `dependency` to `importer`'s dependencies unless it is already
   there.  False on allocation failure or for a space importing itself.  A
   change of the list advances the importer's revisions. */
bool space_add_dependency(Space *importer, Space *dependency);
/* IMPORTER links DEPENDENCY no longer. */
void space_remove_dependency(Space *importer, Space *dependency);
/* The space `s` is an overlay of, NULL for none: asked with or without the
 * guard of `s`. */
static inline const Space *space_base(const Space *s) {
    return __atomic_load_n(&s->overlay_base, __ATOMIC_ACQUIRE);
}
/* A read or a change of `s` itself (cetta_guard_expect).  A source's space is
 * the world's. */
static inline void space_guard_expect(const Space *s, CettaGuardMode mode) {
#ifdef CETTA_GUARD_CHECKS
    if (s && !(__atomic_load_n(&s->match_backend.kind, __ATOMIC_RELAXED) ==
                   SPACE_ENGINE_SOURCE && cetta_world_held()))
        cetta_guard_expect(&s->guard, mode);
#else
    (void)s;
    (void)mode;
#endif
}

/* The dependencies a read composes after `s`'s own atoms: an overlay reads
   through those of the space at the bottom of its overlay chain. */
static inline uint32_t space_dependency_count(const Space *s) {
    const Space *base;
    while (s && (base = space_base(s))) {
        if (s->module_own_view)
            return 0u;
        s = base;
    }
    return s ? __atomic_load_n(&s->dep_count, __ATOMIC_RELAXED) : 0u;
}
static inline Space *space_dependency_at(const Space *s, uint32_t index) {
    while (s && s->overlay_base) {
        if (s->module_own_view)
            return NULL;
        s = s->overlay_base;
    }
    space_guard_expect(s, CETTA_GUARD_READ);
    return s && index < s->dep_count ? s->deps[index] : NULL;
}
/* The occurrences a query of `s` reads, as one sequence: `s`'s logical atoms, then
   each dependency's own atoms in import order.  For a space without
   dependencies this is its logical sequence.  Listing, counting and mutation
   use the logical sequence instead. */
CettaCount space_view_length64(const Space *s);
Atom *space_view_get_at64(const Space *s, CettaIndex index);
/* Give `dst`, holding a copy of `src`'s logical atoms, src's module view:
   the same imported prefix and the same dependencies.  False on allocation
   failure. */
bool space_copy_module_view(Space *dst, const Space *src);
/* Whether reads of `s` compose dependencies.  The composed readers (equation
   queries and cursors, match, conjunctions, declared types) answer for such a
   space; an accelerator that reads one space's storage or indices declines. */
static inline bool space_has_dependencies(const Space *s) {
    return space_dependency_count(s) != 0u;
}
/* Whether EXPRESSION is a space expression of the read algebra:
   (, A B ...), the meet of its spaces, or (| A B ...), their additive
   union.  It is a read-only view, which a read of it builds and no write
   reaches: a write's operand that is one names no writable space. */
static inline bool petta_space_expression_is_algebra(const Atom *expression) {
    if (!expression || expression->kind != ATOM_EXPR ||
        expression->expr.len < 2u)
        return false;
    const Atom *head = expression->expr.elems[0];
    return head && head->kind == ATOM_SYMBOL &&
           (atom_symbol_current_id(head) == g_builtin_syms.comma ||
            atom_symbol_current_id(head) == g_builtin_syms.pipe);
}
/* The active session's grounded operation types: in a language whose
   grounded operations type themselves (HE's Grounded::type_), type lookup
   for such a symbol answers these alone, and declarations written for the
   name do not change them.  0 for every other symbol and language.  Weak:
   a binary without the evaluator types every symbol by declarations. */
uint32_t space_session_grounded_symbol_types(SymbolId symbol,
                                             Atom *const **types)
    __attribute__((weak));
/* Whether the active session reads function types curried (HE's
 * curried-arrows setting).  Weak, as above: without the evaluator, no. */
bool space_session_curried_arrows(void) __attribute__((weak));
/* Whether the active session types HE by its dependent rules (the he-dtt
 * profile), and the deterministic evaluation that gives a type's normal
 * form: false when the type has no unique result. Weak: without the
 * evaluator, HE is not dependently typed. */
bool space_session_he_dtt(void) __attribute__((weak));
bool space_session_he_type_conversion(void) __attribute__((weak));
/* Whether an ill-typed argument is typed by the type of its function, as Rust
 * HE main reads it, rather than refusing the call with its error. */
bool space_session_he_errors_as_types(void) __attribute__((weak));
bool space_session_type_normal_form(Space *s, Arena *a, Atom *type,
                                    Atom **normal) __attribute__((weak));
/* The value of a closed argument at the type its position demands, by the
 * same bounded pure evaluation: false unless its results are all one atom
 * which is neither Empty nor an error. Weak, as above. */
bool space_session_argument_value(Space *s, Arena *a, Atom *argument,
                                  Atom *demand, Atom **value) __attribute__((weak));
/* Prepare normal forms for a retry of the same type comparison. */
bool space_he_convert_types(Space *s, Arena *a, Atom **left, Atom **right,
                            const Bindings *bindings);

/* HE's dependent typing (space_he_dtt.inc). */
struct CettaTypeInferenceBudget;
bool space_he_dtt_active(void);
/* What a dependent position's binder names, for the interpreter's check of
 * a call: as space_he_dtt.inc's dtt_received_argument, given the later
 * parameter types and the result type. NULL when no atom can be made. */
Atom *space_he_dtt_received_argument(Space *s, Arena *a, Atom *argument,
                                     Atom *domain, Atom *binder, Atom **later,
                                     uint32_t later_count, const Bindings *b);
/* How many unknown values the checker has made: an unknown made since a
 * count was read has an id at least that count. */
uint64_t space_he_dtt_unknowns_made(void);
/* The variables a call's check opens its unknowns into, one per unknown. */
typedef struct {
    uint64_t *ids;
    Atom **vars;
    uint32_t len, cap;
} SpaceHeDttOpened;
void space_he_dtt_opened_free(SpaceHeDttOpened *opened);
/* `atom` with each unknown made since `since` replaced by its variable. */
Atom *space_he_dtt_open_unknowns(Arena *a, Atom *atom, uint64_t since,
                                 SpaceHeDttOpened *opened);
/* The same for every value of `env`; false when it cannot be rewritten. */
bool space_he_dtt_open_bindings(Arena *a, Bindings *env, uint64_t since,
                                SpaceHeDttOpened *opened);
/* Whether a variable is one an unknown was opened into. */
bool space_he_dtt_opened_var(const SpaceHeDttOpened *opened, const Atom *var);
uint32_t space_he_dtt_valid_types(Space *s, Arena *a, Atom *atom,
                                  Atom ***out_types, bool own_rows,
                                  struct CettaTypeInferenceBudget *budget);
/* HE-fixed's bound on subtype derivations (max-type-depth), 0 for none, and
 * the errors with which it left the last interpreter query unfinished. */
extern _Thread_local uint32_t g_space_he_dtt_type_depth;
extern _Thread_local uint32_t g_space_he_dtt_unfinished_len;
extern _Thread_local bool g_space_he_dtt_applications;
static inline uint32_t space_he_dtt_type_depth(void) {
    return g_space_he_dtt_type_depth;
}
uint32_t space_he_dtt_set_type_depth(uint32_t depth);
/* The bound HE's lazy checks first search with when the program sets none,
 * and the most an analysis of CeTTa's own searches. */
#define SPACE_HE_DTT_SEARCH_BOUND 64u
/* A query made as one of HE's own eager steps takes the program's bound as
 * it is, none included. Returns the previous setting. */
bool space_he_dtt_set_exact(bool exact);
static inline void space_he_dtt_unfinished_reset(void) {
    g_space_he_dtt_unfinished_len = 0u;
}
static inline bool space_he_dtt_unfinished_pending(void) {
    return g_space_he_dtt_unfinished_len != 0u;
}
/* The application view of an expression value's types, for its cast. */
bool space_he_dtt_set_applications(bool on);
static inline bool space_he_dtt_applications_active(void) {
    return g_space_he_dtt_applications;
}
uint32_t space_he_dtt_unfinished(Arena *a, Atom ***errors);
bool space_he_dtt_is_unfinished_error(Atom *error);
/* The errors of a query typed by HE's runner, none when it has a valid
 * typing: only the unfinished errors when its search was left unfinished. */
uint32_t space_he_dtt_query_errors(Space *s, Arena *a, Atom *atom,
                                   Atom ***errors);
uint32_t space_he_dtt_get_types(Space *s, Arena *a, Atom *atom,
                                Atom ***out_types);
uint32_t space_he_dtt_check_added(Space *s, Arena *a, Atom *atom,
                                  Atom ***errors);
bool space_he_dtt_match_types(Space *s, Arena *a, Atom *left, Atom *right,
                              Bindings *b);
/* A head's type as a function type when it converts to one. A type which
 * converts to an ill-formed one, such as an alias of a dependent type whose
 * binder is out of scope, is NULL, with that error in *error. */
Atom *space_he_dtt_head_type(Space *s, Arena *a, Atom *type, Atom **error);
/* The errors among an atom's typings, beside valid ones too; the caller
 * frees *errors. */
uint32_t space_he_dtt_error_typings(Space *s, Arena *a, Atom *atom,
                                    Atom ***errors);
Atom *space_he_dtt_normal_form(Space *s, Arena *a, Atom *type);
bool space_he_dtt_value_typing(bool on);
bool space_he_dtt_converting(void);
bool space_he_dtt_conversion_allows(SymbolId id);
void space_he_dtt_conversion_block(void);
bool space_he_dtt_conversion_take_blocked(void);
/* The function type `type` read curried at `given` arguments: its domains,
 * with those of a result arrow after them, the first `given` the call's and
 * the rest the result's.  NULL when it has fewer than `given` in all. */
Atom *space_curried_function_type(Arena *a, Atom *type, CettaExprLen given);
/* How a call of `given` arguments reads the function types `types`, full
 * arity first: 0 as declared (some type takes exactly `given`, or none reads
 * it curried, or a type is not a function type); 1 a partial application
 * (the types taking more); 2 an over-application (the types taking fewer
 * whose result is an arrow taking the rest). */
unsigned space_curried_call_rank(Atom *const *types, uint32_t count,
                                 CettaExprLen given);
/* The rank of one function type's reading (3: it does not read the call). */
unsigned space_curried_type_rank(Atom *type, CettaExprLen given);
/* space_curried_call_rank of the symbol `head`'s grounded or declared
 * types, read as stored: no type is instantiated, so the check takes no
 * frame identity. */
unsigned space_curried_head_rank(Space *s, Arena *a, Atom *head,
                                 CettaExprLen given);
void space_free(Space *s);
/* Owned index allocations; the Space object and borrowed TermUniverse have
 * independent owners and are not charged by this visitor. */
void space_storage_census(const Space *s, CettaStorageCensus *census);
/* Explicit holds for native descriptors that borrow a temporary Space
 * without carrying an Atom. The token survives an explicit owner teardown;
 * releasing it never dereferences the retired Space. Embeddings without
 * temporary-space ownership may omit these hooks. */
void *space_lifetime_pin(Space *s) __attribute__((weak));
void space_lifetime_unpin(void *hold) __attribute__((weak));
bool space_lifetime_pin_keeps_storage(void *hold) __attribute__((weak));
void space_lifetime_rebase(Space *s, const Space *base) __attribute__((weak));
/* Drain released temporary-space owners at an evaluator-safe boundary.
 * False when an enclosing execution still requires deferred cleanup. */
bool space_reclaim_unheld(void) __attribute__((weak));
void space_reclaim_resource_cycles(TermUniverse *) __attribute__((weak));
bool space_reclamation_due(void) __attribute__((weak));
void space_execution_analysis_cache_free_for_current_thread(void);

/* A selected image of the existing query-effect cache. Selection borrows
 * the image until the caller restores the previous one; no source lifetime
 * is acquired by copying revision tokens. All operations are serial. */
typedef struct SpaceExecutionAnalysisCache SpaceExecutionAnalysisCache;
SpaceExecutionAnalysisCache *space_execution_analysis_cache_current(void);
SpaceExecutionAnalysisCache *space_execution_analysis_cache_new(void);
/* Raw selection preserves NULL/default separately from the effective store. */
SpaceExecutionAnalysisCache *space_execution_analysis_cache_selected(void);
SpaceExecutionAnalysisCache *space_execution_analysis_cache_select(
    SpaceExecutionAnalysisCache *image);
bool space_execution_analysis_cache_admitted(const SpaceExecutionAnalysisCache *,
    size_t inspection_limit);
bool space_execution_analysis_cache_copy(const SpaceExecutionAnalysisCache *,
    size_t entry_limit, SpaceExecutionAnalysisCache **out);
void space_execution_analysis_cache_destroy(SpaceExecutionAnalysisCache *);
void space_execution_analysis_cache_storage(const SpaceExecutionAnalysisCache *,
    CettaStorageCensus *);
bool space_execution_analysis_cache_compare(const SpaceExecutionAnalysisCache *,
    const SpaceExecutionAnalysisCache *, const CettaCheckpointCompare *);
Atom *space_store_atom(Space *s, Arena *fallback, Atom *atom);
void space_add(Space *s, Atom *atom);
void space_add_atom_id(Space *s, AtomId atom_id);
/* An omitted declaration has a fixed outer symbol and arity. OPEN also
 * identifies omitted occurrences whose outer form is unknown. */
bool space_atom_id_requires_authored_order(const Space *s,
                                           AtomId atom_id, const Atom *atom,
                                           bool *open);
/* Replay one ordered declaration block. Backends may apply it transactionally
   as one publication. Singular replay stops at the first refusal and returns
   false, keeping the prefix already accepted. */
bool space_add_atom_ids_batch(Space *s, const AtomId *atom_ids,
                              CettaCount atom_count);
/* As space_add_atom_ids_batch, for atoms each its own alpha key (ground,
 * or with its variables numbered as an alpha key numbers them): a set finds
 * the ones it holds by their ids. */
bool space_add_alpha_keys_batch(Space *s, const AtomId *keys,
                                CettaCount count);

/* Publish preflighted distinct, absent ground data keys in one append. The
 * caller holds the writer through membership tests and authorization. */
bool space_publish_fresh_data(Space *s, const AtomId *keys, CettaCount count);
bool space_prepare_projected_births(Space *s, CettaIndex len);
void space_publish_projected_births(Space *s, CettaIndex len);
bool space_admit_atom(Space *s, Arena *fallback, Atom *atom);
bool space_admit_atom_from_source_arena(
    Space *s, Arena *fallback, const Arena *source_arena, Atom *atom);
/* Admit a scoped occurrence to native storage, keeping captured VarIds. Native
 * sets compare scoped occurrences by their exact keys. */
bool space_admit_scoped_atom(Space *s, const Arena *source_arena, Atom *atom);
/* Store one already-evaluated occurrence sequence with one backend
 * publication where the active engine supports it.  Source order and
 * duplicate occurrences are authoritative; unsupported engines replay the
 * same singular admissions in order. */
bool space_admit_atoms_batch_from_source_arena(
    Space *s, Arena *fallback, const Arena *source_arena,
    Atom *const *atoms, CettaCount atom_count);
TermUniverseError space_term_universe_last_error_code(const Space *s);
void space_linearize(Space *s);
void space_mark_derived_state_dirty(Space *s);
/* Take, or drop, the reference each live occurrence holds on its atom, when the
 * occurrences are adopted or given up wholesale. */
void space_occurrences_hold(Space *s);
void space_occurrences_release(Space *s);

/* Relations kept as bits or tables.  The facts a space keeps in relations
 * count in its length and answer its membership tests, adds and removals; a
 * reader of occurrences that does not read relations gives them back to the occurrences
 * first: space_dense_settle for every head, or for the head HEAD only
 * (SYMBOL_ID_NONE: every head).  space_dense_settle_for_pattern settles the
 * head a pattern names, or every head when its head is not a symbol. */
void space_dense_settle(Space *s, SymbolId head);
void space_dense_settle_for_pattern(Space *s, const Atom *pattern);
/* space_dense_settle_for_pattern for an expression of LEN elements headed by
 * the symbol HEAD. */
void space_dense_settle_for_head(Space *s, SymbolId head, CettaExprLen len);
void space_dense_settle_for_patterns(Space *s, Atom *const *patterns,
                                     CettaExprLen count);
/* The facts held in relations, over every head. */
static inline CettaCount space_dense_facts(const Space *s) {
    return s ? s->native.dense_facts : 0u;
}
/* A value that moves whenever the space's relations change form: a head
 * made (its entries may move), a relation taken or given back. */
static inline uint64_t space_dense_epoch(const Space *s) {
    return s ? s->native.dense_epoch : 0u;
}
/* Count the facts the relations hold that match (h c1 ... ck), given as
 * the LEN COLUMNS: each a variable, distinct from the others, which takes
 * anything, or a ground atom.  A head that is a variable reads every
 * relation of k columns.  False when the relations cannot answer: in a
 * concurrent-evaluation scope, for a column a number other than an
 * integer, which may equal one by value, or for columns no relation has. */
bool space_dense_count_columns(const Space *s, Atom *const *columns,
                               CettaExprLen len, CettaCount *count);
/* A head's relation as its readers see it: ARITY columns, held as BITS
 * (two columns) or as a TABLE (the other unset).  DEEP: a relation of deep
 * facts whose spine is its head over holes, whose columns may hold
 * expressions. */
typedef struct {
    uint32_t arity;
    AtomId head_id;
    const CettaDenseRelation *bits;
    CettaTupleTable *table;
    struct SpacePackedRows *rows;
    bool deep;
} SpaceDenseForm;
/* The relation of HEAD in *FORM; false when the space keeps none for it
 * (or a concurrent-evaluation scope is open).  Facts of HEAD may also be
 * occurrences: a reader of a relation asks the occurrences too, between
 * space_dense_reading_begin and _end, which keep the guards from giving
 * the relation back meanwhile. */
typedef struct CettaProofImage CettaProofImage;
typedef struct CettaProofAtomLayout CettaProofAtomLayout;
typedef enum {
    SPACE_PROOF_IMAGE_DECLINED = 0,
    SPACE_PROOF_IMAGE_READY,
    SPACE_PROOF_IMAGE_CAPACITY,
} SpaceProofImageStatus;
/* Explicit data storage only: no source producer or execution permission.
 * Success retains IMAGE independently and publishes one append mutation.
 * The borrowed TU/symbol session must outlive the Space as for native occurrences. */
SpaceProofImageStatus space_attach_proof_image(Space *, SymbolId head,
    const CettaProofAtomLayout *, CettaProofImage *);
typedef struct CettaProofBatchStore CettaProofBatchStore;
typedef struct CettaProofBatchTransaction CettaProofBatchTransaction;
typedef struct CettaProofBatchView CettaProofBatchView;
/* The full batch declarations are separate to keep ordinary Space clients
 * independent of producer storage internals. */
/* Failure keeps the old logical bag/image; READY preserves semantic revisions. */
SpaceProofImageStatus space_settle_proof_images(Space *);
/* The guarded bodies are cold on ordinary storage. False reports an
 * expansion refusal through the existing backend error channel. */
bool space_prepare_proof_read_slow(Space *s, const Atom *pattern);
bool space_has_proof_image_slow(const Space *, SymbolId head);
static inline bool space_prepare_proof_read(Space *s, const Atom *pattern) {
    const Space *read = s;
    while (read && !atomic_load_explicit(&read->native.has_proof_image, memory_order_acquire))
        read = read->overlay_base;
    return !read || space_prepare_proof_read_slow(s, pattern);
}
static inline bool space_has_proof_image(const Space *s, SymbolId head) {
    return s && atomic_load_explicit(&s->native.has_proof_image, memory_order_acquire) &&
        (head == SYMBOL_ID_NONE || space_has_proof_image_slow(s, head));
}

bool space_dense_form(const Space *s, SymbolId head, SpaceDenseForm *form);
/* Whether the relation PATTERN's head keeps is flat (a relation of deep
 * facts whose spine is the head over holes is), with PATTERN's length: then
 * each of PATTERN's elements reads one column of the relation's facts, an
 * expression holding variables matching the column's terms. */
bool space_dense_flat_reads(const Space *s, const Atom *pattern);
/* The relation's facts whose columns equal FIXED's (CETTA_DENSE_ANY free;
 * FIXED NULL leaves every column free), visited or counted, and every fact
 * held, counted.  A walk may build an index of the relation: it takes no
 * fact and changes no answer. */
bool space_dense_form_each(SpaceDenseForm form, const CettaDenseId *fixed,
                           CettaTupleVisit visit, void *context);
uint64_t space_dense_form_count(SpaceDenseForm form,
                                const CettaDenseId *fixed);
uint64_t space_dense_form_facts(SpaceDenseForm form);
/* Whether no occurrence can match a fact of `head` beside its relation: the head
 * keeps a relation, none of its facts is an occurrence, and no occurrence's head is open. */
bool space_dense_head_occurrences_absent(Space *s, SymbolId head);
/* Whether the space keeps a flat relation of ARITY columns for HEAD, and
 * then in *HELD whether it holds the fact (HEAD c1 ... ck) of the ids
 * COLUMNS, which needs no record of its own. */
bool space_dense_holds_columns(const Space *s, SymbolId head,
                               const AtomId *columns, uint32_t arity,
                               bool *held);
/* Whether a fact the space keeps in a relation may meet PATTERN: some are
 * kept, and the pattern is no expression headed by a symbol, or its head
 * keeps facts in a relation.  A reader of occurrences alone answers PATTERN only
 * where this is false. */
bool space_dense_may_meet(const Space *s, const Atom *pattern);
/* The spine of the relation of deep facts S keeps for HEAD, copied into
 * OUT; false when S keeps none. */
bool space_dense_deep_spine(Space *s, SymbolId head, CettaSkeleton *out);
/* Add to the set S the COUNT facts of HEAD whose holes under SPINE are
 * HOLES (SPINE->holes ids each), as adding each fact's atom would: into
 * HEAD's relation while it keeps that spine, unless the set holds the fact,
 * and as an occurrence otherwise.  False when a fact could not be added. */
bool space_add_deep_holes(Space *s, SymbolId head, const CettaSkeleton *spine,
                          const AtomId *holes, CettaCount count);
/* Whether a pattern names a head the space keeps a relation of its columns
 * for: the native query's loops read relations; the planners that read
 * occurrences would give them back to the occurrences. */
/* Whether one of PATTERNS may read the facts of a relation of deep facts
 * (its head keeps facts as a skeleton and holes), which the joins over
 * relations do not read. */
bool space_dense_deep_meets(const Space *s, Atom *const *patterns,
                            size_t count);
bool space_dense_meets_patterns(const Space *s, Atom *const *patterns,
                                size_t count);
/* Whether no fact a relation of the space keeps can match any of the
 * patterns: each is an expression whose head is a symbol with no relation
 * of its columns, so a reader of them may read the occurrences alone. */
bool space_dense_patterns_miss(const Space *s, Atom *const *patterns,
                               size_t count);
void space_dense_reading_begin(void);
void space_dense_reading_end(void);
/* Before adding IDS: a head whose facts among them reach the threshold
 * for a relation takes its relation now, so that none of them is an occurrence. */
void space_dense_prepare_adds(Space *s, const AtomId *ids, CettaCount count);
/* Whether the space may keep the facts of HEAD in a relation: it admits
 * relations, and HEAD has not given its relation back to occurrences. */
bool space_dense_may_hold(const Space *s, SymbolId head);
/* Add the facts (h c1 ... ck), k = ARITY: h by its symbol and id, each
 * fact by the k ids of its columns in TUPLES.  While the space keeps a
 * relation of k columns for h the facts need no records; the others are
 * occurrences.  A set adds no fact it holds. */
bool space_add_dense_tuples(Space *s, SymbolId head, AtomId head_id,
                            uint32_t arity, const AtomId *tuples,
                            CettaCount count);
/* Take the ground fact ATOM from its relation, by its parts (a fact a
 * relation keeps may have no record of its own): the copies removed, 0 or
 * 1. */
CettaCount space_dense_remove_ground(Space *s, Atom *atom);
void space_discard_native_logical_view(Space *s);
/* Drop the full logical tuple projection while retaining revision-independent
 * equation/type descriptors. The backend mutation caller remains responsible
 * for invalidating either descriptor when its corresponding occurrence class changes. */
void space_discard_native_logical_view_preserving_dispatch(Space *s);
void space_note_external_backend_mutation(Space *s);
/* Invalidate read-view admission after a representation/profile change.
 * Shared callers hold the physical transition guard through the whole change.
 * This is neither a row publication nor a grant of ownership or authority. */
void space_read_view_invalidate(Space *s);
void space_note_write_authority_change(Space *s);
Space *space_heap_clone_shallow(Space *src);
typedef enum {
    SPACE_ADDITIVE_COPY_UNSUPPORTED = 0,
    SPACE_ADDITIVE_COPY_READY,
    SPACE_ADDITIVE_COPY_FAILED,
} SpaceAdditiveCopyResult;
/* Make a fresh heap-owned bag from both inputs without giving their flat
 * kept relations back to occurrences. READY returns the complete result in OUT;
 * the caller owns it. UNSUPPORTED changes nothing and admits a generic
 * atom-copy route. FAILED destroys its private partial result and must not
 * be retried as if it were an unsupported representation. OUT is otherwise
 * NULL. The native route requires plain same-universe storage outside a
 * concurrent scope; ordered raw occurrences retain their relative order. */
SpaceAdditiveCopyResult space_heap_additive_copy(
    TermUniverse *destination_universe, Space *left, Space *right, Space **out);
typedef struct {
    Space *destination, *source;
    const Space *overlay_base;
    struct SpaceHeadClocks *write_seals;
    Space **added_dependencies;
    uint32_t added_count;
} SpaceReplacement;
/* The caller serializes the whole prepare/publish interval. Preparation
 * retains logical contents on failure. Discard releases staged ownership. */
bool space_prepare_replacements(SpaceReplacement *, size_t,
                                Space *(*project)(void *, Space *), void *context);
void space_commit_replacement(SpaceReplacement *);
void space_discard_replacement(SpaceReplacement *);
bool space_replace_contents(Space *dst, Space *src);
/* Makes S a space like MADE, with the atoms it holds, in UNIVERSE. */
bool space_init_like(Space *s, const Space *made, TermUniverse *universe);
/* Replace the first local occurrence matching `old_atom` with `new_atom` in
 * place, preserving row order.  Returns false when absent or unsupported. */
bool space_replace_first_atom_in_place(Space *s, Atom *old_atom, Atom *new_atom);
/* Notified after a space takes over the contents of a space with another
 * lifetime identity, so that records keyed by the source's identity follow
 * its contents.  There is one subscriber. */
typedef void (*SpaceContentsMovedHook)(uint64_t from_instance,
                                       uint64_t to_instance);
void space_set_contents_moved_hook(SpaceContentsMovedHook hook);
SpaceContentsMovedHook space_contents_moved_hook(void);
/* Retiring a logical instance is distinct from replacing its storage. A
 * move first publishes its old source identity to the contents subscriber,
 * then retires that identity. The destination identity survives. Calls are
 * serialized with the space's other lifetime operations; one subscriber. */
typedef void (*SpaceInstanceRetiredHook)(uint64_t instance);
void space_set_instance_retired_hook(SpaceInstanceRetiredHook hook);
const char *space_kind_name(SpaceKind kind);
bool space_kind_from_name(const char *name, SpaceKind *out);
void space_set_strict(Space *s, bool strict);
/* DST, still empty, becomes the kind of space SRC is: its kind, what a map
 * does with a key it holds, and whether it is strict. */
void space_copy_kind(Space *dst, const Space *src);
/* The plan of S's kind; the atom kind's for no space. */
static inline const SpaceKindPlan *space_plan(const Space *s) {
    return &space_kind_plans[s ? s->kind : SPACE_KIND_ATOM];
}
/* Whether the plan's reads follow an order: a log's insertion order (a
 * stack, a queue, a map), or the standard order of terms (a priority
 * space).  A read in any other order declines for it. */
static inline bool space_is_ordered(const Space *s) {
    const SpaceKindPlan *plan = space_plan(s);
    return plan->laws == SPACE_LAWS_LOG || plan->sequence == SPACE_SEQUENCE_TERMS;
}
/* Whether the plan needs a log's laws of its engine, the sequence being its
 * insertion order: a stack's, a queue's and a map's.  A priority space's engine
 * keeps a bag's, its order an index over them: a read that takes no order
 * (a count, a membership) reads it as a bag. */
static inline bool space_occurrences_in_kind_order(const Space *s) {
    return space_plan(s)->laws == SPACE_LAWS_LOG;
}
/* Whether a read of the space runs from its newest atom to its oldest: a
 * stack's.  A queue's and a map's reads run from the oldest. */
static inline bool space_reads_newest_first(const Space *s) {
    return space_plan(s)->newest_first;
}
static inline bool space_is_priority(const Space *s) {
    return space_plan(s)->sequence == SPACE_SEQUENCE_TERMS;
}
/* Whether a pop takes the oldest atom: a log read from its oldest, a
 * queue.  A stack, and a space of no sequence, pop the newest; a priority
 * space its least, by its order. */
static inline bool space_pops_oldest(const Space *s) {
    return space_occurrences_in_kind_order(s) && !space_reads_newest_first(s);
}
/* The atom of a priority space with RANK atoms before it in its order; NULL
 * when it holds no such atom. */
Atom *space_priority_get_at64(const Space *s, CettaIndex rank);
/* Put COUNT logical positions of a priority space's live occurrences in the order
 * the space reads them. */
void space_priority_order_positions(Space *s, CettaIndex *positions,
                                    CettaIndex count);
/* The logical positions of the occurrences of a priority space equal to the ground
 * ATOM.  False when they could not be found; *OUT is the caller's to free. */
bool space_priority_equal_positions(Space *s, Atom *atom, CettaIndex **out,
                                    CettaIndex *count_out);
/* The logical positions of the occurrences of a priority space that may match
 * PATTERN, for a reader that takes them all, as a bag: the occurrences equal to a
 * ground pattern, or the occurrences of the ranges of the order the pattern's
 * ground front selects (the occurrences that begin with it and the occurrences holding a
 * variable inside it); in a space that keeps its general indexes, the occurrences
 * an index hands over where they are fewer.  False where the order cannot
 * search for the pattern; *OUT is the caller's to free. */
bool space_priority_candidates(Space *s, Atom *pattern, CettaIndex **out,
                               CettaIndex *count_out);
/* The logical positions of the occurrences a ground PATTERN matches, found through
 * the order where they are exactly the occurrences equal to it.  False where that
 * does not hold; *OUT is the caller's to free. */
bool space_priority_exact_positions(Space *s, Atom *pattern, CettaIndex **out,
                                    CettaIndex *count_out);
/* The logical positions of the occurrences that are the open ATOM, the same or the
 * same but for its variables' names; false when the order cannot find them. */
bool space_priority_alike_positions(Space *s, Atom *atom, CettaIndex **out,
                                    CettaIndex *count_out);
/* RANKS[i]: how many of the COUNT positions stand before POSITIONS[i] in the
 * order the space reads them.  False when the places could not be found. */
bool space_priority_dense_ranks(Space *s, const CettaIndex *positions,
                                CettaIndex count, CettaIndex *ranks);
/* Whether a general match reads LEN occurrences in turn instead of an index: a
 * small space, or a strict one. */
static inline bool space_match_reads_occurrences(const Space *s, CettaIndex len) {
    return len <= MATCH_TRIE_THRESHOLD || (s && s->strict);
}
/* The exact index is kept by a full space, and by a hash space, whose
 * lookups are its kind's own. */
static inline bool space_keeps_exact_index(const Space *s) {
    return s && (!s->strict || space_plan(s)->exact_index);
}
static inline bool space_is_set(const Space *s) {
    return space_plan(s)->once;
}
/* Whether the plan reads its engine's occurrences as a bag and keeps no
 * sequence of its own: the atom, hash and set kinds, which the accelerations
 * written for plain occurrences admit (kept relations, the head index, the
 * alias scan).  A bag's reads promise no order, so a relation may list its
 * head's facts after the occurrences, and its reads agree with any other
 * listing as bags; the hash kind's exact index is its lookup, beside them. */
static inline bool space_plan_plain_bag(const Space *s) {
    const SpaceKindPlan *plan = space_plan(s);
    return plan->laws == SPACE_LAWS_BAG &&
           plan->sequence == SPACE_SEQUENCE_NONE;
}
/* Whether the plan is the bag's over plain occurrences (`bagPlan`):
 * append, erase, the occurrences as they come, and no lookup of its own.
 * The atom kind. */
static inline bool space_plan_is_bag(const Space *s) {
    return space_plan_plain_bag(s) && !space_plan(s)->once &&
           !space_plan(s)->exact_index;
}
/* Whether the plan keeps one atom for each key: the map. */
static inline bool space_is_map(const Space *s) {
    return space_plan(s)->keyed;
}
/* Whether an atom and its variants are held once: by a set or a map. */
static inline bool space_holds_once(const Space *s) {
    return space_is_set(s) || space_is_map(s);
}
/* A map space's policy for an atom whose key another atom holds, declared
 * when it is made. */
void space_set_map_policy(Space *s, SpaceMapPolicy policy);
SpaceMapPolicy space_map_policy(const Space *s);
const char *space_map_policy_name(SpaceMapPolicy policy);
bool space_map_policy_from_name(const char *name, SpaceMapPolicy *out);
/* What an add does with a firing's make (space_admits_firing): add it, add
 * nothing (a set or a map holds it, or an alpha-variant of it, already), or
 * put it in the place of DISPLACED, the atom that held its key (a map's
 * replace). */
typedef enum {
    SPACE_MAKE_ADDS = 0,
    SPACE_MAKE_HOLDS,
    SPACE_MAKE_DISPLACES,
} SpaceMakeEffect;
typedef struct {
    SpaceMakeEffect effect;
    AtomId displaced;
} SpaceMake;
/* Whether S admits the atoms a firing makes in it, MADE in their order,
 * once the atoms the firing takes from it, TAKEN, have left, and what each
 * make will do.
 *  - A map admits each as its add does: a key no atom then holds is added,
 *    a key held by the very atom (or an alpha-variant of it) adds nothing,
 *    and a key another atom holds takes that atom's place under the replace
 *    policy.  Under refuse such a make is refused before anything is taken
 *    or made: false, its index in *REFUSED_OUT and the backend's DuplicateKey
 *    set, as add-atom's write would be refused.
 *  - A set admits every make: one of an atom it then holds (or an
 *    alpha-variant of it), held before the firing and not taken, or made
 *    before it by the same firing, adds nothing.
 * EFFECTS, when given, receives what each make admitted will do, up to the
 * first that cannot be known unwritten (SPACE_MAKE_ADDS from there on: the
 * write decides it), so that an undo restores exactly what was changed.
 * True, every make adding its atom, for a space of any other kind. */
bool space_admits_firing(Space *s, Atom *const *taken, size_t taken_count,
                         Atom *const *made, size_t made_count,
                         SpaceMake *effects, size_t *refused_out);
/* The atom of map space S holding KEY, an id of its universe, or
 * CETTA_ATOM_ID_NONE; space_map_lookup reads it by an atom, NULL for none. */
AtomId space_map_atom_of_key(Space *s, AtomId key);
/* The one that holds the key of ATOM. */
AtomId space_map_atom_like(Space *s, AtomId atom);
/* The atom of map space S holding KEY and its logical position. */
bool space_map_find(Space *s, AtomId key, AtomId *atom_out, CettaIndex *pos_out);
/* Candidate logical positions in map order, including unifiable open
 * keys. False when the index cannot answer. The caller frees *out. */
bool space_map_candidates(Space *s, Atom *pattern, CettaIndex **out,
                          CettaIndex *count_out);
Atom *space_map_lookup(Space *s, Atom *key);
/* The shape map space S shares with the maps of the same keys: its serial
 * number from 1 and its keys, or 0 while S keeps a table of its own. */
uint32_t space_map_shape_id(Space *s);
uint32_t space_map_shape_arity(Space *s);
/* The map space whose atoms are the atoms SLOTS keeps (space_map.h), in
 * their order: S is made, the atoms made as terms, and SLOTS left empty.
 * This is how a map kept by key is first observed as a space; false when
 * memory runs out (S is made then, SLOTS kept). */
bool space_map_init_from_slots(Space *s, SpaceMapSlots *slots,
                               SpaceMapPolicy policy, bool strict);
/* Whether the set `s` keeps the occurrence `atom`, which has variables, as its
 * alpha key when it admits it: a record no naming of the variables
 * changes. */
bool space_keys_open_occurrence(Space *s, Atom *atom);
AtomId space_get_atom_id_at(const Space *s, uint32_t idx);
CettaCount space_length64(const Space *s);
AtomId space_get_atom_id_at64(const Space *s, CettaIndex idx);
Atom *space_get_at64(const Space *s, CettaIndex idx);
/* The occurrence at IDX as a view built in DST (term_universe_view_atom) when the
 * space keeps it as an id of its universe; otherwise its atom, as
 * space_get_at64 reads it. */
Atom *space_view_at64(const Space *s, CettaIndex idx, Arena *dst);
Atom *space_get_at(const Space *s, uint32_t idx);
/* The copy at the space's own logical position INDEX, of the term ID,
 * copied into DST with the type evidence its partial values carried when it
 * was added (space.c, "Type evidence beside stored terms"); NULL when the
 * copy carries none. */
Atom *space_decorated_copy(const Space *s, CettaIndex index, AtomId id,
                           Arena *dst);
/* Whether a read of S may meet a copy given with type evidence: S, its
 * overlay bases or its dependencies keep some (space.c, "Type evidence
 * beside stored terms"). */
bool space_reads_type_evidence(const Space *s);
/* The decoration of a copy of the term ID that S's own storage holds: when
 * its copies carry one evidence, that one (*UNIFORM true); otherwise the
 * copy of RANK among the copies, in the order they were added.  NULL when
 * the copy carries none. */
Atom *space_decoration_of_term(const Space *s, AtomId id, CettaIndex rank,
                               bool *uniform);
/* Add a copy of the term ATOM_ID as space_add_atom_id does; the copy keeps
 * the type evidence of GIVEN, the atom it stands for as it was given (NULL:
 * none), as an add of GIVEN would. */
void space_add_atom_id_with_evidence(Space *s, AtomId atom_id, Atom *given);
/* Add to DST a copy of the copy of ATOM_ID that SRC holds at its logical
 * position INDEX, keeping that copy's evidence. */
void space_add_atom_id_copy(Space *dst, AtomId atom_id, const Space *src,
                            CettaIndex index);
/* DST, which held nothing, now holds a copy of each copy of SRC's logical
 * view, in its order: each keeps the evidence of the copy it copies.  SRC
 * and DST are no overlays; an overlay's copies are added one at a time with
 * space_add_atom_id_copy. */
void space_decorations_copy_view(Space *dst, const Space *src);
/* The type evidence S keeps beside its copies, taken from it while its
 * copies are let go and held again in another order; restored with
 * space_decorations_restore, which keeps a term's decorations for the
 * copies of it the space holds then. */
struct SpaceDecorations *space_decorations_take(Space *s);
void space_decorations_restore(Space *s, struct SpaceDecorations *taken);
/* The logical positions that may hold a rule or a declaration: the occurrences,
 * which come before the facts kept in relations.  An append-only
 * publication keeps them in place and adds after them, so a reader of the
 * space's rules that reads on from where it stopped counts these, not the
 * length, whose relation facts move as occurrences are appended. */
CettaCount space_rule_occurrences64(const Space *s);
bool space_occurrence_may_be_rule(const Space *s, CettaIndex idx);
bool space_view_occurrence_may_be_rule(const Space *s, CettaIndex index);
Atom *space_peek(const Space *s);
bool space_pop(Space *s, Atom **out);
bool space_truncate64(Space *s, CettaCount new_len);
bool space_length_u32_checked(const Space *s, uint32_t *out_len);
static inline uint64_t space_revision(const Space *s) {
    return s ? atomic_load_explicit(&s->revision, memory_order_relaxed) : 0u;
}
/* S counts its versions on from REVISION at least, one of another space which it stands
 * for or whose changes it takes over: no number is then a version of two contents. */
static inline void space_revision_at_least(Space *s, uint64_t revision) {
    if (space_revision(s) < revision)
        atomic_store_explicit(&s->revision, revision, memory_order_relaxed);
}
static inline uint64_t space_own_prefix_epoch(const Space *s) {
    return s ? atomic_load_explicit(&s->own_prefix_epoch, memory_order_relaxed)
             : 0u;
}
static inline uint64_t space_prefix_epoch(const Space *s) {
    return s ? atomic_load_explicit(&s->prefix_epoch, memory_order_relaxed)
             : 0u;
}
/* The process clock prefix epochs are issued from, in increasing order: the
 * epoch the next prefix rewrite (every removal), new space or dependency
 * change will be given.  Appends issue none.  A space whose prefix epoch is
 * below a value read earlier from this clock has lost no atom since. */
uint64_t space_prefix_epoch_clock(void);
/* The identity the next new space takes: every space made since a value read
 * earlier from this clock has at least that one. */
uint64_t space_instance_id_clock(void);
static inline uint64_t space_module_dependency_epoch(const Space *s) {
    return s ? atomic_load_explicit(&s->module_dependency_epoch,
                                    memory_order_relaxed)
             : 0u;
}
static inline uint64_t space_equation_revision(const Space *s) {
    return s ? atomic_load_explicit(&s->equation_revision,
                                    memory_order_relaxed)
             : 0u;
}
static inline uint64_t space_declaration_revision(const Space *s) {
    return s ? atomic_load_explicit(&s->declaration_revision,
                                    memory_order_relaxed)
             : 0u;
}
static inline uint64_t space_theory_revision(const Space *s) {
    return s ? atomic_load_explicit(&s->theory_revision,
                                    memory_order_relaxed)
             : 0u;
}
static inline uint64_t space_equational_revision(const Space *s) {
    return s ? atomic_load_explicit(&s->equational_revision,
                                    memory_order_relaxed)
             : 0u;
}
/* Spaces made from now on have this identity or a later one. */
uint64_t space_next_instance_id(void);
static inline uint64_t space_instance_id(const Space *s) {
    return s ? atomic_load_explicit(&s->instance_id, memory_order_relaxed) : 0u;
}
static inline bool space_has_user_theory(const Space *s) {
    return s && atomic_load_explicit(&s->has_user_theory,
                                     memory_order_relaxed) != 0u;
}

/* A process-global monotonic counter bumped on every space revision bump.
 * It is a sound over-approximation of "no consulted space changed": if this
 * value is unchanged between two points, no space was mutated in between, so
 * a fortiori every space a computation consulted is unchanged.  Ground-call
 * memoization uses it as a conservative whole-episode invalidation key; it is
 * read only by opt-in memoization and changes no existing behaviour. */
/* Compiled entry checks read this clock on every invocation. Keep the
 * accessor inline; atomic publication remains centralized in space.c. */
extern _Atomic uint64_t cetta_space_global_mutation_epoch;
static inline uint64_t space_global_mutation_epoch(void) {
    return atomic_load_explicit(&cetta_space_global_mutation_epoch,
                                memory_order_acquire);
}
/* Count the advances made here. Across one synchronous observation the
 * difference between global and local advances counts intervening writes
 * by other threads. Neither counter alone licenses reusing a result. */
uint64_t space_thread_mutation_count(void);
/* Publish a data write, including a cell or named state assignment.
 * Tables that track data see it. No declaration or program changed. */
void space_global_data_epoch_advance(void);
/* A change of meaning outside every Space (a module imported, an engine name
 * registered) advances the clock as a mutation does, and the program clock
 * below, so that a reader keyed on either sees the change. */
void space_global_mutation_epoch_advance(void);
/* The space's equations, declarations or aliases changed, or it joined a
 * program: what programs derive from it is settled when the calling thread's
 * step ends (cetta_step_note_change). */
void space_note_definitions_changed(Space *s);
/* A clock of programs: it advances when any Space's equations or declarations
 * change, when a Space gains a dependency, when a Space that held a program
 * ends, and with every change of meaning outside the spaces (imports, module
 * bits, the engine's registries, a program's spaces), but not for data.  A
 * reader of the program, not of data, keys on it; test-program-clock-law
 * checks the law for every route. */
extern _Atomic uint64_t cetta_space_global_program_epoch;
static inline uint64_t space_global_program_epoch(void) {
    return atomic_load_explicit(&cetta_space_global_program_epoch,
                                memory_order_acquire);
}
/* The clock of what programs say.  It advances with the program clock, but
 * not where every program says what it said before: an equation only moved or
 * was derived from the others, a private copy of a space was made or ended, a
 * space joined a program's list or left it.  What a function has answered
 * stands while this clock does (petta_machine_table_memory). */
extern _Atomic uint64_t cetta_space_global_theory_epoch;
static inline uint64_t space_global_theory_epoch(void) {
    return atomic_load_explicit(&cetta_space_global_theory_epoch,
                                memory_order_acquire);
}
/* A space joined a program's list of spaces, or left it: the clocks above
 * advance, but for that of what programs say. */
void space_global_membership_epoch_advance(void);
/* Between the two, what the calling thread writes leaves what the equations
 * and declarations of every space say as it was: equations derived from the
 * others come or go, or a copy no program reads yet is filled. */
void space_theory_keep_begin(void);
void space_theory_keep_end(void);
static inline void space_theory_keep_leave(const bool *kept) {
    (void)kept;
    space_theory_keep_end();
}
#define CETTA_SCOPED_THEORY_KEPT(name)                                       \
    __attribute__((cleanup(space_theory_keep_leave), unused))               \
    const bool name = (space_theory_keep_begin(), true)

/* An in-process read token for one live Space revision.  The token carries a
   process-local lifetime identity as well as the address and revision, so a
   freed-and-reinitialized Space at the same address cannot revive it.  This is
   deliberately not a persistent or serializable identity. */
typedef struct {
    const Space *space;
    uint64_t instance_id;
    uint64_t revision;
    /* Captured at issue.  Data-only appends leave this unchanged; a prefix
     * rewrite issues a new epoch.  Occurrence resolve and equation cursors
     * consult this rather than `revision` so an in-flight pin survives
     * appends without copying the bag. */
    uint64_t prefix_epoch;
    /* A frozen base prefix and live module handles have different
       validity conditions. Only the full read notices module appends. */
    uint64_t base_prefix_epoch;
    uint64_t base_dependency_epoch;
} SpaceReadToken;

/* The caller holds both actual target headers and has authenticated their
 * completed world-copy relation. Historical wrong-instance and unrelated
 * keys stay rigid, including initialized buckets in inactive shards. */
bool space_execution_analysis_cache_transport_target(SpaceExecutionAnalysisCache *,
    SpaceReadToken source, SpaceReadToken destination, size_t inspection_limit);
bool space_execution_analysis_cache_compare_targets(const SpaceExecutionAnalysisCache *,
    const SpaceExecutionAnalysisCache *, SpaceReadToken left_target,
    SpaceReadToken right_target, const CettaCheckpointCompare *);

typedef struct {
    const _Atomic uint64_t *stamp;
    uint64_t expected;
    SpaceOwner lifetime;
} SpaceReadWatch;

/* Original authorities for one logical Space view. Declared lifetime owners
 * are retained; the caller retains legacy Spaces and their universes. A
 * non-overlay view has no allocation. Watches are immutable after capture;
 * checking them does not permit unlocked access to mutable storage. Cloning preserves the issued tokens,
 * including stale ones, rather than capturing a later revision. Capture and
 * clone require an empty output; release that output exactly once. */
typedef struct {
    SpaceReadToken root;
    SpaceReadToken *bases;
    size_t base_count;
    SpaceReadWatch root_watch;
    SpaceReadWatch *base_watches;
} SpaceReadView;

bool space_read_view_capture(const Space *space, SpaceReadView *out);
bool space_read_view_clone(const SpaceReadView *source, SpaceReadView *out);
bool space_read_view_is_current(const SpaceReadView *view);
bool space_read_view_has_native_occurrences(const SpaceReadView *view);
/* Native occurrence pins, or one standalone backend with the explicit
 * incremental occurrence interface. This does not grant native index access. */
bool space_read_view_has_incremental_occurrences(const SpaceReadView *view);
bool space_read_view_uses_occurrence_source(const SpaceReadView *view);
bool space_read_view_visit(const SpaceReadView *view,
    bool (*visitor)(SpaceReadToken read, void *context), void *context);
void space_read_view_release(SpaceReadView *view);
void space_read_view_storage_census(const SpaceReadView *view,
                                   CettaStorageCensus *census);

/* Lifetime-qualified identity of the ordered equation-occurrence projection.
   This token deliberately ignores data-only Space mutations. */
typedef struct {
    const Space *space;
    uint64_t instance_id;
    uint64_t equation_revision;
    /* Overlays read a live base whose mutations do not advance the overlay's
       own revision.  Ordinary spaces leave this dependency empty; an overlay
       records the newest state stamp in its actual base chain. */
    const Space *projection_dependency;
    uint64_t projection_dependency_epoch;
} SpaceEquationToken;

/* The dependency epoch of an overlay's base chain. */
uint64_t space_overlay_dependency_epoch(const Space *s);
SpaceReadToken space_read_token(const Space *s);
bool space_read_token_is_current(SpaceReadToken token);
/* The same comparison for a reader that has asked for what the token stands
 * for: definitions, or the patterns of an open cursor. */
bool space_read_token_unmoved(SpaceReadToken token, const Space *live_space);
/* Instance live and prefix not rewritten.  Data-only appends that bump
 * `revision` remain intact. */
bool space_read_token_prefix_intact(SpaceReadToken token);
/* Validate a token against a Space whose lifetime is independently known to
 * be active.  Unlike the one-argument form, this never dereferences the raw
 * pointer retained by a stale token. */
bool space_read_token_matches_live_space(SpaceReadToken token,
                                         const Space *live_space);

#include "space_theory.h"

typedef struct {
    SpaceReadToken read;
    CettaIndex logical_index; /* captured ordering/occurrence key */
    AtomId equation_id;
    bool has_equation_id;
} SpaceEquationOccurrenceId;

typedef struct {
    SpaceEquationOccurrenceId id;
    Atom *equation;
    Atom *lhs;
    Atom *rhs;
} SpaceEquationOccurrence;

/* Both Spaces remain owned and exclusively accessed through publication.
 * Preparation detaches retained readers before any public write. Publication
 * exchanges storage without allocation, destruction or callbacks; the private
 * replacement then owns the old storage for retirement. This profile requires
 * same-universe native data bags without module links. */
typedef struct {
    SpaceReadToken destination, replacement;
    bool prepared;
} SpaceNativeBagPublication;
/* A private storage image, without logical authority subscribers. Its fresh
 * header must never escape the preparing operation or be used for checking
 * judgments. Dispose it with the paired function, before its universe dies. */
Space *space_native_bag_publication_clone(Space *source,
    const CettaIndex *excluded_positions, size_t excluded_count);
void space_native_bag_publication_dispose(Space *image);
bool space_native_bag_publication_prepare(Space *destination, Space *replacement,
    SpaceNativeBagPublication *out);
bool space_native_bag_publication_publish(SpaceNativeBagPublication *publication);
/* Upper bound on counted releases when this admitted bag is retired. It
 * reads row and relation headers, without decoding or scanning the rows. */
bool space_native_bag_retirement_releases(const Space *space, size_t *count);

/* Prepared append into the same native data-bag profile. Output IDs have
 * an independent counted root until publication transfers their holds to
 * the destination. Reserve runs after every output has been interned; it
 * allocates growth before any region in a compound commit is published.
 * Publication validates both the logical token and the reserved physical
 * layout: representation-only compaction does not advance that token.
 * Cached indexes are invalidated, so subsequent query work is separate. */
typedef struct SpaceNativeBagAppend SpaceNativeBagAppend;
bool space_native_bag_append_admitted(const Space *destination);
SpaceNativeBagAppend *space_native_bag_append_prepare(Space *destination,
    Arena *fallback, Atom *const *atoms, size_t count);
bool space_native_bag_append_reserve(SpaceNativeBagAppend *append);
bool space_native_bag_append_publish(SpaceNativeBagAppend *append);
void space_native_bag_append_free(SpaceNativeBagAppend *append);
/* Publish prepared native bag, set, stack or queue replacements as one serialized
 * host transaction. Every token and storage precondition is checked before
 * any transfer. The transfer allocates nothing; each private Space receives
 * the old storage and remains independently disposable. Readers and writers
 * of participating Spaces must share the caller's serialization boundary. */
bool space_publish_native_replacements(Space *const *destinations,
    Space *const *prepared, const SpaceReadToken *versions, size_t count);
SpaceEquationToken space_equation_token(const Space *s);
bool space_equation_token_is_current(SpaceEquationToken token);
bool space_equation_token_matches_live_space(
    SpaceEquationToken token, const Space *live_space);
bool space_equation_occurrence_resolve(SpaceEquationOccurrenceId id,
                                       SpaceEquationOccurrence *out);
bool space_rule_occurrence_resolve(SpaceEquationOccurrenceId id,
    unsigned admitted_forms, SpaceEquationOccurrence *out);

/* Borrow possible ordinary rules for a closed call from a native
 * discrimination index. True returns all candidates in source order,
 * including duplicate occurrences. Zero means no candidate. On false,
 * ignore the output array and use ordinary selection. In particular,
 * exceeding capacity never returns a truncated answer.
 *
 * A closed pattern has passed exact equality. An open one still needs
 * the ordinary matcher, including its repeated-variable and scope checks.
 * Callers hold the space observation and decide demand, effects and type. */
bool space_rule_few_candidates(Space *s, Atom *call, unsigned admitted_forms,
    CettaRuleDescriptor *selected, size_t capacity, size_t *count);
/* The single-candidate inquiry leaves its output untouched on false. */
bool space_rule_single_candidate(Space *s, Atom *call, unsigned admitted_forms,
    CettaRuleDescriptor *selected);

/*
 * Revision-pinned, declaration-order cursor over equations whose left-hand
 * side may match a known call head.  Native spaces merge the exact-head and
 * wildcard index streams by logical occurrence index, preserving duplicate
 * equations and source order without scanning unrelated heads.  Overlay spaces
 * use the complete logical view as the correctness fallback.
 */
typedef struct SpaceEquationCursor {
    SpaceReadToken read;
    SymbolId head;
    /* The member being read: the space itself, then each dependency's own
       equations in import order (dependency counts the members entered
       after the space).  An item's occurrence names its member. */
    SpaceReadToken member;
    uint32_t dependency;
    bool own_only;
    CettaIndex ceiling;
    CettaIndex exact_position;
    CettaIndex wildcard_position;
    uint32_t directional_position;
    uint32_t directional_wildcard_position;
    CettaIndex overlay_position;
    bool overlay;
    bool incomplete;
    bool include_graded;
    /* With imported atoms (Space.imported_len), the member's own equations
       are visited in phase 0 and the imported ones in phase 1. */
    CettaIndex imported;
    uint8_t phase;
    unsigned admitted_forms;
} SpaceEquationCursor;

typedef enum {
    SPACE_EQUATION_CURSOR_END = 0,
    SPACE_EQUATION_CURSOR_ITEM,
    SPACE_EQUATION_CURSOR_INVALIDATED,
} SpaceEquationCursorStep;

/* Experimental authored syntax is a view: stored rows and ordinary equation
 * dispatch are unchanged. A non-NULL grade belongs to the same variable scope
 * as lhs/rhs. Lowering returns one canonical equation for joint freshening. */
bool space_equation_view(Atom *row, bool include_graded,
                         Atom **lhs, Atom **rhs, Atom **grade);
/* Whether the stored row ID is an equation with a grade, read from its record. */
bool space_graded_equation_id(const TermUniverse *universe, AtomId id);
Atom *space_equation_execution_view(Arena *arena, Atom *row);
Atom *space_match_where_grade(const Atom *call);
Atom *space_grade_admission_predicate(const Atom *descriptor);
Atom *space_match_execution_view(Arena *arena, Atom *call);
bool space_has_graded_equations(Space *space);
bool space_equation_head_arity_bounds_view(Space *space, SymbolId head,
    CettaExprLen *minimum, CettaExprLen *maximum, bool *has_exact,
    CettaExprLen query_arity);
bool space_equations_may_match_known_head_view(Space *space, SymbolId head);
bool space_equation_occurrence_resolve_view(SpaceEquationOccurrenceId id,
    bool include_graded, SpaceEquationOccurrence *out);
/* SYMBOL_ID_NONE selects every physical equation in the captured prefix;
 * the full-term matcher decides applicability of a computed/compound head. */
bool space_equation_cursor_init_view(Space *space, SymbolId head,
    bool include_graded, SpaceEquationCursor *cursor);
bool space_equation_cursor_init(Space *s, SymbolId head,
                                SpaceEquationCursor *cursor);
/* Admitted forms share the same revision-qualified occurrence order. */
bool space_rule_cursor_init(Space *s, SymbolId head, unsigned admitted_forms,
                            SpaceEquationCursor *cursor);
/* Both dimensions are fixed by the program owner; ordinary wrappers above
 * keep their existing policy. The same view resolves the yielded occurrence. */
bool space_rule_cursor_init_view(Space *s, SymbolId head, unsigned admitted_forms,
    bool include_graded, SpaceEquationCursor *cursor);
bool space_rule_occurrence_resolve_view(SpaceEquationOccurrenceId id,
    unsigned admitted_forms, bool include_graded, SpaceEquationOccurrence *out);
SpaceEquationCursorStep space_equation_cursor_next(
    SpaceEquationCursor *cursor, SpaceEquationOccurrenceId *out);
/* Lend a selected equation and its operands in the cursor's captured rule
 * syntax, in one shared read transition. An invalidated read gives no rule. */
SpaceEquationCursorStep space_rule_cursor_read(
    SpaceEquationCursor *cursor, SpaceEquationOccurrence *out);

/*
 * Revision-qualified zipper over matching discrimination-trie leaves.
 * Pin a read token, prefix epoch, and occurrence ceiling at init; `next`
 * yields logical indices without copying the bag: in slot order for a stack
 * or a queue, in the standard order of terms for a priority space, in the
 * index's own order for any other, since a space answers a bag.
 * It walks the Space's occurrences, skipping those removed by marks when it was
 * pinned, so opening one never contracts the Space.
 * An ordered space's trie nodes are merged lazily in slot order. The frontier retains
 * one position per node, independently of the candidate bag's length.
 * Appends at or after the ceiling are invisible. A removal while the pin
 * is live leaves the cursor draining the occurrences it captured, while the Space
 * itself shows only the survivors; any other prefix rewrite invalidates the
 * pin.  Read a yielded index through space_occurrence_cursor_atom.  Release
 * exactly once.  Each cursor is confined to its reader.  Operations on its
 * shared occurrence view use the shared transition domain in concurrent
 * evaluation scopes, including clone and release outside a caller guard.
 */
typedef struct {
    SpaceReadToken read;
    uint64_t prefix_epoch;
    CettaIndex ceiling;
    Space *space;
    SpacePinnedOccurrences *occurrences;
    DiscNode **nodes;
    CettaIndex *leaf_pos;
    uint32_t node_len;
    /* Whether the cursor reads occurrences in slot order: a stack's or a queue's do,
     * merging their trie nodes; any other reads its nodes one after another,
     * and node_next is the node it is on. */
    bool slot_order;
    /* A stack's reads run from its newest occurrence down: the scan, the flat
     * candidates and the merge of trie nodes go backwards, and a node's
     * leaf_pos counts the leaves left to read below (space_reads_newest_first). */
    bool descending;
    uint32_t node_next;
    /* Cached (occurrence, node) keys packed into one index when the captured
     * ranges permit it. Inactive heap slots also hold tied-head advances. */
    CettaIndex *heap;
    uint32_t heap_len;
    uint32_t heap_node_bits;
    /* A head over variables reads its head's occurrences in order (head_index). */
    bool head_mode;
    CettaSpaceHeadCursor head;
    CettaSpaceHeadCursor head_start;
    /* A cold selector can supply a compact declaration-ordered candidate list. */
    CettaIndex *flat;
    CettaIndex flat_capacity;
    CettaIndex flat_len;
    CettaIndex flat_next;
    bool flat_mode;
    bool full_scan;
    CettaIndex full_next;
    /* A priority space read through its order index: the occurrences from the least
     * on, order_last the occurrence yielded last. */
    bool order_scan;
    bool order_started;
    bool order_rent;
    bool order_offer_trie;
    uint32_t order_last;
    /* On a frozen view the cursor keeps its place in two things read
     * together: the Space's order, where order_live is the next occurrence it may
     * read once known; and the occurrences marked since the view froze, of which
     * it has taken in the first order_gone_seen and holds, as a heap in the
     * order, those it has yet to read. */
    bool order_live_known;
    uint32_t order_live;
    CettaIndex order_gone_seen;
    uint32_t *order_gone;
    uint32_t order_gone_len, order_gone_cap;
    /* Rent or buy (space_order_price): the occurrences the walk has passed, and
     * the occurrences an index would hand the read in place of the rest of the
     * walk (the occurrences of an order are numbered in 32 bits), while the read
     * holds that index's offer: the trie's nodes a ground pattern descends
     * to, ending in none (order_offer_trie), or a position index's demand.
     * order_rent: the walk is rent toward an index that serves no read
     * yet. */
    uint32_t order_walked;
    uint32_t order_price;
    union {
        void *any;
        DiscNode **trie;
        CettaSpacePathDemand *demand;
    } order_offer;
    /* A pattern read as the ranges of the order whose occurrences may match it,
     * one after another (space_priority_front_search): pairs of a range's
     * first occurrence and the occurrence it ends before, found when the cursor opened;
     * the range being read, and whether its first occurrence has been.
     * order_purge: occurrences a frozen cursor held to read later that stand
     * before the range now begun are dropped. */
    uint32_t *order_ranges;
    uint32_t order_range_len, order_range_at;
    bool order_range_open;
    bool order_purge;
    /* Whether the cursor reads the match trie's leaves, which a removal
     * takes occurrences out of: its view is then copied at a removal, where a view
     * of occurrences (and of the head index, which keeps a removed occurrence until the
     * occurrences are contracted) is left on them. */
    bool index_reader;
    bool pinned;
    /* init_scan may borrow a live native overlay's logical view instead of
     * a detached occurrence pin. Every access checks all original sources. */
    bool logical_scan;
    SpaceReadView logical_reads;
    /* The row of the logical index `next` yielded last, which the atom read
     * that follows it takes without searching the marks. */
    bool has_last;
    CettaIndex last_logical;
    CettaIndex last_occurrence;
    const SpaceSourceCursorOps *source_ops;
    void *source_state;
    SpaceOccurrenceCursorStep source_failure;
    /* The facts the space's relation for the pattern kept when the cursor
     * began, lent after the occurrences, at logical indexes from the ceiling on;
     * shared by clones.  kept_turn: the occurrences are done, and kept_last is the
     * fact lent last. */
    struct SpaceKeptOccurrences *kept;
    size_t kept_next;
    size_t kept_last;
    bool kept_turn;
    /* A space with dependencies is read as match composes it: its own occurrences,
     * then each dependency's own occurrences (those past its imported prefix), in
     * import order.  Each dependency is pinned when the cursor opens, as the
     * space is.  A dependency's occurrences are named past every index the space's
     * own occurrences and relations can take, and past the dependencies before, so
     * each cursor over one state of the store names an occurrence alike, whatever
     * its pattern.  NULL without dependencies. */
    struct SpaceOccurrenceComposition *composition;
    /* A layer is read as what lies beneath it, less what the layer has taken away,
     * and then as its own occurrences, by the positions that its view gives them.
     * What lies beneath has a cursor of its own, opened and pinned with this one.
     * NULL in a space that is no layer. */
    struct SpaceOccurrencesBeneath *beneath;
} SpaceOccurrenceCursor;

/* The copy CURSOR lent at INDEX, of the term ID, copied into DST with the
 * evidence it was given, read where it is held (a dependency's copy in that
 * dependency); NULL when it carries none. */
Atom *space_occurrence_cursor_decorated_copy(
    const SpaceOccurrenceCursor *cursor, CettaIndex index, AtomId id,
    Arena *dst);

/* Sufficient certificate for consuming matching physical slots in ascending
 * order. A backend or flat frontier without this certificate is read normally. */
static inline bool space_occurrence_cursor_in_slot_order(const SpaceOccurrenceCursor *c) {
    return !c->source_ops && !c->kept &&
           (c->full_scan || c->head_mode || (c->slot_order && !c->flat_mode));
}
void space_occurrence_cursor_init_empty(SpaceOccurrenceCursor *cursor);
bool space_occurrence_cursor_init(Space *s, Atom *pattern,
                                  SpaceOccurrenceCursor *cursor);
/* Capture the same physical view without building a candidate array or trie.
 * Each next operation visits one declaration-order occurrence. For overlays
 * with native bases, use the canonical logical order and masking under the
 * captured read chain. Any source change invalidates that live scan; it does
 * not inherit the native pin's drain-after-removal law. The caller retains
 * all Spaces and their universes. General indexed init remains pin-only. */
bool space_occurrence_cursor_init_scan(Space *s, SpaceOccurrenceCursor *cursor);
/* As space_occurrence_cursor_init, but the occurrences of the space and of each
 * dependency are read in slot order (an ordered kind's in its kind's order),
 * whatever index selects them, and every occurrence lent is an occurrence: the
 * relation the pattern names gives its facts back to the occurrences first. */
bool space_occurrence_cursor_init_in_slot_order(Space *s, Atom *pattern,
                                               SpaceOccurrenceCursor *cursor);
/* The occurrences as they have come in, the one that has been there longest
 * first.  A source answers in an order of its own, and a set in none. */
bool space_occurrence_cursor_init_in_arrival_order(Space *s, Atom *pattern,
                                                   SpaceOccurrenceCursor *cursor);
/* From here on the copies of each atom that PATTERN may match stand in S in the order in
 * which they came, for whoever takes the first by its place.  Before a removal from a
 * layer: so do those that lie beneath it. */
void space_oldest_first(Space *s, const Atom *pattern);
/* An occurrence bag observed last-in first-out for this read only. */
bool space_occurrence_cursor_init_newest(Space *s, Atom *pattern,
                                         SpaceOccurrenceCursor *cursor);
/* A cursor over the occurrences of S at the logical POSITIONS, ascending,
 * which it takes (and frees): read in the order and with the pin a cursor
 * of every occurrence reads them (a stack's newest first), an occurrence removed since
 * still read.  Only for a space read as its occurrences alone (no overlay and no
 * dependency) and no priority space, whose order is its index's; false
 * otherwise, and when the occurrences could not be pinned. */
bool space_occurrence_cursor_init_positions(Space *s, CettaIndex *positions,
                                            CettaCount count,
                                            SpaceOccurrenceCursor *cursor);
/* Read-only snapshot of the live raw AtomIds of a plain native small space
 * (<= MATCH_TRIE_THRESHOLD slots, no overlay/dependencies/priority/dense/proof
 * image/type evidence). Acquires no pin and decodes no persistent Atoms; callers
 * that push a backtracking frame spanning potential mutations pin the snapshot
 * via space_small_stored_pin_acquire / space_small_stored_pin_release. */
typedef struct {
    const TermUniverse *universe;
    SpaceReadToken read;
    bool newest_first;
    uint32_t count;
    AtomId ids[MATCH_TRIE_THRESHOLD];
} SpaceSmallStoredView;

bool space_small_stored_snapshot(Space *s, bool newest_first,
                                 SpaceSmallStoredView *out);
struct SpacePinnedOccurrences *space_small_stored_pin_acquire(
    Space *s, SpaceReadToken expected);
void space_small_stored_pin_release(struct SpacePinnedOccurrences *pin);
/* The index the cursor gives the first own occurrence of the space's first
 * dependency: every index below it names an occurrence or a kept fact of the space
 * itself.  UINT64_MAX for a space without dependencies. */
CettaIndex space_occurrence_cursor_dependency_base(
    const SpaceOccurrenceCursor *cursor);
/* How a scan of a space's occurrences for a pattern opened (space_match_scan_open):
 * ready, declined (the space cannot be read by a scan), or failed (no
 * room for the pattern as the index reads it). */
typedef enum {
    SPACE_MATCH_CURSOR_READY,
    SPACE_MATCH_CURSOR_DECLINED,
    SPACE_MATCH_CURSOR_FAILED,
} SpaceMatchCursorStatus;

/* New attempt over the same pin and discrimination frontier: copy the
 * borrowed trie nodes, reset the leaf cursor, and take one pin. */
bool space_occurrence_cursor_clone_unstarted(
    const SpaceOccurrenceCursor *src, SpaceOccurrenceCursor *dst);
/* Clone the exact logical-update position of a live cursor.  The clone owns
 * an independent pin and traversal arrays while observing the same captured
 * occurrences, ceiling, and next occurrence as the source. */
bool space_occurrence_cursor_clone(
    const SpaceOccurrenceCursor *src, SpaceOccurrenceCursor *dst);
bool space_occurrence_cursor_select(const SpaceOccurrenceCursor *captured,
    Atom *pattern, SpaceOccurrenceCursor *out);
/* Select and lend the next captured row in one shared read transition.
 * An optional payload stays borrowed from the pinned view; the optional
 * index has view-local coordinates. No matching is performed. */
SpaceOccurrenceCursorStep space_occurrence_cursor_next(
    SpaceOccurrenceCursor *cursor, CettaIndex *logical_index_out, Atom **atom_out);
/* As space_occurrence_cursor_next, lending the occurrence as its id in the
 * cursor's universe (space_occurrence_cursor_universe): nothing is decoded.
 * The id names an occurrence the pin keeps until the cursor is released. */
SpaceOccurrenceCursorStep space_occurrence_cursor_next_id(
    SpaceOccurrenceCursor *cursor, CettaIndex *logical_index_out,
    AtomId *id_out);
/* As space_occurrence_cursor_next_id, but a fact the space keeps in a
 * relation of deep facts comes without a record: as its index among the
 * cursor's kept facts in *KEPT_OUT (SIZE_MAX for any other occurrence, which comes
 * as its id in *ID_OUT). */
SpaceOccurrenceCursorStep space_occurrence_cursor_next_kept(
    SpaceOccurrenceCursor *cursor, CettaIndex *logical_index_out,
    AtomId *id_out, size_t *kept_out);
/* The spine and holes of the kept fact KEPT a cursor yielded: the holes
 * and the spine stay valid until the last reader of the view closes. */
void space_occurrence_cursor_kept_fact(const SpaceOccurrenceCursor *cursor,
                                       size_t kept,
                                       const CettaSkeleton **skeleton_out,
                                       const AtomId **holes_out);
/* The record of the kept fact KEPT, made when it is first lent. */
AtomId space_occurrence_cursor_lend_kept(SpaceOccurrenceCursor *cursor,
                                         size_t kept);
/* The universe naming the occurrences a cursor lends by id. */
TermUniverse *space_occurrence_cursor_universe(
    const SpaceOccurrenceCursor *cursor);
/* Whether CURSOR lends facts its space's relation kept for its pattern.  A
 * kept fact's index counts it among the facts that pattern selects, so
 * another cursor of the same space may give it another index, or give
 * another fact the same one: a reader that names occurrences by index across
 * cursors cannot read such a cursor. */
bool space_occurrence_cursor_lends_kept(const SpaceOccurrenceCursor *cursor);
/* Identity of the most recently delivered occurrence. Zero when no
 * number is available. The read token separately guards publication. */
uint64_t space_occurrence_cursor_number(const SpaceOccurrenceCursor *cursor);
/* The same publication number at a native logical position. A rule
 * compiler copies this while it holds the source read. Zero means
 * that this view cannot identify the occurrence across rebuilds. */
uint64_t space_occurrence_number_at64(const Space *space, CettaIndex index);
/* At most how many atoms CURSOR lends from its start, counted without reading
 * them; UINT64_MAX where its index does not know (an order, a head's atoms). */
CettaCount space_occurrence_cursor_offer(const SpaceOccurrenceCursor *cursor);
/* The atom at an index the cursor yielded, from the occurrences it captured. */
Atom *space_occurrence_cursor_atom(const SpaceOccurrenceCursor *cursor,
                                   CettaIndex index);
/* Native rows remain borrowed from their pin. A backend source's lent row is
 * copied into the receiving arena so later source advancement or release
 * cannot invalidate an answer, matcher or binding which retains the value. */
Atom *space_occurrence_cursor_receive_atom(const SpaceOccurrenceCursor *cursor,
    CettaIndex index, Arena *arena);
Atom *space_occurrence_cursor_identity(const SpaceOccurrenceCursor *cursor,
    CettaIndex index, Arena *arena);
/* Cursor-owned traversal arrays, plus the detached row/mark storage when
 * INCLUDE_VIEW is true.  Sharing owners pass INCLUDE_VIEW for exactly one
 * cursor on each view.  Live store occurrences, shared trie/head indexes and dense
 * kept-fact storage are not charged to the cursor by this account. */
size_t space_occurrence_cursor_accounted_bytes(
    const SpaceOccurrenceCursor *cursor, bool include_view);
void space_occurrence_cursor_release(SpaceOccurrenceCursor *cursor);
void space_occurrence_cursor_storage_census(const SpaceOccurrenceCursor *cursor,
                                           CettaStorageCensus *census);

/* A captured occurrence view may select its declared heads later. The
 * shared index is pinned with the occurrences; appends, deletions and rewrites do
 * not turn the later selection into a query of the live Space. */
struct SpaceHeadSnapshot {
    SpaceOccurrenceCursor cursor;
    CettaSpaceHeadIndex *heads;
};
bool space_head_snapshot_init(Space *space, SpaceHeadSnapshot *snapshot);
bool space_head_snapshot_select(const SpaceHeadSnapshot *snapshot,
    const SymbolId *heads, size_t count, SpaceOccurrenceCursor *cursor);
bool space_head_snapshot_select_from(const SpaceHeadSnapshot *snapshot,
    const SymbolId *heads, size_t count, CettaIndex first, SpaceOccurrenceCursor *cursor);
/* Open a scan of the captured candidates for a fixed application head and
 * length, including the head. Lend slots at or past FIRST from the head postings. */
bool space_head_snapshot_scan(const SpaceHeadSnapshot *snapshot, SymbolId head,
    CettaExprLen length, CettaIndex first, SpaceOccurrenceCursor *cursor);
/* True when a bounded scan of the live postings can read exactly the
 * captured prefix. The snapshot supplies the upper occurrence coordinate. */
bool space_head_snapshot_prefix_intact(const SpaceHeadSnapshot *snapshot);
void space_head_snapshot_release(SpaceHeadSnapshot *snapshot);

/* ── Entry reads ─────────────────────────────────────────────────────────
 * A reader that begins now and reads later, as the later patterns of a
 * conjunctive match do, reads the space as it stood when it began, whatever
 * the program adds or removes meanwhile.  While one is open the space
 * journals the atoms it adds and removes, and nothing while none is.  A
 * reader of a space written since it began reads the space as it is, less
 * the atoms added since and with the atoms removed since: nothing is
 * copied.  The writes include the visible contribution of each imported
 * module and, for a module's own view, the storage it shows.
 *
 * The point a reader began at is data (space_entry_point) that an evaluator
 * carries from one pattern to the next, as it carries bindings.  A hold
 * keeps the journal, and with it the space, while something that may read
 * at the point lives; between holds the journal lasts until the space's
 * next write, so a pattern begun at once after its predecessor let go
 * (space_entry_reacquire) still reads at the point. */
typedef struct {
    /* The space the reader holds; NULL while none is held. */
    Space *space;
    /* The journal's count of writes when the reader began.  Each journal
     * counts in serials of its own, so the serial names the journal too: a
     * space makes a journal afresh once its last one went with a write. */
    uint64_t serial;
} SpaceEntry;

/* Begin reading S as it stands now, and hold it.  False, with nothing
 * begun, when out of memory. */
bool space_entry_open(Space *s, SpaceEntry *entry);
/* An opaque count of edits cannot update a held occurrence view. */
bool space_entry_needs_occurrences(const Space *space);
/* Begin reading S as it stands now without holding it: a reader that
 * reads at the point holds it again (space_entry_reacquire) before the
 * space's next write. */
bool space_entry_begin(Space *s, SpaceEntry *entry);
/* As space_entry_begin and space_entry_open, for a reader that names every
 * pattern it will read at the point (space_entry_watch), at once and before
 * any write: the space then journals only the writes of atoms some named
 * pattern's head may meet, so writes no pattern can meet cost nothing.  A
 * point begun otherwise reads every atom, and so does any pattern that may
 * begin with any head (SYMBOL_ID_NONE for space_entry_watch_head). */
bool space_entry_begin_watching(Space *s, SpaceEntry *entry);
bool space_entry_open_watching(Space *s, SpaceEntry *entry);
void space_entry_watch(Space *s, const Atom *pattern);
void space_entry_watch_head(Space *s, SymbolId head);
/* Hold the point ENTRY began at again, for a read of S, the space its
 * pattern names: false, counted as lost, when S is not the space it began
 * on or its journal no longer keeps every write since.  In a copy of that space
 * that a step has made since, the point is where the copy begins. */
bool space_entry_reacquire(Space *s, SpaceEntry *entry);
/* Let go of a hold of the space S (an entry's `space`), which holds one
 * more of the same while a copy of a continuation does. */
void space_entry_hold_again(Space *s);
void space_entry_release(Space *s);
void space_entry_close(SpaceEntry *entry);
/* The same where the space ends, which nobody else has any more. */
void space_entry_end(SpaceEntry *entry);
/* ENTRY's point as data, its serial as a number, and back; the point read
 * back holds nothing. */
Atom *space_entry_point(Arena *arena, const SpaceEntry *entry);
bool space_entry_from_point(const Atom *point, SpaceEntry *entry);
/* How often this thread has advanced the number of what all programs say
 * (space_global_theory_epoch). */
extern _Thread_local uint64_t space_theory_changes;
/* How many questions of the thread are to hear, through eval_note_space_change, of
 * each atom that the thread itself brings to a space or takes from it; and whether
 * a file that it loads is to hear what changes where it is loaded (library.c). */
#define SPACE_CHANGES_TOLD_TO_FILE (UINT32_C(1) << 31u)
extern _Thread_local uint32_t space_changes_told;
/* What they hear. */
typedef struct SpaceChange {
    AtomId id;          /* CETTA_ATOM_ID_NONE: no atom says how the space has changed */
    int64_t delta;      /* so many copies have come, or, below zero, have left */
    uint64_t serial;    /* the number of this step in the space's journal, or 0 */
    uint64_t kept;      /* where the journal could not note which atom it was: from
                         * which serial on it had known all until then; else 0 */
} SpaceChange;
/* The files hear a change of S, and that somebody wants ID, or ATOM, in S, which has an atom
 * once and perhaps this one already. */
void cetta_library_note_change(Space *s, const SpaceChange *change) __attribute__((weak));
void cetta_library_note_wanted(Space *s, AtomId id, Atom *atom) __attribute__((weak));
void cetta_library_note_leaving(Space *s) __attribute__((weak));
static inline void space_note_leaving(Space *s) {
    if (__builtin_expect(s && s->loads != NULL, 0))
        cetta_library_note_leaving(s);
}
static inline void space_note_wanted(Space *s, AtomId id, Atom *atom) {
    if (__builtin_expect(s && s->loads != NULL, 0) && space_holds_once(s))
        cetta_library_note_wanted(s, id, atom);
}
static inline void cetta_space_changes_told_again(const uint32_t *told) {
    space_changes_told = *told;
}
/* To the end of the block no question hears what the thread does: it fills a
 * copy, or writes what only follows from the program. */
#define CETTA_SPACE_CHANGES_UNTOLD(name) \
    __attribute__((cleanup(cetta_space_changes_told_again))) const uint32_t name = \
        space_changes_told; \
    space_changes_told = 0u
/* To the end of the block no file hears it: it is not the file that does it, or what it
 * does changes no row of the space. */
#define CETTA_SPACE_CHANGES_NO_FILES(name) \
    __attribute__((cleanup(cetta_space_changes_told_again))) const uint32_t name = \
        space_changes_told; \
    space_changes_told &= ~SPACE_CHANGES_TOLD_TO_FILE
/* Whether the space was written since the reader began. */
bool space_entry_written(const SpaceEntry *entry);
/* The same of a point not held, for a read of S, the space its pattern
 * names: also true when S is not the space it began on or its journal is
 * gone. */
bool space_entry_written_at(Space *s, const SpaceEntry *entry);
/* An unitemized rewrite, a changed overlay base or an allocation failure
 * can make the original observation unavailable. */
bool space_entry_lost(const SpaceEntry *entry);
/* Whether a step may read a copy of S while others write S, each atom for
 * itself, and write what it changed into S afterwards. */
bool space_copy_follows(const Space *s);
/* Whether a transaction may lay its changes over S, which nobody then changes as long
 * as the layer is there. */
bool space_can_lie_beneath(Space *s);
/* Whether a cursor reads S, a layer: its own occurrences and all that lies beneath. */
bool space_layer_has_cursor(const Space *s);
/* Give a layer rows of its own, all that it shows, in their order: it says the
 * same as before, to who has read it already too, and needs what lies beneath no more. */
bool space_layer_fill(Space *s);
/* A transaction's layer that has cost as much by now as a whole copy becomes one, and so
 * do those that it lies over: a transaction never costs much more for its layers. */
void space_layer_settle(Space *s);
static inline bool space_has_base(const Space *s) { return s->overlay_base != NULL; }
/* Whether S is a layer that a transaction has laid: it is asked as the copy that it stands
 * for would be.  The candidates of any other layer are its own atoms alone, and who asks
 * for them reads what lies beneath by itself. */
static inline bool space_is_transaction_layer(const Space *s) {
    return s->laid_by_transaction && s->overlay_base != NULL;
}
/* The layer S has gone out of its way for so many occurrences more. */
static inline void space_layer_detour(const Space *s, uint64_t occurrences) {
    _Atomic uint64_t *detours = &((Space *)s)->layer_detours;
    atomic_store_explicit(detours, atomic_load_explicit(detours, memory_order_relaxed) +
                                       occurrences, memory_order_relaxed);
}
/* An occurrence of S was read by its place.  The faster ways to join and to count do not
 * read a layer; so where a transaction has read as much as a copy costs, the copy is made. */
enum { SPACE_LAYER_READ = 2 };
static inline void space_layer_read(const Space *s) {
    if (s->laid_by_transaction)
        space_layer_detour(s, SPACE_LAYER_READ);
}

/* Writes a reader made itself: the journal's steps (AFTER, LAST]. */
typedef struct {
    uint64_t after, last;
} SpaceEntrySteps;
/* The number of the journal's last step, 0 while the space keeps none. */
uint64_t space_entry_serial(Space *s);
/* Whether no one but the reader changed, since it began, an atom that
 * PATTERN could match, or for NULL any atom, whoever had brought it.
 * DISJOINT, asked with CONTEXT, says that the atom CHANGED certainly does not
 * match.  OWN are the reader's own writes, the latest first. */
bool space_entry_pattern_current(const SpaceEntry *entry, Atom *pattern,
                                 const SpaceEntrySteps *own, size_t own_len,
                                 bool (*disjoint)(void *context, Atom *pattern,
                                                  Atom *changed),
                                 void *context);
/* Whether the *NEEDED copies of the atom ID that had *BEFORE equal ones before
 * them when the reader began were the reader's to use: no one else removed
 * one of them, or not before the reader had removed them itself.  A removal
 * takes the first copy, and an addition brings none back.  Both numbers are
 * then those of now. */
bool space_entry_copies_current(const SpaceEntry *entry, AtomId id, size_t *before,
                                size_t *needed,
                                const SpaceEntrySteps *own, size_t own_len);
/* How many more times the space holds the atom ID than when the reader
 * began: its adds since, less its removals since. */
int64_t space_entry_added(const SpaceEntry *entry, AtomId id);
/* Visit each atom the space held more times when the reader began than it
 * does now and that PATTERN may match (the caller matches), with how many
 * more: the atoms removed since, less those added again.  A visit returning
 * false stops.  False when out of memory. */
typedef bool (*SpaceEntryRemovedVisit)(void *context, AtomId id,
                                       uint64_t copies);
bool space_entry_removed_each(const SpaceEntry *entry, Atom *pattern,
                              SpaceEntryRemovedVisit visit, void *context);
/* The occurrences PATTERN may match in the space as it stood when ENTRY
 * began, as the universe's atoms in a malloc'd array: those it holds now,
 * less the copies of atoms added since, with the atoms removed since.
 * False, counted as lost, when the space as it stood cannot be read (a
 * write the journal does not itemize), when types stand beside one of them,
 * or out of memory. A caller requiring
 * a consistent view must propagate the refusal. */
bool space_entry_candidates(const SpaceEntry *entry, Atom *pattern,
                            Atom ***out, CettaCount *out_len);
/* Keep any opaque images in the reader's arena for the life of its
 * snapshot, including after a subsequent removal from the space. */
bool space_entry_candidates_in(const SpaceEntry *entry, Atom *pattern,
                               Arena *reader, Atom ***out, CettaCount *out_len);
/* The same by their ids in UNIVERSE.  The first HELD are those it holds now, and the
 * others have been removed since. */
bool space_entry_candidate_ids(const SpaceEntry *entry, Atom *pattern,
                               const TermUniverse **universe_out, AtomId **out,
                               CettaCount *held_out, CettaCount *out_len);
/* What the space changed since ENTRY began, a copy at a time: the atoms it
 * holds fewer copies of, and the rows that hold the copies it gained, in
 * their order.  The atoms of the modules linked since, its dependencies from
 * FIRST_LINK on, are the modules' and stay out.  False, holding nothing, when
 * a write was not itemized or memory ran out. */
typedef struct {
    AtomId id;
    CettaIndex row;
} SpaceGainedRow;
typedef struct {
    AtomId *lost;
    SpaceGainedRow *gained;
    size_t lost_len, gained_len;
} SpaceChanges;
bool space_entry_changes(const SpaceEntry *entry, uint32_t first_link,
                         SpaceChanges *out);
void space_changes_free(SpaceChanges *changes);
/* The same as what another space has to go through to hold its atoms as this
 * one does, order included: ROWS of that space, ascending, leave it or are
 * written over where they stand, and GAINED, rows of this one, come to its
 * end. */
typedef struct {
    CettaIndex row;
    AtomId was, is; /* IS is CETTA_ATOM_ID_NONE where the row leaves */
} SpaceReplayedRow;
typedef struct {
    SpaceReplayedRow *rows;
    SpaceGainedRow *gained;
    size_t row_len, gained_len;
    /* The writes themselves, one after another, by the atoms of the journal
     * that COPY keeps. */
    const Space *copy;
    uint64_t since;
    uint32_t *steps;
    size_t step_len;
    /* Atoms COPY holds that others know as another, and as which, ascending. */
    AtomId (*renamed)[2];
    size_t renamed_len;
} SpaceReplay;
/* The replay for ORIGINAL, whose copies of every atom that left stand in the
 * order they had here when ENTRY began.  The caller holds it.  False, holding
 * nothing, as for space_entry_changes, and where a row cannot be written over
 * in ORIGINAL. */
bool space_entry_replay(const SpaceEntry *entry, uint32_t first_link,
                        Space *original, SpaceReplay *out);
void space_replay_free(SpaceReplay *replay);
/* The atom HELD of the copy is KNOWN where the replay takes place.  The caller
 * names the rows itself. */
bool space_replay_rename(SpaceReplay *replay, AtomId held, AtomId known);
/* Take S through REPLAY.  Where S is itself a copy of the calling thread's,
 * the writes of the replay are its own from now on, in their order. */
bool space_replay_onto(Space *s, const SpaceReplay *replay);
/* Bring COPY, made of the space (space_heap_clone_shallow) when ENTRY began,
 * up to what others wrote to the space since: what the space gained is added
 * to the copy and what it lost is taken out of it, beside whatever the copy
 * has been given of its own.  In a map the copy's own atom for a key stays.
 * False, with the copy of no further use, for a kind of space whose atoms do
 * not tell that alone (one that keeps an order, or that reads through an
 * imported module), when the journal does not itemize every write since, or
 * out of memory. */
bool space_entry_follow(const SpaceEntry *entry, Space *copy);

/* Whether an occurrence of the space is ATOM, equal to it variables by name:
 * for any atom, the terms the exact index files and the others alike (an
 * atom holding a variable, a value the index keeps no key of). */
bool space_contains_exact(Space *s, Atom *atom);
/* Exact membership for `(head argument...)`, presented as a borrowed term
 * view.  `out_applicable` is false when the active backend cannot answer from
 * its authoritative exact-membership projection. */
bool space_contains_exact_symbol_application(
    Space *s, SymbolId head, Atom *const *arguments,
    CettaExprLen argument_count, bool *out_applicable);
/* Exact fragment of match existence.  The result is applicable only when a
   ground, structurally indexable pattern has a complete candidate frontier
   whose occurrences are all exact.  Backend-primary PathMap answers through its
   direct structural membership operation when its whole-occurrence exactness summary
   proves the same premise; if that operation is unavailable, the fragment
   declines instead of materializing a native shadow. */
bool space_match_exists_ground_exact_expression_coordinates(
    Space *s, Atom *const *coordinates, CettaExprLen coordinate_count,
    bool *out_applicable);
bool space_match_exists_ground_exact(Space *s, Atom *pattern,
                                     bool *out_applicable);
/* O(1)-amortized alpha-aware membership over native spaces, including native
   overlays; *out_applicable is false for non-native backends. */
bool space_contains_canonical(Space *s, Atom *atom, bool *out_applicable);
/* Membership used by add-atom-nodup.  It preserves the active backend's
 * structural identity, exact identity for ground atoms, and alpha identity
 * for variable-bearing atoms. */
bool space_contains_for_add_nodup(Space *s, Atom *atom);
CettaMatchCompletion space_contains_for_add_nodup_checked(Space *s, Atom *atom);
/* The positions of the occurrences equal to ATOM, as space_contains_exact
 * reads them, ascending, in an array the caller frees. */
CettaIndex space_exact_match_indices64(Space *s, Atom *atom, CettaIndex **out);
/* space_exact_match_indices64 for an atom the exact index files: ground, of
 * the kinds it keys (space_atom_is_exact_indexable).  Any other atom answers
 * no positions here, without reading the occurrences: a caller asks this
 * only of the atoms whose occurrences it reads no other way. */
CettaIndex space_exact_match_indices_filed64(Space *s, Atom *atom,
                                             CettaIndex **out);
uint32_t space_exact_match_indices(Space *s, Atom *atom, uint32_t **out);
bool space_contains_only_exact_atoms(Space *s);
bool space_atom_is_exact_indexable(Atom *atom);
/* Whether every occurrence that could match the ground expression `pattern` is an
 * exact occurrence, read from the exact index's count of the other occurrences by head
 * symbol.  False when the index cannot answer: an overlay, a backend-primary
 * space, or a stale index it may not rebuild here (inside a deferral window,
 * or while occurrences are marked). */
bool space_exact_frontier_certified(Space *s, Atom *pattern);
/* space_exact_frontier_certified for a ground expression of LEN elements
 * headed by the symbol HEAD. */
bool space_exact_frontier_certified_head(Space *s, SymbolId head,
                                         CettaExprLen len);
/* Whether no occurrence holding a variable is under HEAD or without a symbol head,
 * read from the exact index as space_exact_frontier_certified reads it,
 * without settling the facts kept in relations, which are ground.  False when
 * the index cannot answer, or the space has imports. */
bool space_exact_head_certified(Space *s, SymbolId head);
/* The positions, in order, of the atoms that the ground PATTERN meets in LAYER, which a
 * transaction has laid over a space, as equal atoms are looked up: all of them, or those
 * that EQUAL it where no more is asked.  False where a lookup does not say it. */
bool space_layer_ground_positions(Space *layer, Atom *pattern, bool equal,
                                  CettaIndex **positions, CettaIndex *len);
/* Remove every occurrence equal to one of the ground atoms IDS, all of head HEAD,
 * in one pass through the exact index.  False, having removed nothing, when
 * the index cannot answer for them: no current index, an occurrence under HEAD or
 * without a head that holds a variable, or occurrences the space cannot remove by
 * position. */
bool space_remove_exact_ids(Space *s, SymbolId head, const AtomId *ids,
                            size_t count);
/* Immediate exact removal with the same completed selection as retained
 * preparation.  The caller's uninterrupted transition licenses publication
 * without a generic effect record or a second validation.  OUT_OCCURRENCES excludes
 * relation-only facts.  False means the exact route declined or refused before
 * publication; no partial dense-first fallback is permitted. */
bool space_remove_exact_ids_immediate(Space *s, SymbolId head,
                                      const AtomId *ids, size_t count,
                                      Atom *dense_atom,
                                      CettaCount *out_removed,
                                      CettaCount *out_occurrences);
/* COPIES occurrences holding the stored term ID leave S, the first by position;
 * where S holds fewer occurrences of it, the fact a relation keeps for DENSE_ATOM
 * is its one further copy.  By identity: an occurrence holding a variable, which ID
 * could unify with, is another atom and stays.  *OUT_REMOVED is COPIES, or
 * zero with nothing removed where S holds fewer; *OUT_OCCURRENCES excludes a
 * relation's fact.  False where S keeps no current exact index of its occurrences
 * and the caller must read them. */
bool space_take_exact_id(Space *s, SymbolId head, AtomId id, Atom *dense_atom,
                         CettaCount copies, CettaCount *out_removed,
                         CettaCount *out_occurrences);
/* The rule ROW leaves S, the waiting list that holds it. */
void space_take_row(Space *s, AtomId row);
/* The occurrences holding a ground pattern, ascending, read from a current exact
 * index without settling marks: physical slots while occurrences are marked.  The
 * pattern is one the index files (space_atom_is_exact_indexable): the index
 * holds no other, so another pattern answers none whatever the space holds,
 * and each caller admits only those (space_match_native_exact_occurrences). */
CettaIndex space_exact_index_occurrences64(Space *s, Atom *pattern, CettaIndex **out);
/* space_exact_index_occurrences64 for the ground expression whose LEN elements are
 * the ids IDS, headed by the symbol HEAD: ids of symbols and of the scalars
 * the index keys, as its one caller admits. */
CettaIndex space_exact_index_occurrences_ids64(Space *s, SymbolId head,
                                        const AtomId *ids, CettaExprLen len,
                                        CettaIndex **out);
void space_begin_secondary_index_deferral(Space *s);
void space_end_secondary_index_deferral(Space *s);

/* ── Equation Query ─────────────────────────────────────────────────────── */

/* A single query result: the RHS with bindings applied, plus the bindings
   themselves (needed for propagating variable bindings to the caller). */
typedef struct {
    Atom *result;
    Bindings bindings;
} QueryResult;

typedef struct {
    QueryResult *items;
    CettaCount len, cap;
    QueryResult inline_items[1];
} QueryResults;

typedef bool (*QueryResultVisitor)(Atom *result, const Bindings *bindings,
                                   void *ctx);
/* A successful match before substituting its result template. The pattern
 * and body have this activation's fresh variable identities. substitute
 * applies the full match and restores caller-visible aliases; private rule
 * bindings remain inside the query. All fields are borrowed for the call. */
typedef struct {
    Atom *pattern;
    Atom *body;
    Atom *(*substitute)(Arena *arena, Atom *term, void *context);
    void *context;
} QueryEquationInstantiation;
/* The caller bindings are projected as usual. An evaluator may also attach
 * its operational state while instantiating values with language-specific
 * provenance. NULL reports incomplete instantiation, never a refutation. */
typedef Atom *(*QueryEquationResultInstantiator)(
    const QueryEquationInstantiation *match, Arena *arena,
    Bindings *caller_bindings, void *context);
/* Conservative pre-materialization filter.  Returning false may only exclude
 * an equation occurrence already proved unable to match.  The equation store
 * retains authority for candidate order, multiplicity, freshening, and exact
 * matching. */
/* A revision-qualified caller may exclude an impossible equation or
 * supply its program-owned head, body and structural matching plan. A partial
 * syntax override retains only the independent complete frame schema. A
 * caller that folds a body guard into the match must also supply the complete
 * authored head, body and matching plan as its refinement fallback. Selection
 * never establishes a match. All borrowed syntax and metadata must outlive
 * the synchronous visit; activations retain their frame schema independently. */
typedef struct {
    Atom *match_pattern;
    Atom *result_template;
    Atom *refinement_fallback_pattern;
    Atom *refinement_fallback_template;
    const CettaOpenPatternPlan *refinement_fallback_plan;
    BindingsFrameSchema *frame_schema;
    const CettaOpenPatternPlan *match_plan;
} QueryEquationPlan;

typedef bool (*QueryEquationCandidatePlan)(
    Atom *equation, void *ctx, QueryEquationPlan *plan);

void query_results_init(QueryResults *qr);
bool query_results_push(QueryResults *qr, Atom *result, Bindings *b);
bool query_results_push_move(QueryResults *qr, Atom *result, Bindings *b);
void query_results_diag_set_capacity_limit_override(CettaCount limit);
CettaCount query_equations_visit(Space *s, Atom *query, Arena *a,
                                 QueryResultVisitor visitor, void *ctx);
CettaCount query_equations_visit_planned(
    Space *s, Atom *query, Arena *a,
    QueryEquationCandidatePlan plan, void *plan_ctx,
    QueryResultVisitor visitor, void *visitor_ctx);
/* Match exactly one admitted (= lhs rhs) atom against query.  This is the
   single-candidate form of query_equations_visit: it applies the same
   freshening, bidirectional matching, visible-variable projection, and RHS
   substitution, but performs no candidate selection. */
CettaCount query_equation_visit(Atom *equation, Atom *query, Arena *a,
                                QueryResultVisitor visitor, void *ctx);
/* The same match and projection, with a synchronous result instantiator
 * before ordinary substitution would erase the matched fields' roles. */
CettaMatchCompletion query_equation_visit_instantiated(
    Atom *equation, Atom *query, Arena *arena,
    QueryEquationResultInstantiator instantiate, void *instantiate_context,
    QueryResultVisitor visitor, void *visitor_context, CettaCount *emitted);
/* Same per-row freshening/matching/projection, with absence certified only
 * by a completed refutation. Incomplete matching or RHS/projection failure
 * never becomes an empty successful visit. pair_budget limits the matcher's
 * worklist quanta; UINT64_MAX requests its ordinary unbounded finite visit. */
CettaMatchCompletion query_equation_visit_checked(
    Atom *equation, Atom *query, Arena *arena,
    QueryResultVisitor visitor, void *context, uint64_t pair_budget,
    CettaCount *emitted);
/* Decide the same freshened head match without instantiating or visiting the
 * RHS. Empty producers still cover their input. Incomplete matching supplies
 * neither a match nor a refutation; no rule-use occurrence is emitted. */
CettaMatchCompletion query_equation_head_match_checked(
    Atom *equation, Atom *query, Arena *arena, uint64_t pair_budget);
/* Apply an explicitly admitted descriptor. Mismatch, invalid input and
 * capacity remain distinct; emitted is zero unless a body was published. */
CettaTermMatchStatus query_rule_visit(const CettaRuleDescriptor *rule,
    Atom *query, Arena *a, QueryResultVisitor visitor, void *ctx,
    CettaCount *emitted);
/* Execute a complete logical equation query whose candidate selection has
   already proved that `equation` is the only candidate.  Unlike the
   lower-level per-candidate primitive above, this preserves the ordinary
   query/candidate runtime accounting. */
CettaCount query_equations_visit_singleton(
    Atom *equation, Atom *query, Arena *a,
    QueryResultVisitor visitor, void *ctx);
CettaCount query_results_visit(const QueryResults *qr,
                               QueryResultVisitor visitor, void *ctx);
void query_results_free(QueryResults *qr);

/* Find all (= lhs rhs) in space where lhs matches query (bidirectional).
   Returns substituted RHS for each match, plus bindings. */
void query_equations(Space *s, Atom *query, Arena *a, QueryResults *out);
/* The function types `signature` takes in the valid typings of `call`, as
 * the static checker finds them: in he and extended, where `*limited` says
 * that there are more than HE_TYPE_SEARCH_LIMIT allows, and in he-dtt. */
uint32_t space_he_call_types(Space *s, Arena *a, Atom *call, Atom *signature,
                             Atom ***types, bool *limited,
                             Atom ***errors, uint32_t *error_count);
uint32_t space_he_dtt_call_types(Space *s, Arena *a, Atom *call, Atom *signature,
                                 Atom ***types,
                                 Atom ***errors, uint32_t *error_count);
/* Whether an equation may answer a call of HEAD: one that stands in S or in a
 * module it imports, or, for a name derived from another relation, one of that
 * relation's (symbol_names_derived_relation). */
bool space_equations_may_match_known_head(Space *s, SymbolId head);
/* The first of these alone. */
bool space_equations_stand_for_head(Space *s, SymbolId head);
bool space_equations_may_match_unnamed_head(Space *s);
/* A clean local equation index is already a maintained absence certificate.
 * Mutations dirty or update it; composed/overlay views need their full reader. */
static inline bool space_directional_index_proves_absent(const Space *s) {
    return s && !s->overlay_base && !s->dep_count &&
        !s->native.eq_idx_dirty && !s->native.eq_idx.directional_present;
}
bool space_directional_rules_may_match_general(Space *s, SymbolId head);
static inline bool space_directional_rules_may_match_known_head(Space *s, SymbolId head) {
    return !space_directional_index_proves_absent(s) &&
        space_directional_rules_may_match_general(s, head);
}

#include "space_alias.h"
/* Whether a rule of the admitted syntax (rule_binding.h) may answer a call
 * of `head`, in `s` or a module it imports.  Without the named-head
 * qualifier this is the two predicates above for the admitted forms; with
 * it, an equation counts only when its left side applies `head`, and a
 * directional rule only when the index files it under `head`. */
bool space_rules_may_match_known_head(Space *s, SymbolId head,
                                      unsigned admitted_forms);
/* The same with the space's graded equations, which are rules too where
 * answers are graded. */
bool space_rules_may_match_known_head_view(Space *space, SymbolId head,
                                           unsigned admitted_forms);
bool space_extended_rule_head_arity_bounds(Space *s, SymbolId head,
    CettaExprLen *minimum, CettaExprLen *maximum, bool *has_exact,
    CettaExprLen query_arity, unsigned admitted_forms);
/* Revision-pinned least fixed point of the generated relational-effect
 * algebra over the admitted rule forms. A named symbol with no visible
 * rule is inert at the pinned revision; malformed, variable-headed, or
 * higher-order dependencies conservatively carry the generated uncertain
 * effect. */
CettaGsltQueryEffect space_query_effect_for_head(
    Space *s, SymbolId head, unsigned admitted_forms, bool *out_defined);
/* The same analysis for an executor that admits each variable-headed call
 * when it runs, by the head the variable then holds: the effects of the heads
 * the definition names, and in *out_dynamic whether it makes such a call.
 * Every other reader uses space_query_effect_for_head, which counts such a
 * call as the uncertain effect. */
CettaGsltQueryEffect space_query_static_effect_for_head(
    Space *s, SymbolId head, unsigned admitted_forms,
    bool *out_defined, bool *out_dynamic);
/* Admission only. A reachable write settles this inquiry immediately.
 * Otherwise report the complete static read effect. Full effect and
 * dynamic-call observers use the queries above. */
CettaGsltQueryEffect space_preparation_effect(Space *s, SymbolId head,
    unsigned admitted_forms, bool *out_defined);

/* Eagerly drops this thread's derived entries.  Revision tokens remain the
 * cross-thread authority, so a mutation cannot revive stale analysis even
 * when it originates on another evaluator thread. */
void space_execution_analysis_note_mutation(Space *s);
/* Exact explicit-head arities admitted by (= (head ...) rhs) equations.
 * Wildcard/expression-headed rules are excluded: they do not register a
 * named PeTTa callable. */
bool space_equation_head_arity_bounds(
    Space *s, SymbolId head, CettaExprLen *minimum,
    CettaExprLen *maximum, bool *has_exact,
    CettaExprLen query_arity);
static inline bool space_rule_head_arity_bounds(Space *s, SymbolId head,
    CettaExprLen *minimum, CettaExprLen *maximum, bool *has_exact,
    CettaExprLen query_arity, unsigned admitted_forms) {
    if ((admitted_forms & CETTA_RULE_SYNTAX_ORDINARY) &&
        (!(admitted_forms & CETTA_RULE_SYNTAX_DIRECTIONAL) ||
         space_directional_index_proves_absent(s)))
        return space_equation_head_arity_bounds(s, head, minimum, maximum,
                                                has_exact, query_arity);
    return space_extended_rule_head_arity_bounds(s, head, minimum, maximum,
                                                has_exact, query_arity, admitted_forms);
}
/* Both rule syntax and graded-equation visibility are caller policy. */
static inline bool space_rule_head_arity_bounds_view(Space *s, SymbolId head,
    CettaExprLen *minimum, CettaExprLen *maximum, bool *has_exact,
    CettaExprLen query_arity, unsigned admitted_forms, bool include_graded) {
    if (!include_graded || !(admitted_forms & CETTA_RULE_SYNTAX_ORDINARY))
        return space_rule_head_arity_bounds(s, head, minimum, maximum,
            has_exact, query_arity, admitted_forms);
    CettaExprLen lower = 0u, upper = 0u;
    bool exact = false;
    bool found = space_equation_head_arity_bounds_view(
        s, head, &lower, &upper, &exact, query_arity);
    if (admitted_forms & CETTA_RULE_SYNTAX_DIRECTIONAL) {
        CettaExprLen directional_lower = 0u, directional_upper = 0u;
        bool directional_exact = false;
        if (space_rule_head_arity_bounds(s, head, &directional_lower,
                &directional_upper, &directional_exact, query_arity,
                CETTA_RULE_SYNTAX_DIRECTIONAL)) {
            if (!found || directional_lower < lower) lower = directional_lower;
            if (!found || directional_upper > upper) upper = directional_upper;
            exact = exact || directional_exact;
            found = true;
        }
    }
    if (minimum) *minimum = lower;
    if (maximum) *maximum = upper;
    if (has_exact) *has_exact = exact;
    return found;
}
/* MAM loop-body view entry guard: head resolves to exactly one equation, no
 * equation without a head symbol can match it, and the space has no overlay
 * base (necessary condition for the deterministic-tail loop lane). */
bool space_head_has_single_equation(Space *s, SymbolId head);
/* Resolve that single linear equation (or NULL) -- shared by the guard and the
 * revision-keyed view cache. */
Atom *space_single_linear_equation(Space *s, SymbolId head);

/*
 * Register form of a determinate equation.
 *
 * This is deliberately narrower than `space_single_linear_equation`: the LHS
 * must be `(head $r0 ... $rn)` with distinct registers, every RHS variable
 * must name one of those registers, and the plan is pinned to one Space
 * revision. Such a rule can be instantiated from a ground call without
 * freshening, matching, or constructing an intermediate Bindings object.
 * Everything outside this proved fragment stays on the general equation
 * path.
 */
#define SPACE_PREPARED_EQUATION_MAX_REGISTERS \
    CETTA_GSLT_PREPARED_EQUATION_MAX_REGISTERS
typedef struct {
    SpaceEquationOccurrenceId occurrence;
    Atom *equation;
    Atom *lhs;
    Atom *rhs;
    SymbolId head;
    CettaExprLen arity;
    uint32_t evidence;
    VarId registers[SPACE_PREPARED_EQUATION_MAX_REGISTERS];
    Atom *register_guard;
    Atom *register_base;
    Atom *register_tail;
    bool register_base_when_true;
} SpacePreparedEquation;

typedef enum {
    SPACE_PREPARED_REGISTER_NOT_APPLICABLE = 0,
    SPACE_PREPARED_REGISTER_VALUE = 1,
    SPACE_PREPARED_REGISTER_TAIL_CALL = 2,
} SpacePreparedRegisterStep;

bool space_head_has_arrow_signature(Space *s, SymbolId head,
                                       CettaExprLen arity);
/* Whether an authored arrow of this arity has the given symbolic range.
 * Registered grounded signatures, if present, must admit the call arity. */
bool space_head_has_declared_arrow_result(
    Space *space, SymbolId head, CettaExprLen arity,
    SymbolId result);
/* Whether any type annotation names the head, whatever its type or arity.
 * A dialect that type-checks calls does so for such a head even at an arity
 * no signature covers. */
bool space_head_declares_type(Space *s, SymbolId head);
/* Stored declarations in the visible space and its imports, excluding the
 * host's intrinsic type metadata. PeTTa's authored builtin contracts use this
 * view; general type inquiry retains space_head_declares_type. */
bool space_head_declares_stored_type(Space *s, SymbolId head);
bool space_prepare_single_equation(Space *s, SymbolId head,
                                   CettaLanguageId language,
                                   SpacePreparedEquation *out);
Atom *space_prepared_equation_instantiate_ground(
    const SpacePreparedEquation *plan, Atom *call, Arena *arena);
SpacePreparedRegisterStep space_prepared_equation_execute_register_step(
    const SpacePreparedEquation *plan, Atom *call, Arena *arena,
    Atom **result_out);
SpacePreparedRegisterStep space_prepared_equation_run_register_loop(
    const SpacePreparedEquation *plan, Atom *call, Arena *result_arena,
    size_t max_steps, Atom **result_out);
/* As above, and reports in `completed_out` the steps taken (0 when not
 * applicable), so a caller with a step budget can charge them. */
SpacePreparedRegisterStep space_prepared_equation_run_register_loop_counted(
    const SpacePreparedEquation *plan, Atom *call, Arena *result_arena,
    size_t max_steps, Atom **result_out, size_t *completed_out);
SpacePreparedRegisterStep space_prepared_equation_run_register_recursion(
    const SpacePreparedEquation *plan, Atom *call, Arena *result_arena,
    size_t max_calls, Atom **result_out);

/* ── Space Registry (named spaces) ─────────────────────────────────────── */

typedef struct {
    SymbolId key;
    NameId name_id;
    /* Only unknown, runtime-created symbol names take this route. The
       borrow owns the key until this entry is removed or its registry dies. */
    RegisteredSymbolBorrow text_key;
    Atom *value;  /* Usually a grounded space atom, but can be anything */
    bool given;   /* bound in this table, not taken over from another */
} RegistryEntry;

struct RegistryStates;

/* The names branches on worker threads give while they run.  The spaces of
 * the reference's threads are one database's: a space one branch names is
 * every branch's by that name, and the program's once they have joined.
 * Records are added under the world lock and read without one. */
typedef struct SharedName {
    const struct SharedName *earlier;
    Atom *symbol;               /* the name */
    struct Space *space;
    uint64_t count;             /* how many there are up to this one */
    bool renames;               /* the name leaves the space it had */
    bool made;                  /* for the name: the program frees it so */
} SharedName;

typedef struct SharedNames {
    _Atomic(const SharedName *) latest;
    const void *subject;        /* the program's names: who asks a branch's
                                   names, asks those (space_look.h) */
    TermUniverse *universe;     /* the program's, which their spaces are in */
    Arena arena;                /* owns the records */
} SharedNames;

typedef struct Registry {
    _Atomic uint64_t revision;
    /* The table this one reads in its place until a name is given here
     * (registry_borrow); a name given here stays, whatever a sibling gives. */
    const struct Registry *through;
    bool borrowed;
    /* This one began as a copy of that, where a look asks what it asks here
     * and is told when a name is given another value (space_look.h). */
    const void *origin;
    RegistryEntry *entries;
    uint32_t len, cap;
    /* Bindings not beginning with `&`. HE reads both kinds as tokens;
       other dialects retain their own named-space evaluation policy. */
    uint32_t word_len;
    /* Bindings of names spelled as a generated space name, &space(...): while
       there are none, no generated number can be a name in use. */
    uint32_t space_spelled_len;
    /* Whether a name beginning with `&`, or a structural name, was bound to
       a value other than a space. */
    bool binds_values;
    RegistryEntry inline_entries[16];
    NameKeyTable *name_keys;
    RegisteredSymbols *text_keys; /* lazy, registry-owned namespace */
    /* Open-addressed entry index. Slots store entry-index + 1; zero is empty.
       Iteration order remains the insertion order in entries. */
    uint32_t *index_slots;
    uint32_t index_cap;
    uint32_t inline_index_slots[32];
    /* PeTTa's named state, a namespace beside the bindings; NULL until a
       state is first set.  ALONE: one thread uses it, so nobody is told of it. */
    _Atomic(struct RegistryStates *) states;
    bool alone;
    /* A branch's table: the names it shares, the latest it has taken as its
       own, and the arena its bindings of them live in. */
    SharedNames *shared;
    const SharedName *shared_taken;
    Arena *shared_owner;
    /* The program's table takes over what its branches have shared: whoever had
       asked for those names was told when they were given. */
    bool adopts;
} Registry;

void registry_init(Registry *r);
/* Failure releases its incomplete name-key owner. */
bool registry_try_init(Registry *r);
void registry_free(Registry *r);
/* R, all zero, reads SOURCE, which outlives it.  The first name given in it
 * makes it a table of its own, with SOURCE's names as they are then. */
void registry_borrow(Registry *r, const Registry *source);
/* R, just made, is to begin with SOURCE's names. */
void registry_follow(Registry *r, const Registry *source);
/* R, all zero, is a branch's table that begins with SOURCE's names.  What it
 * and its siblings give a name to is in SHARED, and R's bindings of those are
 * made in OWNER. */
bool registry_share(Registry *r, const Registry *source, struct SharedNames *shared,
                    Arena *owner);
/* No names yet, for branches of the program with the names PROGRAM, whose atoms
 * UNIVERSE has. */
void shared_names_init(struct SharedNames *shared, const Registry *program,
                       TermUniverse *universe);
void shared_names_free(struct SharedNames *shared);
/* The table whose entries R's are. */
static inline const Registry *registry_table(const Registry *r) {
    while (__builtin_expect(r && r->through, 0))
        r = r->through;
    return r;
}
/* Whether the entry at INDEX says something else than AROUND does. */
bool registry_entry_given(const Registry *r, uint32_t index,
                          const Registry *around);
uint64_t registry_revision(const Registry *r);
void registry_bind_id(Registry *r, SymbolId key, Atom *value);
bool registry_bind_id_checked(Registry *r, SymbolId key, Atom *value);
Atom *registry_lookup_id(Registry *r, SymbolId key);
bool registry_bind_symbol(Registry *r, const Atom *name, Atom *value);
Atom *registry_lookup_symbol(const Registry *r, const Atom *name);
/* Removal releases the name, not the caller-owned value. */
bool registry_unbind_symbol(Registry *r, const Atom *name);
Atom *registry_entry_symbol(const Registry *r, uint32_t index, Arena *owner);
bool registry_copy_entry(Registry *dst, const Registry *src,
                          uint32_t index, Atom *value);

/* Prepare a replacement binding namespace without changing its destination.
 * Values remain caller-owned. The caller holds exclusive binding access from
 * preparation through publication; the separate named-state namespace is
 * neither copied nor replaced. Publication consumes the prepared namespace
 * without allocation and invalidates borrowed entry/key pointers. */
typedef struct RegistryBindingPublication RegistryBindingPublication;
RegistryBindingPublication *registry_binding_publication_new(Registry *destination);
bool registry_binding_publication_copy(RegistryBindingPublication *publication,
    const Registry *source, uint32_t index, Atom *value);
void registry_binding_publication_commit(RegistryBindingPublication *publication);
void registry_binding_publication_free(RegistryBindingPublication *publication);
void registry_binding_publication_storage(const RegistryBindingPublication *publication,
    CettaStorageCensus *census);
/* registry_lookup_id trying the entry at `*hint` first, and leaving there
 * the index it found.  A key has one entry and an entry keeps its index, so
 * an entry still holding the key is its binding. */
Atom *registry_lookup_id_hinted(Registry *r, SymbolId key, uint32_t *hint);
/* The names given after TAKEN, in the order they were given; NULL when there
 * are none or no memory for them. */
const SharedName **shared_names_since(const SharedNames *shared,
                                      const SharedName *taken, uint64_t *count);
/* Take the names branches gave since; false when there are none.  A lookup
 * does this itself; a reader of the whole table does it first. */
bool registry_take_shared_names(Registry *r);
/* From one to the other each name stands, for the calling thread, for what it
 * stands for now: names given meanwhile wait. */
void registry_hold_names(Registry *r);
void registry_release_names(void);
/* The name R's branch has just given, taken also while its names are held: it
 * has kept the world since then, so no other name came between. */
bool registry_take_given_name(Registry *r);
void registry_bind(Registry *r, const char *name, Atom *value);
Atom *registry_lookup(Registry *r, const char *name);
/* Whether a binding is spelled as the space NAME would be, &space(N).  A name
 * just drawn is no symbol yet, so its text is asked for and not a number. */
bool registry_generated_space_name_taken(Registry *r, CettaGeneratedName name);
bool registry_bind_name(Registry *r, Atom *name_key, Atom *value);
/* Both key graph and value are independently owned until registry disposal. */
bool registry_bind_snapshot_name(Registry *r, const AtomDeepCopySession *snapshot,
    const Arena *destination, const Atom *source_key, Atom *value);
Atom *registry_lookup_name(Registry *r, Atom *name_key);
const Atom *registry_entry_name_key(const Registry *r, uint32_t index);

/* An admission-time value view and the names actually read from it.  Values
 * are copied into the caller's arena; pointed-to resources keep their own
 * revision/lifetime contracts.  A stale view is never silently rebased. */
typedef struct RegistryReadView {
    Registry initial;
    Registry consulted;
    Arena *arena;
    bool initialized;
    bool passive;
    bool stale;
    bool incomplete;
    const char *refusal;
    Atom *stale_name;
    Atom *stale_expected;
    Atom *stale_actual;
    Registry *active_source;
    struct RegistryReadView *active_parent;
} RegistryReadView;

bool registry_read_view_init(RegistryReadView *view, Registry *source,
                            Arena *arena);
/* Observe the value selected by existing admitted views without changing it.
 * Both present and absent names enter the dependency set. Failed recording
 * invalidates reuse evidence but preserves the lookup result. Atom wrappers
 * and immutable data are copied; external resource owners remain borrowed. */
bool registry_read_view_init_passive(RegistryReadView *view, Arena *arena);
void registry_read_view_free(RegistryReadView *view);
bool registry_read_view_validate(RegistryReadView *view, Registry *source);
/* Receiver compatibility does not poison the source's sticky observations. */
bool registry_read_view_compatible(const RegistryReadView *view, Registry *source);
RegistryReadView *registry_read_view_enter(RegistryReadView *view,
                                          Registry *source);
void registry_read_view_leave(RegistryReadView *previous);

/* PeTTa's named state: the reference's global variables, whose names are
   independent of the names bound above. The empty list has its own entry
   beside symbol names and has no SymbolId. Each state owns its value's
   storage, and setting a state copies the value in and releases the value
   it replaces, so a reader copies a stored value out before the state can
   next change, and never keeps it.  Where several workers use one table,
   registry_state_read is that copy, made by COPY; it answers whether there
   is such a state, and *VALUE is NULL where there was no memory. */
bool registry_state_read(const Registry *r, const Atom *name, Arena *arena,
                         Atom *(*copy)(Arena *, Atom *), Atom **value);
Atom *registry_state_lookup(const Registry *r, SymbolId key);
bool registry_state_set(Registry *r, SymbolId key, Atom *value);
Atom *registry_state_lookup_symbol(const Registry *r, const Atom *name);
/* As what R's states are asked and told of (space_look.h). */
static inline const void *registry_states_subject(const Registry *r) {
    return &r->states;
}
/* The symbol of the state at INDEX, or SYMBOL_ID_NONE for a name nobody numbers. */
SymbolId registry_state_symbol(const Registry *r, uint32_t index);
/* Zero denotes an absent state. A saturated revision cannot certify reuse. */
uint64_t registry_state_revision(const Registry *r, const Atom *name);
bool registry_state_set_symbol(Registry *r, const Atom *name, Atom *value);
uint32_t registry_state_count(const Registry *r);
bool registry_state_entry(const Registry *r, uint32_t index, Arena *owner,
                          Atom **key_out, Atom **value_out);

/* Canonical structural reference: (resolve-name (quote <closed-key>)). */
bool registry_ref_name_key(Atom *ref, Atom **name_key_out);
Atom *registry_lookup_ref(Registry *r, Atom *ref);

/* Resolve a space reference (symbol like &self, &ws, or grounded space atom)
   to a Space pointer. Returns NULL if not a space. */
Space *resolve_space(Registry *r, Atom *ref);

/* Remove an atom from a space (by structural equality). Returns true if found. */
bool space_remove(Space *s, Atom *atom);
/* The same, where atoms written alike, with the same names for their variables, are copies: one
 * of them goes. */
bool space_remove_one_copy(Space *s, Atom *atom);
/* After the exact pass, feed each alpha-equivalent occurrence in order.
 * COPIES asks for HE's variable name and frame precedence. Stop when
 * space_alike_settles says so. The last candidate goes iff found. */
typedef struct {
    bool copies;
    bool named;
    CettaCount count;
} SpaceAlike;
bool space_alike_settles(SpaceAlike *alike, const Atom *candidate, const Atom *atom);
bool space_alike_found(const SpaceAlike *alike);
/* Checked copy selection for a source or a read view. With RESOLVE_SPACES
 * the names of spaces in the request are read as in the caller's view. */
CettaMatchCompletion space_remove_one_copy_checked(Space *s, Atom *atom,
                                                   bool resolve_spaces);
CettaMatchCompletion space_remove_checked(Space *s, Atom *atom);
/* Interpret comparisons while retaining the original mutable occurrence and
 * the ordinary exact-then-unique-alpha removal policy. Comparisons borrow
 * held syntax/resources and must remain stable for the complete operation.
 * Representation indexes cannot refute an interpreted comparison.
 * INCOMPLETE publishes no removal; REFUTED includes ambiguous alpha matches. */
typedef CettaMatchCompletion (*SpaceAtomComparison)(Atom *left, Atom *right);
CettaMatchCompletion space_remove_compared(Space *s, Atom *atom,
    SpaceAtomComparison equal, SpaceAtomComparison alpha_equal);
/* Source-backed atomic filtering without materializing the base. The callback
 * is stable throughout the operation; incomplete comparison publishes nothing.
 * Native positional stores retain their existing removal APIs. */
CettaMatchCompletion space_remove_all_compared(Space *s, Atom *pattern,
    SpaceAtomComparison matches, CettaCount *removed);
/* COPIES occurrences that are ATOM leave an editable source space, or none:
 * REFUTED where it holds fewer. */
CettaMatchCompletion space_take_compared(Space *s, Atom *atom,
        SpaceAtomComparison same, CettaCount copies);
CettaMatchCompletion space_remove_up_to_compared(Space *s, Atom *pattern,
    SpaceAtomComparison matches, CettaCount maximum, CettaCount *removed);
CettaMatchCompletion space_contains_compared(Space *s, Atom *atom, SpaceAtomComparison equal);
/* Resolve removal without changing the store. The caller retains the Space,
 * body and protection mask for the search lifetime. Each step performs at
 * most one comparison; incomplete comparisons retain their exact position.
 * Protection is applied after exact precedence/global alpha uniqueness, so
 * hiding a kept occurrence cannot change which removal class applies.
 * Native logical coordinates are pinned by read; mutation invalidates it. */
typedef struct {
    SpaceReadToken read;
    CettaIndex first, next, end, selected;
    uint8_t alpha_count;
    bool alpha, exact_seen, selected_protected, finished;
} SpaceRemovalSearch;
typedef enum {
    SPACE_REMOVAL_PROGRESS, SPACE_REMOVAL_SELECTED, SPACE_REMOVAL_UNMATCHED,
    SPACE_REMOVAL_PROTECTED, SPACE_REMOVAL_INCOMPLETE, SPACE_REMOVAL_INVALIDATED,
} SpaceRemovalSearchStep;
bool space_removal_search_init(Space *space, SpaceRemovalSearch *search);
SpaceRemovalSearchStep space_removal_search_step(SpaceRemovalSearch *search,
    Atom *body, SpaceAtomComparison equal, SpaceAtomComparison alpha_equal,
    const uint8_t *protected_occurrences, CettaCount protected_length);
/* Consume the selected physical native occurrence, preserving the store's
 * existing ordered/swap-removal discipline. A stale token removes nothing. */
CettaMatchCompletion space_remove_occurrence_checked(Space *space, SpaceReadToken read, CettaIndex index);
bool space_contains_atom_id(const Space *s, AtomId atom_id);
/* Whether an occurrence of the space is the stored term ATOM_ID, as a
 * reading of every occurrence answers (space_contains_atom_id): one probe of
 * the exact index while it is current for a term it files; for any other
 * term (open, a variable, a value the index keeps no key of), none where the
 * index counts no occurrence the term could be, else the occurrences read
 * in turn. */
bool space_holds_atom_id_exact(Space *s, AtomId atom_id);
bool space_remove_atom_id(Space *s, AtomId atom_id);
bool space_remove_atom_ids_batch(Space *s, const AtomId *atom_ids,
                                 CettaCount atom_count,
                                 CettaCount *out_removed);

/* Apply one stable contraction to the current logical occurrence sequence.
 * A nonzero mask entry removes that exact occurrence; every retained
 * occurrence preserves its prior relative order and multiplicity. */
bool space_remove_occurrence_mask_stable(
    Space *s, const uint8_t *remove_mask, CettaCount mask_len,
    CettaCount *out_removed);
/* Remove one occurrence of each of ATOMS, as space_remove does, in one such
 * contraction: the rows that stay keep their order.  GONE[i] tells whether
 * ATOMS[i] was there.  False, having removed nothing, when a contraction cannot
 * be applied. */
bool space_remove_atoms_in_order(Space *s, Atom *const *atoms, size_t count, bool *gone);

/* ── Replacing an occurrence's atom ─────────────────────────────────────────
 * The occurrence at the logical position POSITION of S comes to hold the
 * stored term VERSION in place of the term it holds, as one write of S: the
 * publication of an edit of a part (term_parts.h), whose VERSION shares
 * every unchanged part with the term replaced.  No other occurrence changes,
 * an equal copy of the replaced atom included: each keeps its atom and its
 * position.  EXPECTED, unless CETTA_ATOM_ID_NONE, is the term the caller
 * read at POSITION: an occurrence that holds another by now is left alone
 * (SPACE_REPLACE_STALE).  This is a write of the store, not a dialect's
 * add-atom or remove-atom: nothing is checked here of what those refuse (a
 * sealed head, a static atom), and no dialect's program is told of a rule
 * that comes or goes (PeTTa's compiled program is its evaluator's to tell).
 * The caller admits the write, as transform's hosts do.
 *
 * The occurrence keeps its position (SPACE_REPLACE_IN_PLACE) in S's own
 * native storage: the atom, hash and priority kinds, a stack and a queue,
 * a set that holds no other copy or variant of VERSION, and a map where
 * VERSION has the key of the atom it replaces, as the map's own replacement
 * keeps the place.  The indexes that follow occurrences by their place
 * follow it there (the exact index, the match trie, the substitution tree,
 * the position and head indexes, a priority space's order, a map's key
 * index); the equation and declaration indexes are built again where either
 * term is a rule or a declaration, the presence keys by their next reader.
 * The journal of entry reads takes the replaced term as removed and VERSION
 * as added; readers pinned to the occurrences keep the ones they began
 * with; one publication advances the revision, issues a prefix epoch, and
 * advances the equation, declaration and equational revisions the two
 * terms call for.
 *
 * Elsewhere the replacement is a take of the occurrence and a make of
 * VERSION under one write guard (SPACE_REPLACE_MOVED), which the space
 * publishes as a removal and an addition: an overlay, a PathMap or MORK
 * engine, a set that holds VERSION or a variant of it already, where the
 * make adds nothing and the occurrence only leaves, and a map where VERSION
 * has another key, which the make adds as the map adds an atom: last when
 * no atom holds the key, nothing when VERSION or a variant of it does, and
 * in the place of the atom that holds it under the map's replace policy.
 * Under its refuse policy that atom refuses the make before anything is
 * taken (SPACE_REPLACE_ERROR, with the backend's DuplicateKey).  VERSION
 * then stands where the space's add puts it.  An occurrence a space reads
 * from a module it imports is not its own (SPACE_REPLACE_ABSENT). */
typedef enum {
    /* Nothing changed: no room, or a write the engine refused. */
    SPACE_REPLACE_ERROR = 0,
    /* Nothing changed: S holds no own occurrence at POSITION. */
    SPACE_REPLACE_ABSENT,
    /* Nothing changed: the occurrence at POSITION does not hold EXPECTED. */
    SPACE_REPLACE_STALE,
    /* Nothing changed: the occurrence holds VERSION already. */
    SPACE_REPLACE_UNCHANGED,
    SPACE_REPLACE_IN_PLACE,
    SPACE_REPLACE_MOVED,
} SpaceReplaceResult;

SpaceReplaceResult space_replace_occurrence(Space *s, CettaIndex position,
                                            AtomId expected, AtomId version);
/* Free a space's containment index (space_parts.h).  Weak: a binary without
 * the index builds none. */
void space_containment_free(struct SpaceContainment *containment)
    __attribute__((weak));

/* One prepared primitive store effect.  This is the publication role shared
 * by add/remove adapters and transform's ordered takes/routing, conceptually
 * TcPreparedStep plus tc_commit_prepared (not tcalc's ABI or outcome model).
 * Preparation never publishes.  Borrowed atom/arena inputs must outlive the
 * preparation; a mask is owned only after its successful preparation.  For a
 * positional or mask selection, the read token names the exact Space lifetime
 * and captured prefix.  Appends do not stale that prefix; a prefix rewrite
 * requires the caller to select again, and is reported separately from no
 * match and from host failure. */
typedef enum {
    SPACE_STORE_EFFECT_ADD = 0,
    SPACE_STORE_EFFECT_ADD_BATCH,
    SPACE_STORE_EFFECT_REMOVE_ONE,
    SPACE_STORE_EFFECT_REMOVE_MASK,
    SPACE_STORE_EFFECT_REMOVE_POSITIONS,
} SpaceStoreEffectKind;

typedef enum {
    SPACE_STORE_BATCH_ALPHA_KEYS = 0,
    SPACE_STORE_BATCH_DENSE_TUPLES,
    SPACE_STORE_BATCH_DEEP_HOLES,
} SpaceStoreBatchKind;

typedef enum {
    SPACE_STORE_PUBLISH_ERROR = 0,
    SPACE_STORE_PUBLISH_STALE,
    SPACE_STORE_PUBLISH_NO_MATCH,
    SPACE_STORE_PUBLISH_PUBLISHED,
} SpaceStorePublishResult;

typedef struct {
    Space *space;
    SpaceReadToken read;
    SpaceStoreEffectKind kind;
    Arena *storage_arena;
    const Arena *source_arena;
    Atom *atom;
    AtomId atom_id;
    SpaceStoreBatchKind batch_kind;
    const AtomId *batch_items;
    const CettaSkeleton *batch_skeleton;
    SymbolId batch_head;
    AtomId batch_head_id;
    uint32_t batch_arity;
    CettaCount batch_len;
    uint8_t *remove_mask;
    CettaCount mask_len;
    /* Physical slots validated before publication.  Dense relation selections
     * complement occurrence copies without settling the relation on the exact path. */
    CettaIndex *remove_positions;
    CettaIndex *remove_occurrences;
    CettaCount remove_occurrence_len;
    Atom *dense_atom;
    CettaCount dense_selected;
    AtomId *remove_ids;
    uint8_t *remove_id_dense;
    CettaCount remove_id_len;
    /* A single exact selection stays in the effect itself.  Null arrays select
     * these values, so moving the effect structure never leaves self-pointers. */
    AtomId remove_id_single;
    uint8_t remove_id_dense_single;
    CettaCount selected_len;
    /* Stable under structure-assignment moves; binds an optional receipt to
     * this preparation rather than to a same-kind operation on the space. */
    uint64_t preparation_id;
    bool consumed;
} SpaceStoreEffect;

/* An optional retained record, not a proof.  Its atoms and array are owned
 * independently of the source arena, stored occurrences, and occurrence cursors.
 * The selected values and their positions are copied before publication;
 * space instance and committed revision identify the publication scope.
 * A no-match/stale/error result has no committed items.  An idempotent add
 * that admits an already-held set occurrence likewise records no new make. */
typedef struct {
    Arena owned;
    Atom **items;
    CettaIndex *positions;
    CettaCount len;
    CettaCount cap;
    uint64_t space_instance;
    uint64_t preparation_id;
    uint64_t committed_revision;
    SpaceStoreEffectKind kind;
    bool initialized;
} SpaceStoreReceipt;

void space_store_effect_init(SpaceStoreEffect *effect);
void space_store_effect_dispose(SpaceStoreEffect *effect);
void space_store_receipt_init(SpaceStoreReceipt *receipt);
void space_store_receipt_dispose(SpaceStoreReceipt *receipt);

bool space_store_effect_prepare_add(
    SpaceStoreEffect *effect, Space *space, Arena *storage_arena,
    const Arena *source_arena, Atom *atom, SpaceStoreReceipt *receipt);
/* Fused public add-atom instances.  These borrowed batch views retain their
 * native representation and per-instance publication behavior; no receipt is
 * allocated for a batch without record-level atoms. */
bool space_store_effect_prepare_add_alpha_keys(
    SpaceStoreEffect *effect, Space *space, const AtomId *keys,
    CettaCount count);
bool space_store_effect_prepare_add_dense_tuples(
    SpaceStoreEffect *effect, Space *space, SymbolId head, AtomId head_id,
    uint32_t arity, const AtomId *tuples, CettaCount count);
bool space_store_effect_prepare_add_deep_holes(
    SpaceStoreEffect *effect, Space *space, SymbolId head,
    const CettaSkeleton *skeleton, const AtomId *holes, CettaCount count);
/* atom_id is the exact-id specialization when known; NONE selects by the
 * same structural equality as space_remove. */
bool space_store_effect_prepare_remove_one(
    SpaceStoreEffect *effect, Space *space, Atom *atom, AtomId atom_id,
    SpaceStoreReceipt *receipt);
/* Takes ownership of remove_mask only on success.  selected_len is the
 * caller's completed mask selection, so an ordinary call need not rescan it.
 * A ground dense_atom still held in a relation is folded into that mask without
 * a second logical write.  Receipt recording verifies the claimed count. */
bool space_store_effect_prepare_remove_mask(
    SpaceStoreEffect *effect, Space *space, uint8_t *remove_mask,
    CettaCount mask_len, CettaCount selected_len, Atom *dense_atom,
    SpaceStoreReceipt *receipt);
/* Validate ascending logical positions and retain their physical slots.  Takes
 * ownership of positions only on success.  A ground dense_atom is selected only
 * when its relation still holds it; appended occurrences are not implicitly selected. */
bool space_store_effect_prepare_remove_positions(
    SpaceStoreEffect *effect, Space *space, const CettaIndex *positions,
    CettaCount position_len, Atom *dense_atom, SpaceStoreReceipt *receipt);
/* Exact-index specialization over ground ids.  The id array is copied.  When
 * dense_atom is non-null it supplies the single id's dense selection; otherwise
 * each id's relation occurrence is selected independently. */
bool space_store_effect_prepare_remove_exact(
    SpaceStoreEffect *effect, Space *space, SymbolId head, const AtomId *ids,
    size_t count, Atom *dense_atom, SpaceStoreReceipt *receipt);
SpaceStorePublishResult space_store_effect_publish(
    SpaceStoreEffect *effect, SpaceStoreReceipt *receipt,
    CettaCount *out_removed);

/* ── Match Indexing ─────────────────────────────────────────────────────── */

/* Return backend-private candidate coordinates for a match pattern via its
   discrimination index. Dereference them with space_match_candidate_at64;
   they need not share the public logical get-atoms order.
   For small spaces (< MATCH_TRIE_THRESHOLD), returns all indices.
   Caller must free(*out). Returns count. */
CettaIndex space_match_candidates64(Space *s, Atom *pattern, CettaIndex **out);
/* POSITIONS in what lies beneath the layer S, turned into the layer's own; those
 * that S doesn't show are left out.  Returns how many are left. */
CettaIndex space_layer_positions(const Space *s, CettaIndex *positions,
                                 CettaIndex count);
/* The positions in S's view whose atoms PATTERN may match, each once and
 * ascending: the match itself decides.  An overlay's are those that its
 * base's index names and the overlay shows, then those of its own layer.
 * Where no index names them, as in a strict queue or for the atoms that S's
 * dependencies add, every position is given.  A reader that goes through the
 * overlay instead passes over every atom of the base, for each evaluated
 * payload.  The caller frees *OUT. */
CettaIndex space_view_candidates64(Space *s, Atom *pattern, CettaIndex **out);
/* Of COUNT ascending positions in the view of overlay S's base, those whose
 * atoms S shows, each as its position in S. */
CettaIndex space_overlay_keep_shown(const Space *s, CettaIndex *positions,
                                    CettaIndex count);
/* Candidates for a flat pattern given by ids of UNIVERSE, the space's own:
 * COLUMNS[0] the head, a symbol, and each later column a value's id, or
 * CETTA_ATOM_ID_NONE where the pattern holds a variable.  True when the
 * native selector answers the pattern from its exact index or a prefix
 * index, which it then reads by the ids: *OUT and *COUNT are what
 * space_match_candidates64 answers for the pattern.  False when it would
 * answer otherwise, having changed nothing that asking
 * space_match_candidates64 would not. */
bool space_match_candidates_ids64(Space *s, const TermUniverse *universe,
                                  const AtomId *columns, CettaExprLen len,
                                  CettaIndex **out, CettaIndex *count);
/* Native candidate selection through borrowed expression coordinates. Reads
 * finish before return; only candidate coordinates escape. False leaves the
 * caller on its ordinary query route. Order and duplicate occurrence occurrences
 * remain those of space_match_candidates64. */
bool space_match_candidates_expression_coordinates64(
    Space *s, Atom **coordinates, CettaExprLen length,
    CettaIndex **out, CettaIndex *count);

uint32_t space_match_candidates(Space *s, Atom *pattern, uint32_t **out);
Atom *space_match_candidate_at64(const Space *s, CettaIndex idx);
/* The candidate's id.  space_get_atom_id_at64 reads the public order, which
 * is another numbering in a space whose engine keeps its own. */
AtomId space_match_candidate_atom_id_at64(const Space *s, CettaIndex idx);
/* Native flat-match aggregations; false leaves the caller on ordinary search.
 * A visitor may see a prefix before a later occurrence declines, so its state must
 * be local and discarded on failure. Overlays and other backends decline
 * before visiting any occurrence. */
bool space_native_flat_conjunction_count(
    Space *space, Atom *const *patterns, size_t pattern_count,
    uint64_t *count_out);

bool space_native_flat_conjunction_int_moments(
    Space *space, Atom *const *patterns, size_t pattern_count,
    size_t column_pattern, size_t column,
    uint64_t *count_out, __int128 *sum_out,
    int64_t *product_out, bool *product_ok);

bool space_native_flat_pattern_each_int(
    Space *space, Atom *pattern, size_t column,
    bool (*each)(int64_t value, void *ctx), void *ctx);

/* Count, and the sum of one integer column, over a finite path of flat
 * patterns. Neighbours share exactly one variable; non-neighbours share
 * none. Keyed messages preserve occurrence multiplicity without expanding
 * the join. Each stage scans the captured space occurrences; false declines. */
bool space_native_flat_chain_aggregate(
    Space *space, Atom *const *patterns, size_t pattern_count,
    bool with_column, size_t column_pattern, size_t column,
    __int128 *count_out, __int128 *sum_out);

/* The count observation of the same path, with caller bindings resolved
 * before planning. Temporary pattern views belong to scratch; no answer
 * binding escapes. Failure leaves count_out unchanged. */
bool space_native_flat_chain_count(
    Space *space, Arena *scratch, Atom *const *patterns, size_t pattern_count,
    const Bindings *seed, uint64_t *count_out);

/* Select the grouped path realization or a prepared cyclic intersection.
 * Complete cardinality is the observation; ordinary matching retains all
 * other observations and any encoding/equality the realizations decline. */
bool space_native_relational_count(
    Space *space, Arena *scratch, Atom *const *patterns, size_t pattern_count,
    const Bindings *seed, uint64_t *count_out);

/* The same ordered walk for a pattern with nested structure: each matching
 * ground occurrence yields the integer bound to `variable`. */
bool space_native_pattern_each_int(
    Space *space, Atom *pattern, VarId variable,
    bool (*each)(int64_t value, void *ctx), void *ctx);

/*
 * Try an exact multiplicity-preserving COUNT without constructing bindings
 * or result atoms.  The admitted fragment is backend-defined but must be a
 * semantic subset of ordinary matching; false means "use the oracle path."
 */
bool space_match_count_flat_linear64(Space *s, Arena *scratch,
                                     Atom *pattern, uint64_t *count,
                                     CettaIndex *examined);
/* Count through a borrowed query presentation.  `open_bindings` governs
 * unresolved query roots; stored-atom bindings are existentially hidden by
 * the count observer and may be erased only by a backend which checks their
 * remaining equality constraints exactly. */
bool space_match_count_flat_linear_view64(
    Space *s, Arena *scratch, const CettaGsltTermViewV1 *view,
    CettaGsltTermViewOpenBindingObservationV1 open_bindings,
    uint64_t *count,
    CettaIndex *examined);
bool space_match_count_conjunction64(Space *s, Arena *scratch,
                                     Atom **patterns,
                                     CettaExprLen npatterns,
                                     const Bindings *seed,
                                     uint64_t *count);

/* ── Substitution Tree Query ────────────────────────────────────────────── */

/* The occurrences a query may meet.  An exact occurrence carries its complete match; any
   other occurrence is named by position, and space_subst_match_with_seed renames it
   apart for its use and matches it.  Free OUT with smset_free. */
void space_subst_query(Space *s, Arena *a, Atom *query, SubstMatchSet *out);
bool space_subst_match_with_seed(Space *space, Atom *pattern, const SubstMatch *sm,
                                 const Bindings *seed, Arena *a, Bindings *out);
void space_query_conjunction(Space *s, Arena *a, Atom **patterns, CettaExprLen npatterns,
                             const Bindings *seed, BindingSet *out);
bool space_query_is_connective(const Atom *pattern);
/* Whether a match pattern may be flattened into one leg of a chain: not a
 * connective, and neither a variable nor headed by one. */
bool space_query_can_flatten(const Atom *pattern);
bool space_query_bindings(Space *space, Arena *arena, Atom *pattern,
                          const Bindings *seed, BindingSet *out);

typedef struct SpaceQueryCursor SpaceQueryCursor;
typedef enum {
    SPACE_QUERY_CURSOR_PROGRESS,
    SPACE_QUERY_CURSOR_ROW,
    SPACE_QUERY_CURSOR_END,
    SPACE_QUERY_CURSOR_INCOMPLETE,
    SPACE_QUERY_CURSOR_INVALIDATED,
    SPACE_QUERY_CURSOR_CAPACITY,
} SpaceQueryCursorStep;

/* The caller retains the Space and its overlay bases, query syntax and result arena. The cursor
 * owns its traversal, seed bindings and native occurrence pins. One native
 * step advances a connective or checks up to 32 canonical matcher actions
 * (structural nodes and alias retries) of one physical candidate.
 * Equality/occurs-check/binding primitives have
 * separate byte and CPU complexity; a node grant is not a CPU bound.
 * Backends without this capability retain their canonical atomic query and
 * an owned result cursor. Such fallback preparation is not incremental.
 * Completed fallback leaves may publish rows even if another leaf refuses;
 * that remainder stays INCOMPLETE after these rows, without replaying the
 * backend or accepting its unqualified partial rows. INCOMPLETE parks this
 * query's undecided work; CAPACITY reports failed cursor construction or
 * representation growth. Neither permits END or discarding the cursor. */
SpaceQueryCursor *space_query_cursor_new(Space *space, Arena *arena,
                                         Atom *pattern, const Bindings *seed);
/* Capture the query's original ordered bag. Native flat bags share one
 * pinned occurrence view, including across later copy-on-write removals;
 * each factor reads that same bounded view. Other spaces retain canonical
 * atomic preparation and its complete/unknown result contract. Read tokens
 * and witnesses remain those originally observed. This grants no permission
 * to advance under changed dependencies: the controller owns that policy.
 * Spaces/universes and the result arena retain the lifetime above. */
SpaceQueryCursor *space_query_cursor_new_captured(Space *space, Arena *arena,
    Atom *pattern, const Bindings *seed);
/* Clone a quiescent query's exact continuation, captured reads, last row
 * witnesses and prepared matcher/fallback state without querying or matching.
 * The original is unchanged on refusal. Mutable cursor metadata is independent;
 * syntax, Spaces/universes and the result arena retain the same borrowed
 * lifetime contract as new(). Destroying the original cursor is safe, but this
 * does not make a clone independent of its source parent/arena lifetime. */
SpaceQueryCursor *space_query_cursor_clone(const SpaceQueryCursor *source);
/* Relocate private syntax, all binding carriers and prepared matcher state
 * through one allocation-domain copy. Query-sequence pointer spans gain
 * destination storage while their Atom entries use that same graph map.
 * Spaces/universes, occurrence pins and original read/witness tokens remain
 * under their existing external lifetime and revision authority. Explicit
 * identity pairs retain closed external Atom regions; these are not retired.
 * No query or matcher step is performed. Refusal leaves the source unchanged;
 * discard the unpublished enclosing copy and its destination arenas. */
SpaceQueryCursor *space_query_cursor_copy_to_arena(const SpaceQueryCursor *source,
    Arena *arena, AtomDeepCopySession *atoms);
bool space_query_cursor_incremental(const SpaceQueryCursor *cursor);
SpaceQueryCursorStep space_query_cursor_step(SpaceQueryCursor *cursor,
                                             Bindings *out);
SpaceQueryCursorStep space_query_cursor_step_with_budget(SpaceQueryCursor *cursor,
    uint64_t match_nodes, Bindings *out);
/* Captured source authorities, including every inherited overlay source even
 * when the query has no rows. Consumers retain these reads after the cursor
 * returns so later result publication can revalidate the same observation.
 * The visitor sees the original tokens, including an invalidated token. */
typedef bool (*SpaceQueryReadVisitor)(SpaceReadToken read, void *context);
bool space_query_cursor_visit_reads(const SpaceQueryCursor *cursor,
    SpaceQueryReadVisitor visitor, void *context);
/* Witnesses name physical rows, including repeated equal payloads. Valid
 * only after ROW and before the next step. Atomic backend fallbacks cannot
 * manufacture such witnesses and return false. */
typedef bool (*SpaceQueryWitnessVisitor)(SpaceReadToken read,
    CettaIndex logical_index, void *context);
bool space_query_cursor_visit_witnesses(const SpaceQueryCursor *cursor,
    SpaceQueryWitnessVisitor visitor, void *context);
/* General occurrence identities. The positional visitor above refuses a
 * non-positional witness before invoking its visitor at all. Both visitors
 * report evidence, not mutation authority or a complete read footprint. */
typedef bool (*SpaceQueryOccurrenceVisitor)(SpaceReadToken read,
    Atom *identity, void *context);
bool space_query_cursor_visit_occurrences(const SpaceQueryCursor *cursor,
    SpaceQueryOccurrenceVisitor visitor, void *context);
void space_query_cursor_free(SpaceQueryCursor *cursor);
void space_query_cursor_storage_census(const SpaceQueryCursor *cursor,
                                       CettaStorageCensus *census);

/* ── Type Lookup ───────────────────────────────────────────────────────── */

/* Get intrinsic type for grounded atom: int/float→Number, bool→Bool, string→String */
Atom *get_grounded_type(Arena *a, Atom *atom);

/* Get all types for an atom from the space.
   Returns count; fills out_types (arena-allocated array). */
/* Reduce grounded operators inside a type expression (e.g. (+ 1 1) -> 2). */
Atom *normalize_type_expr(Arena *a, Atom *ty);
Atom *normalize_type_expr_head(Arena *a, Atom *ty);

/* HE's get-type: every typing HE's type checker derives for `atom` (tuple
 * types, the atom's declared types and their supertypes, then function
 * applications, one per derivation), without evaluating it. [%Undefined%]
 * when nothing types it; none when every typing is an application error. */
uint32_t space_he_type_answers(Space *s, Arena *a, Atom *atom,
                               Atom ***out_types);

/* HE's typings of an atom as its checker reads them: the types of the valid
 * ones, [%Undefined%] where it derives none, and the error of each
 * application that fails (types.rs AtomType::application_error).  A value
 * whose parts have several types each has a typing for every choice.  So a
 * leading reading takes the first few typings in HE's order, without the
 * text of the errors (NULL atoms); `more` says that HE's list may go on, and
 * then such a reading can accept, but refute nothing.  `limited`: all of them
 * are more than HE_TYPE_SEARCH_LIMIT, and the leading ones are given in their
 * place.  `exhausted`: there is no memory for the list, and none is given. */
typedef struct {
    Atom **types;
    Atom **errors;
    uint32_t type_count, error_count;
    bool more;
    bool limited;
    bool exhausted;
} SpaceHeTypings;
void space_he_typings(Space *s, Arena *a, Atom *atom, bool leading,
                      SpaceHeTypings *out);
/* All typings of an atom as get-type observes them.  They tell more apart
 * than the check of a call, which refuses nothing because an argument has
 * the type Atom: with (: f (-> A B)) and (: g (-> A Atom)) the call
 * (f (g a)) is evaluated, inside another call too, and has no type. */
void space_he_observed_typings(Space *s, Arena *a, Atom *atom,
                               SpaceHeTypings *out);
void space_he_typings_free(SpaceHeTypings *typings);

/* A search for typings: of each subject one that meets its type, with one
 * value for each type variable.  It asks the parts of an expression in the
 * place of the expression and writes no list out, so it does not matter how
 * many typings there are, only what a variable that several parts share
 * leaves to try.  The typings found are those on the first path of HE's own
 * search. */
typedef enum {
    SPACE_HE_TYPINGS_NONE,
    SPACE_HE_TYPINGS_FOUND,
    /* Not decided here; a reading of all typings may decide it. */
    SPACE_HE_TYPINGS_OPEN,
} SpaceHeTypingsFound;

typedef struct {
    Atom *subject;
    Atom *formal;
    /* The subject's types, where the caller has read them all. */
    Atom **types;
    uint32_t type_count;
    /* The one found, in the caller's arena. */
    Atom *typing;
} SpaceHeSubject;

typedef struct {
    /* How the caller compares two whole types; NULL: as the static checker
     * does. */
    bool (*meets)(Atom *type, Atom *formal, BindingsBuilder *bindings,
                  Arena *arena);
    /* The subjects are the arguments of a call, which a parameter may take
     * as they are written, and `result`, the call's, is to meet `expected`;
     * `tuples_checked` as in HeTypeApplicationServices. */
    bool call;
    Atom *result, *expected;
    bool tuples_checked;
} SpaceHeSearch;

SpaceHeTypingsFound space_he_find_typings(Space *s, Arena *a,
                                          const SpaceHeSearch *asked,
                                          SpaceHeSubject *subjects,
                                          uint32_t count);
/* Whether HE's typing finds the application `atom` well typed, apart from
 * the types declared for the application itself. */
bool space_he_well_typed(Space *s, Arena *a, Atom *atom);
/* Between the two, what HE derives in `s` for the parts of a value is kept, in
 * `a`, for the questions that follow; nothing is declared or evaluated there.
 * False, and nothing to close, where an inference over another program or
 * arena is open, and in he-dtt. */
bool space_he_inference_open(Space *s, Arena *a);
void space_he_inference_close(void);
/* Only for diagnosing an operator with no valid typing. The caller frees
 * the array. Rejected arrows are never get-type results. */
bool space_he_diagnostic_arrows(Space *s, Arena *a, Atom *head,
                                    Atom ***arrows, uint32_t *count);
uint32_t get_atom_types(Space *s, Arena *a, Atom *atom,
                        Atom ***out_types);
/* The first of them, in their order: in HE those of the leading typings.
 * `*more`: get_atom_types may answer others. */
uint32_t get_atom_types_leading(Space *s, Arena *a, Atom *atom,
                                Atom ***out_types, bool *more);
/* The type by which HE's check of `call` reads `argument`, which has the
 * type `type`: a space in the place of the token of `bind!` is a SpaceType,
 * also where the profile tells spaces apart by their kinds. */
Atom *space_he_argument_type(Arena *a, const Atom *call, const Atom *argument,
                             Atom *type);

/* The first of them alone, %Undefined% where there is none, as the check of a
 * call reads them and as get-type observes them; and whether one of them meets
 * `type` (match_types). */
Atom *space_atom_first_type(Space *s, Arena *a, Atom *atom);
Atom *space_atom_observed_type(Space *s, Arena *a, Atom *atom);
bool space_atom_type_meets(Space *s, Arena *a, Atom *atom, Atom *type);

/*
 * Return explicit `(: subject type)` declarations: own declarations before
 * imported ones, preserving occurrence order within each part. The returned
 * pointer array is caller-owned; its atoms live in the supplied arena and
 * are freshened per occurrence.
 */
uint32_t space_get_declared_types(
    Space *s, Arena *a, Atom *subject, Atom ***out_types);
/* Preserve the shared lookup's refusal status; a refused projection cannot
 * certify that the declaration set is empty. */
bool space_get_declared_types_checked(Space *s, Arena *a, Atom *subject,
    Atom ***out_types, uint32_t *count);
typedef enum {
    SPACE_TYPES_SCHEMATIC_IN_ORDER,
    SPACE_TYPES_WRITTEN_DISTINCT,
    SPACE_TYPES_SCHEMATIC_DISTINCT,
} SpaceTypeReading;

/* Read visible type assignments under the selected subject and duplicate
 * policy. The caller owns the array. Its atoms are freshened in the arena. */
uint32_t space_declared_types(
    Space *space, SpaceTypeReading reading, Arena *a, Atom *subject, Atom ***out_types);

/* Conservative exclusion for relational (: subject type) queries. False
 * certifies that no current occurrence can have the requested subject's
 * outer constructor; true retains ordinary relational search. */
bool space_declaration_may_match_subject(
    Space *space, const Atom *subject);
bool space_type_subjects_are_symbols(Space *s);
/* Whether every declaration has a subject with a known symbol head. */
bool space_type_rows_have_symbol_heads(Space *s);

/* Whether no annotation can give a symbol, a variable or a grounded value a
 * metatype (Atom, Symbol, Variable, Expression, Grounded): no variable or
 * grounded subject, and no symbol subject declared at a metatype's name. */
bool space_scalar_types_name_no_metatype(
    Space *space);
/* Whether the type stamp store holds typings of this incarnation of `atom`:
 * an unbudgeted HE inference of a term-stable ground expression, in an arena
 * the evaluator vouches for. */
bool space_type_stamps_hold(Space *s, const Atom *atom);
/* A prepared pure run's typing scope, read once where it enters: enter
 * returns the enclosing run's space, which leave restores. */
const Space *space_type_stamps_run_enter(Space *s);
void space_type_stamps_run_leave(const Space *outer);
/* Whether one of `atom`'s typings that the store holds or reads by shape is
 * exactly `type`. */
bool space_type_stamps_has_type(Space *s, Arena *a, Atom *atom, Atom *type);
/* Whether every type atom, of `s` or of a module that it imports, whose
 * subject `head` heads declares `head` itself (no expression subject headed
 * by it, no open or headless occurrence), and there is one. */
bool space_type_atoms_only_declare(Space *s, SymbolId head);
/* Whether no type atom of `s` or of a module that it imports types an
 * expression headed by `head` (none whose subject is such an expression, no
 * open or headless occurrence): its values' typings are their
 * applications'. */
bool space_type_atoms_type_no_expression_of(Space *s, SymbolId head);
/* Whether no expression node of `atom` has a head a type atom of `s` types
 * an expression by: HE reads such an occurrence, wherever the node sits, before the
 * node's own application.  Kept per node in the type stamp store. */
bool space_type_atoms_free_below(Space *s, Atom *atom);
/* HE types an argument as it is written, and the value that it is evaluated
 * to may show less: a call has the range of its function, and Nil fits every
 * list.  Such a typing is named by a number, which stays beside the value: 0
 * where the value shows it, UNREAD where the store has no name for it.  The
 * number stands until the store clears; it is UNREAD from then on. */
#define SPACE_TYPE_WRITTEN_UNREAD UINT64_MAX
/* The number of the typing `type`, against which the value beside it was
 * checked; the one in `*kept`, where that still stands, and `*kept` is set to
 * it (NULL: nothing is kept). */
uint64_t space_type_stamps_written(Space *s, Atom *type, uint64_t *kept);
/* The number of what has the typing `left` and the typing `right`, too;
 * UNREAD where the two do not unify. */
uint64_t space_type_stamps_both(Space *s, Arena *a, uint64_t left,
                                uint64_t right);
/* Whether `type` names %Undefined% anywhere. */
bool space_type_names_undefined(const Atom *type);
/* The number of the typings of `application`, a symbol applied to values,
 * where argument i stands for an expression of the typing written[i]; UNREAD
 * where none of them is valid, too. */
uint64_t space_type_stamps_application(Space *s, Arena *a, Atom *application,
                                       const uint64_t *written);
/* 1 where one of `atom`'s held typings unifies with `type`, 0 where none
 * does, -1 where the store does not hold them all.  The typings are those
 * that `atom` has under the typing `written`. */
int space_type_stamps_unifies(Space *s, Arena *a, Atom *atom, uint64_t written,
                              Atom *type);
/* `range` under the unifier of the one typing of `atom`, under `written`,
 * that unifies with `formal`: 1 with *instance and its number set, 0 where
 * none or several fit, -1 where the store does not hold all its typings.
 * Kept per typing state, whose variables, if it has any, the instance has
 * for itself. */
int space_type_stamps_instance(Space *s, Arena *a, Atom *atom, uint64_t written,
                               Atom *formal, Atom *range, Atom **instance,
                               uint64_t *number);
/* The types get_atom_types answers for this incarnation of `atom`, under
 * `written`, borrowed until the store next records or clears, and their
 * number; -1 where it does not hold them all.  Typings with variables are an
 * instance of them in `a`, whose variables are the caller's own. */
int space_type_stamps_types(Space *s, Arena *a, Atom *atom, uint64_t written,
                            Atom *const **types);
/* Carry `from`'s kept typings onto `to`, a same-shaped copy, where they were
 * kept under one of `sources`' current incarnations. */
void space_type_stamps_transfer(Space *s, const Atom *from, Atom *to,
                                const Arena *const *sources,
                                size_t source_count);

typedef struct {
    uint64_t indexed_lookups;
    uint64_t indexed_occurrences_examined;
    uint64_t full_space_occurrences_examined;
} SpaceDeclaredTypeLookupCost;

/* The costed form is observationally identical and lets focused clients
 * prove which lookup path they used.  Counts accumulate into `cost`. */
uint32_t space_get_declared_types_costed(
    Space *s, Arena *a, Atom *subject, Atom ***out_types, SpaceDeclaredTypeLookupCost *cost);
uint32_t space_declared_types_costed(
    Space *space, SpaceTypeReading reading, Arena *a, Atom *subject, Atom ***out_types,
    SpaceDeclaredTypeLookupCost *cost);

/* Optional logical-step budget for callers that must distinguish a complete
   type set from a prefix.  Ordinary HE inference keeps using the unbudgeted
   API above; Prime threads one instance through the complete inference tree. */
typedef struct CettaTypeInferenceBudget {
    /* Optional bound for partial producers reached during inference. Structural
       traversal itself is total over the finite input and only contributes to
       `work_steps_observed`. */
    bool steps_limited;
    uint64_t steps_remaining;
    uint64_t steps_spent;
    uint64_t work_steps_observed;
    uint32_t type_capacity;
    uint32_t max_depth_observed;
    bool complete;
    bool type_capacity_exhausted;
    bool evaluator_stack_exhausted;
    bool evaluator_capacity_exhausted;
    bool allow_marked_user_type_functions;
} CettaTypeInferenceBudget;

uint32_t get_atom_types_budgeted(Space *s, Arena *a, Atom *atom,
                                 Atom ***out_types,
                                 CettaTypeInferenceBudget *budget);
/* Same engine, but ignores an expression subject's own top-level (: term T)
   declaration. Used to audit a declaration against its structural derivation. */
uint32_t get_atom_types_structural(Space *s, Arena *a, Atom *atom,
                                   Atom ***out_types);
uint32_t get_atom_types_structural_budgeted(
    Space *s, Arena *a, Atom *atom, Atom ***out_types,
    CettaTypeInferenceBudget *budget);


void registry_storage_census(const Registry *registry, CettaStorageCensus *census);
/* Immediate rule reads use the caller's Space. */
static inline bool space_head_may_have_extended_rules(
        Space *space, SymbolId head, unsigned admitted_forms) {
    if (!space || !(admitted_forms & (CETTA_RULE_SYNTAX_DIRECTIONAL |
                                     CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS)))
        return false;
    if ((admitted_forms & CETTA_RULE_SYNTAX_DIRECTIONAL) &&
        space_directional_rules_may_match_known_head(space, head))
        return true;
    return __builtin_expect(
               atomic_load_explicit(&cetta_space_global_equational_epoch,
                                    memory_order_relaxed) != 0u,
               0) &&
           space_may_have_equational_aliases(space) &&
           space_head_has_alias_rules_slow(space, head, admitted_forms);
}

static inline bool space_head_may_have_rules(
        Space *space, SymbolId head, unsigned admitted_forms) {
    return space_equations_may_match_known_head(space, head) ||
           space_head_may_have_extended_rules(space, head, admitted_forms);
}

static inline bool space_occurrence_may_be_definition(
        const Space *space, CettaIndex index, bool own_only) {
    return space && (own_only ? space_occurrence_may_be_rule(space, index)
                              : space_view_occurrence_may_be_rule(space, index));
}

/* Presence is conservative (an open declaration may match). The value
 * query reads the actual (:< type super) occurrences, including imports. */
bool space_declares_subtypes(const Space *space);
uint32_t space_direct_supertypes(Space *space, Arena *a, Atom *type, Atom ***out);

#endif /* CETTA_SPACE_H */
