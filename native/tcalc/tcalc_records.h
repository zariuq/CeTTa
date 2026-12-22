/* tcalc_records.h - the records the tcalc core keeps.  Private to the core
 * (tcalc_core.c) and to the generated list functions (tcalc_lists.generated.h). */
#ifndef CETTA_TCALC_RECORDS_H
#define CETTA_TCALC_RECORDS_H

#include "tcalc_core.h"

/* One term of the table.  The kind is a TcKind (tcalc_core.h). */
typedef struct {
    uint8_t kind;
    uint8_t ground;   /* mentions no local and no unknown                       */
    uint8_t binder_flags; /* memoized by the binder walk, cleared on ID reuse */
    uint8_t binding;      /* contains a native binding form */
    uint32_t length;  /* expression: items; symbol, string: bytes              */
    uint32_t start;   /* expression: first item; symbol, string: first byte    */
    uint32_t loose;   /* low word of the cached loose de Bruijn range */
    int64_t value;    /* scalar payload, or first item and weak parent in an expression */
    uint32_t head;    /* expression starting with a symbol: that symbol, else 0 */
    /* The interning index keeps the hash itself. An open expression
     * with a binder summary reuses this word for possible loose slots. */
    uint32_t hash;
} TcNode;

enum { TC_RECYCLED_NODE = UINT8_MAX };

/* An expression has no scalar payload. Keep its first item in the
 * high word and its weak first parent in the low word. Use unsigned
 * arithmetic for the layout and convert within the signed range. */
static inline int64_t tc_expression_word(TcTerm first, TcTerm parent) {
    uint64_t bits = ((uint64_t)first << 32) | parent;
    return bits <= INT64_MAX ? (int64_t)bits : -1 - (int64_t)(UINT64_MAX - bits);
}

static inline TcTerm tc_expression_label(int64_t word) {
    return (TcTerm)((uint64_t)word >> 32);
}

struct TcTerms {
    TcNode *node;
    size_t nodes, node_cap, live;
    TcTerm recycled;
    uint32_t *item;
    size_t items, item_cap;
    char *byte;
    size_t bytes, byte_cap;
    uint64_t *slot; /* high half is hash, low half is term id */
    size_t slots, indexed;
    uint32_t *seen;
    TcTerm *seen_value;
    size_t seen_cap;
    uint32_t walk;
    TcTerm *decided;
    size_t decided_len, decided_cap;
    /* Presentation trees are outside the interning and equality tables. */
    uint32_t *spelling; size_t spelling_cap;
    uint32_t *labels; size_t labels_len, labels_cap;
    bool failed;
    bool measure;
    bool has_binding;
    uint64_t hits, misses, probes, max_probe, comparisons, collections, copied_bytes;
    uint64_t parent_hits, parent_inserts;
};

/* Equal tuples choose the same child. Its first parent can be indexed in
 * the child itself; further parents go through the regular content table. */
static inline TcTerm tc_parent_anchor(const TcTerms *t, const TcTerm *items, uint32_t n) {
    TcTerm largest = 0;
    for (uint32_t i = 0; i < n; ++i) if (items[i] > largest) largest = items[i];
    return t->node[largest].kind == TC_EXPRESSION ? largest : 0;
}

/* A closed instance of an expression template, with every item already
 * validated. The known head can be carried from the template. */
TcTerm tc_ground_expression(TcTerms *terms, TcTerm head, const TcTerm *items, uint32_t count);

/* The compiled dispatcher selects rules by authored ID. */
bool tc_program_add_ordered_rule(TcProgram *program, const TcRule *rule);

/* For programs read by tc_read_program_for_rule_comparison, the first
 * occurrence with the same sorts, direction, terms and ordered premises. */
uint32_t tc_program_rule_alpha_class(const TcProgram *program, size_t index);

/* A rule as the program keeps it: its terms are consecutive in the program's
 * term list, in the order take, read, tell (two per equation), make, and its
 * checks are consecutive in the program's check list. Exploration programs
 * number locals by first appearance for comparison up to renaming. */
typedef struct {
    uint32_t name;    /* offset of the name in the program's name bytes */
    uint32_t terms;   /* first term */
    uint32_t checks;  /* first check */
    uint32_t takes, reads, tells, check_count, makes, locals;
    uint32_t same;    /* first interchangeable firing, distinct for contextual rules */
    bool contextual;
    TcDirection direction;
    TcTerm sort, target_sort;
    uint32_t products;    /* display labels indexed by make position */
} TcStoredRule;

/* A borrowed view of the declarations, separate from the term table they
 * are interpreted in. */
typedef struct {
    const TcStoredRule *rule; size_t rules;
    const TcTerm *term; size_t terms;
    const uint64_t *check; size_t checks;
    const char *name;
    const struct FlatPlan *prepared; size_t prepared_count;
    const uint32_t *plan; size_t plan_len;
    const TcTerm *halt; size_t halts;
    const TcContextPort *port; size_t ports;
    const TcCollectionLaw *collection; size_t collections;
    const TcConstructor *constructor; size_t constructors;
    TcCancellation cancellation;
    TcTerm object_signature; /* zero for a partial signature */
    bool contextual;
    bool equations;
    bool binding_free;          /* closed under the initial terms and all rule products */
    const TcTerm *relation; size_t relations;
    TcTerm displayed; uint32_t spelling;  /* presentation of the selected occurrence */
    TcTerm proof_assumptions;  /* local premises of the current open proof */
    const struct TcJudgmentPremises *judgments; /* scoped calls, or the children selected for replay */
    bool reading_witness; /* an intermediate term cannot extend the caller's free context */
    TcTerm question_input, question_output; /* free atoms available in this question */
    TcTerm proof_suggestions;  /* closed candidates available only during search */
    bool proof_alternatives;   /* retain the distinct proofs of a returned statement */
    bool proof_occurrences;    /* label each replayed edge with its typed instance */
    bool proof_selections;     /* describe explicit choices by their original member positions */
    TcTerm proof_constructors; /* also retain the ordered fields at these heads */
    size_t proof_rank;         /* zero leaves internal proof exploration unbounded */
    const struct TcReplayIndex *replay_index;
    const struct TcFormationTable *formed; /* closed formation facts of one proof replay */
    const uint8_t *carrier_free; size_t carrier_free_count; /* closed syntax without a built-in collection */
} ProgramView;

ProgramView tc_program_view(const TcProgram *program);
bool tc_program_declare_objects(TcProgram *program, TcTerm signature);

/* A state: a bag of atoms (tcalc_store.c, the table of states). */
typedef struct {
    uint64_t hash;        /* its identity hash                                      */
    uint64_t sum;         /* the sum of its atoms of fixed terms' hashes, a copy
                             counted each time                                       */
    uint32_t atoms;       /* its atoms of fixed terms: a map (run, atom) -> copies  */
    uint32_t size;        /* its atoms, copies counted                              */
    uint32_t loose, looses;  /* its atoms with unknowns, canonical: in the loose pool */
    uint32_t spellings;      /* presentation only, outside the state key */
    uint32_t unknowns;    /* the unknowns they mention: 0 .. unknowns-1             */
    uint32_t parent;      /* the state it was made from, UINT32_MAX none            */
    uint32_t diff, diffs; /* its atoms of fixed terms changed from the parent's: the
                             diffs (atom, copies added) pairs from word diff of the
                             diff pool                                              */
} TcState;

/* A match at a state: a rule and the occurrences it selects for its take and
 * read patterns; whether it is admitted on its own, and then the state its
 * firing reaches on its own.  Each match is met once, as the interpretation
 * counts matches (TcMatches). */
typedef struct {
    uint32_t rule;
    uint32_t start;       /* its selection in the selection pool: takes, then reads */
    uint32_t successor;   /* state index, when alone */
    uint32_t firing;      /* its entry among the firings met (step one), or UINT32_MAX */
    bool alone;           /* admitted on its own: its checks hold at its own information */
} TcMember;

#endif
