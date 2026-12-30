#ifndef CETTA_TCALC_CONTEXT_H
#define CETTA_TCALC_CONTEXT_H

#include "tcalc_core.h"
#include "tcalc_formation.h"
#include "tcalc_records.h"

/* Replay follows a label to candidate instances in declaration order.
 * Each entry holds an index plus one. Zero terminates a chain. The label
 * bytes, direction and actual premise checks remain authoritative. */
typedef struct TcReplayIndex {
    uint32_t *head, *next;
    size_t mask;
} TcReplayIndex;

size_t tc_replay_bucket(const char *text, size_t length, size_t mask);

/* Apply one rule to the part of SUBJECT selected by PORTS. Ports name a
 * constructor's arguments, starting at zero. The only port of a native
 * abstraction opens its body. The empty path names the subject itself.
 *
 * Read the part as a store with one occurrence. On admission, fill its
 * context with the one produced atom. The enclosing term is a value:
 * neither it nor its other occurrences are edited in place. When several
 * decompositions are enabled, use the contextual move enumeration. */
TcDecision tc_contract_at(TcProgram *program, uint32_t rule, const TcInterpretation *how,
                          TcTerm subject, const uint32_t *ports, size_t depth,
                          TcTerm *result, uint64_t *remaining);

/* A contextual rule can resolve a read as an ordered premise. The proposal
 * cursor supplies grounded conclusions to the same scoped matcher. */
TcStoreStatus tc_open_firing_cursor(const TcStoreOps *ops, TcTerms *terms, TcTerm pattern,
                                    bool premises, uint32_t index, void **cursor, uint64_t *remaining,
                                    bool *keeps_bindings, TcTerm later);

typedef struct { TcTerm source, target; } TcEndpointSorts;

/* The same substitution supplies sorts and binder occurrences to the
 * contextual reader. Only the sorts participate in formation. */
typedef struct {
    TcEndpointSorts sorts;
    bool instantiate;
    TcTerm place;        /* the sort of the place, where the left side can leave the sort of the law open */
    uint32_t input_names, output_names;
    uint32_t port_names; /* ordered premise uses in this firing */
    /* A store which explores alternatives supplies the entry ledger.
     * The result belongs to this successor alone. */
    bool branching;
    uint64_t input_issued, output_issued;
} TcFiringImage;

/* A firing with premises can stop where a premise may get another answer,
 * and go on from there. The core gives the values found so far as words. The
 * keeper adds what each earlier pattern met. A premise that was only checked
 * matched nothing. */
typedef struct { TcOccurrence at; TcTerm atom; bool matched; } TcMetAtom;
typedef struct {
    const uint32_t *value; size_t values;
    const TcMetAtom *met; uint32_t leg;
} TcFiringPoint;
bool tc_firing_kept(const TcStoreOps *ops);
bool tc_keep_firing(const TcStoreOps *ops, const uint32_t *value, size_t values);

TcDecision tc_find_firings_in_view(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                   const TcInterpretation *how, const TcStoreOps *ops,
                                   bool premises, uint64_t *count, uint64_t *remaining,
                                   TcFiringImage *image);
TcDecision tc_continue_firing(TcTerms *terms, const ProgramView *program, uint32_t rule,
                              const TcInterpretation *how, const TcStoreOps *ops, TcFiringPoint from,
                              uint64_t *count, uint64_t *remaining, TcFiringImage *image);
TcDecision tc_contract_definition(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                  const TcInterpretation *how, TcTerm subject, TcOpenScope scope,
                                  TcTerm *result, uint64_t *remaining);
TcDecision tc_contract_at_in_view(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                  const TcInterpretation *how, TcTerm subject, const uint32_t *ports,
                                  size_t depth, TcTerm *result, uint64_t *remaining);

/* Find a closed instance common to two independently scoped templates.
 * The result is a proposal for a call, never a proof of the call. */
TcDecision tc_common_input(TcTerms *terms, TcTerm input, uint32_t caller_locals,
                           TcTerm pattern, uint32_t rule_locals, TcTerm *result, uint64_t *remaining);

/* Enumerate the finite product over just the unassigned locals of a
 * request. Each occurrence of the same local receives the same term. */
TcDecision tc_suggested_input(TcTerms *terms, TcTerm input, uint32_t locals,
                              TcTerm values, uint64_t index, TcTerm *result, uint64_t *remaining);

/* An unbounded product uses a diagonal ordering. Deinterleaving the bits
 * gives a pair of ranks no larger than their joint rank. */
static inline uint64_t tc_split_rank(uint64_t *rank) {
    uint64_t first = 0, rest = 0;
    for (unsigned bit = 0; *rank; ++bit, *rank >>= 2) {
        first |= (*rank & 1) << bit;
        rest |= ((*rank >> 1) & 1) << bit;
    }
    *rank = rest;
    return first;
}

TcDecision tc_diagonal_input(TcTerms *terms, TcTerm input, TcKind kind, uint32_t locals,
                             const TcTerm *values,
                             uint64_t rank, TcTerm *result, uint64_t *remaining);

/* Search the root and parts licensed by the program's structural permissions.
 * Equal parts at different addresses are visited independently. The caller
 * can observe the replies as a set or retain their multiplicities. */
typedef struct {
    uint32_t port;
    bool keep;
} TcContextSelector;

typedef struct {
    TcTerm value;
    uint32_t rule;
    size_t place, depth;
    TcTerm premises, cut, choices;
    uint32_t premise_height;
    TcTerm sort;  /* result sort of the whole subject */
    bool formed;
    bool symmetric;  /* the recorded equation ran from value to written */
    TcTerm instance;  /* contracted right side before collection normalization */
    uint32_t spelling;
    TcTerm written; /* target before enclosing collections are normalized */
    TcTerm representative; /* source spelling for a hidden collection frame */
} TcContextMove;

/* A caller with ordered premise witnesses can select a root contraction.
 * The instance distinguishes an insertion from an unchanged set even
 * when the member already occurs. Only value is the successor state. */
TcDecision tc_contract_root(TcTerms *terms, const ProgramView *program, uint32_t rule,
                            const TcInterpretation *how, TcTerm subject, TcTerm premises,
                            TcContextMove *result, uint64_t *remaining);
typedef struct {
    size_t count, capacity;
    size_t places_count, places_capacity;
    bool witness;
    TcTerm choices;  /* optional address inside the matched collection */
    TcDecision status;
    TcContextMove move[];
} TcContextMoves;
/* A judgment-dependent step reads the occurrences of its source state.
 * A state-dependent equality may be used inside that step only. */
typedef struct TcConditions {
    struct TcJudgments *declarations;
    TcProgram *program;
    bool live;
    TcContextMoves *(*answers)(const ProgramView *, const TcInterpretation *, TcGoal,
                               const TcTerm *, size_t, uint64_t *);
} TcConditions;

bool tc_state_conditions(TcConditions *conditions, struct TcJudgments *declarations, TcProgram *program,
                         TcInterpretation *how, bool *commands);

void tc_reset_step_conditions(TcConditions *conditions);

const TcContextSelector *tc_move_place(const TcContextMoves *moves, TcContextMove move);
bool tc_record_move(TcContextMoves **sequence, TcContextMove move, const TcContextSelector *place);
typedef struct TcPremiseTable TcPremiseTable;
TcDecision tc_check_relation_definition(TcTerms *terms, const ProgramView *program, TcTerm definition,
                                        uint64_t *remaining);
TcContextMoves *tc_labeled_moves_in(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm subject, TcTerm sort,
                                    bool equational, TcPlaces places, bool witness, TcPremiseTable *table,
                                    TcOpenScope scope, const bool *only, uint64_t *remaining);
/* The firings of one request that wait at a premise. The questions it read
 * wake it, and tc_resume_firings goes on from there. AGAIN is set if the
 * rules have to be tried from the start instead. */
typedef struct TcFirings TcFirings;
TcFirings *tc_firings_new(void);
void tc_firings_clear(TcFirings *firings);
void tc_firings_free(TcFirings *firings);
bool tc_firing_waits_at(const TcFirings *firings, uint32_t firing, size_t premise);
void tc_wake_firing(TcFirings *firings, uint32_t firing, size_t premise);
bool tc_firings_generate(const TcFirings *firings);
TcContextMoves *tc_resume_firings(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                  TcFirings *firings, TcPremiseTable *table, bool witness, bool *again,
                                  uint64_t *remaining);
bool tc_typed_rewrites(const ProgramView *program);
TcDecision tc_check_applications(TcTerms *terms, const ProgramView *program,
                                  const TcInterpretation *how, TcTerm term, uint64_t *remaining);
/* Form and reduce an input occurrence before inserting it in either store. */
TcDecision tc_entry_value(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                          TcTerm atom, TcTerm *value, uint64_t *remaining);
bool tc_passive_atom(const TcTerms *terms, const ProgramView *program, TcTerm term);
TcContextMoves *tc_state_moves(TcTerms *terms, const ProgramView *program,
                               const TcInterpretation *how, TcTerm subject, uint64_t *remaining,
                               const TcTerm *atoms, size_t count);
TcContextMoves *tc_labeled_moves(TcTerms *terms, const ProgramView *program,
                                 const TcInterpretation *how, TcTerm subject, TcTerm sort,
                                 bool equational, bool witness, uint64_t *remaining);
TcDecision tc_prove_in_view(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                            TcGoal goal, uint64_t *remaining, FILE *out);
typedef struct TcProofCursor TcProofCursor;
typedef struct {
    TcDecision status;
    bool more;
    TcTerm value, claim, sort;
    uint32_t spelling;
    bool cut; /* without more work than this time it does not get further */
} TcProofAnswer;
TcDecision tc_proof_cursor_open(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                TcGoal goal, TcOpenScope caller, uint64_t *remaining, TcProofCursor **result);
/* The next result. The search goes on if none is there. A question that has
 * its turns among others goes on in each of them, however many results wait,
 * and then gives what is at hand without going on again. */
typedef enum { TC_PROOF_WHEN_NEEDED, TC_PROOF_GO_ON, TC_PROOF_AT_HAND } TcProofSearching;
TcProofAnswer tc_proof_cursor_next(TcProofCursor *cursor, TcProofSearching searching, uint64_t *remaining);
/* List the left ends of an equation with a known right end. */
TcProofAnswer tc_proof_cursor_sources(TcProofCursor *cursor, TcProofSearching searching, uint64_t *remaining);
void tc_proof_cursor_free(TcProofCursor *cursor);
TcTerm tc_close_proof_claim(TcTerms *terms, TcGoal goal, TcOpenScope scope, TcTerm witness);
TcDecision tc_form_goal(TcTerms *terms, const ProgramView *program, TcGoal *goal,
                         TcOpenScope scope, uint64_t *remaining);
bool tc_decode_proof_goal(TcTerms *terms, TcTerm proof, TcGoal *goal);
TcDecision tc_check_proof_claim(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                TcTerm claim, uint64_t *remaining, TcTerm *reading, bool shared);
TcDecision tc_equiv_representative(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm source, TcTerm *value,
                                    uint32_t *spelling, uint64_t *remaining);
TcContextMoves *tc_state_reductions(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                    TcTerm source, TcTerm sort, const TcTerm *atoms, size_t count,
                                    uint64_t *remaining);
typedef struct {
    TcTerm *citation;
    size_t count;
    const struct TcTermMemo *normalized; /* changed endpoints of checked children */
} TcProofRead;

TcDecision tc_replay_move(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                          TcTerm source, TcTerm sort, TcTerm written, TcTerm target, TcTerm target_sort,
                          TcDirection direction, TcTerm label,
                          const TcContextSelector *path, size_t depth, TcTerm cut, TcTerm choices, TcTerm premises,
                          TcOpenScope scope, const TcProofRead *read, bool written_place, TcPlaces places,
                          TcTerm *edge, uint64_t *remaining);
bool tc_contextual_move(const TcContextMoves *moves, size_t index, TcTerm *value, uint32_t *spelling);
TcDecision tc_contextual_status(const TcContextMoves *moves);
void tc_contextual_free(TcContextMoves *moves);

/* Incremental contextual run engine (observe=run / observe=final). */
typedef struct TcZipperRun TcZipperRun;

bool tc_zipper_run_eligible(const TcTerms *terms, const ProgramView *program,
                            const TcInterpretation *how);
TcZipperRun *tc_zipper_run_new(TcTerms *terms, const ProgramView *program,
                               const TcInterpretation *how);
void tc_zipper_run_free(TcZipperRun *run);
/* Advance one observe=run/final step from ground subject.
 * - TC_DECIDED_ADMITTED: *step_count > 0, *winner and *winner_spelling hold the selected successor.
 * - TC_DECIDED_DECLINED: either quiescent (*fallback == false, *step_count == 0)
 *                        or caller should fall back to reference expand (*fallback == true).
 * - TC_DECIDED_INTERRUPTED / TC_DECIDED_NO_MEMORY: budget or memory exhausted. */
TcDecision tc_zipper_run_step(TcZipperRun *run, TcTerm subject, TcSpelling subject_spelling,
                              bool rotating, uint64_t pick_turn, uint64_t *remaining,
                              bool *fallback, size_t *step_count,
                              TcTerm *winner, TcSpelling *winner_spelling);

#endif
