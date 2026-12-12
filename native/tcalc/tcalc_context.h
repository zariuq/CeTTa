#ifndef CETTA_TCALC_CONTEXT_H
#define CETTA_TCALC_CONTEXT_H

#include "tcalc_core.h"
#include "tcalc_formation.h"
#include "tcalc_records.h"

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
                                    bool *keeps_bindings);

typedef struct { TcTerm source, target; } TcEndpointSorts;

/* A contextual reader can receive the sorts instantiated by the selected
 * substitution. They are available during its commit callback. */
TcDecision tc_find_firings_in_view(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                   const TcInterpretation *how, const TcStoreOps *ops,
                                   bool premises, uint64_t *count, uint64_t *remaining,
                                   TcEndpointSorts *instance_sorts);
TcDecision tc_contract_at_in_view(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                  const TcInterpretation *how, TcTerm subject, const uint32_t *ports,
                                  size_t depth, TcTerm *result, uint64_t *remaining);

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
    TcTerm premises, cut;
    TcTerm sort;  /* result sort of the whole subject */
    bool formed;
    TcTerm instance;  /* contracted right side before collection normalization */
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
    TcDecision status;
    TcContextMove move[];
} TcContextMoves;
const TcContextSelector *tc_move_place(const TcContextMoves *moves, TcContextMove move);
bool tc_record_move(TcContextMoves **sequence, TcContextMove move, const TcContextSelector *place);
typedef struct TcPremiseTable TcPremiseTable;
TcDecision tc_check_relation_definition(TcTerms *terms, const ProgramView *program, TcTerm definition,
                                        uint64_t *remaining);
TcContextMoves *tc_labeled_moves_in(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm subject, TcTerm sort,
                                    bool equational, bool witness, TcPremiseTable *table,
                                    TcOpenScope scope, uint64_t *remaining);
TcContextMoves *tc_contextual_moves(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm subject, uint64_t *remaining);
TcContextMoves *tc_labeled_moves(TcTerms *terms, const ProgramView *program,
                                 const TcInterpretation *how, TcTerm subject, TcTerm sort,
                                 bool equational, bool witness, uint64_t *remaining);
TcDecision tc_prove_in_view(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                            TcGoal goal, uint64_t *remaining, FILE *out);
typedef struct TcProofCursor TcProofCursor;
typedef struct {
    TcDecision status;
    bool more;
    TcTerm value, claim;
} TcProofAnswer;
TcDecision tc_proof_cursor_open(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                TcGoal goal, TcOpenScope caller, uint64_t *remaining, TcProofCursor **result);
TcProofAnswer tc_proof_cursor_next(TcProofCursor *cursor, uint64_t *remaining);
void tc_proof_cursor_free(TcProofCursor *cursor);
TcTerm tc_close_proof_claim(TcTerms *terms, TcGoal goal, TcOpenScope scope, TcTerm witness);
bool tc_decode_proof_goal(const TcTerms *terms, TcTerm proof, TcGoal *goal);
TcDecision tc_check_proof_claim(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                TcTerm claim, uint64_t *remaining, TcTerm *reading, bool shared);
TcDecision tc_equiv_representative(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm source, TcTerm *value,
                                    uint64_t *remaining);
TcContextMoves *tc_modulo_moves(TcTerms *terms, const ProgramView *program,
                                const TcInterpretation *how, TcTerm source, uint64_t *remaining);
typedef struct {
    TcTerm *citation;
    size_t count;
} TcProofRead;

TcDecision tc_replay_move(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                          TcTerm source, TcTerm sort, TcTerm written, TcTerm target, TcTerm target_sort,
                          TcDirection direction, TcTerm label,
                          const TcContextSelector *path, size_t depth, TcTerm cut, TcTerm premises,
                          TcOpenScope scope, const TcProofRead *read, bool written_place,
                          TcTerm *edge, uint64_t *remaining);
bool tc_contextual_move(const TcContextMoves *moves, size_t index, TcTerm *value);
TcDecision tc_contextual_status(const TcContextMoves *moves);
void tc_contextual_free(TcContextMoves *moves);

#endif
