#ifndef CETTA_TCALC_FRONTIER_H
#define CETTA_TCALC_FRONTIER_H

#include "tcalc_calls.h"
#include "tcalc_core.h"

/* Compute an operand domain once at its suspended choice. A zero domain
 * means some required input is still open. The grammar still owns the
 * rank, including slots which are empty at this domain. */
typedef struct {
    tr_verdict (*domain)(void *data, size_t rule, const tr_state *world,
                         const tr_term *locals, uint32_t before, size_t *work, TcTerm *sort);
    tr_verdict (*at)(void *data, size_t index, TcTerm sort, bool contextual,
                     size_t *work, tr_term *closed);
} TcArgumentStream;
/* With TR_NONE, enumerate operands for all endpoints of a listing. */
bool tc_query_enumerate_arguments(tc_query_cursor *cursor, tr_term target,
                                  TcArgumentStream source, void *data);

/* Enumerate the representations of a closed input seen by one open
 * pattern. A null cursor on admission means ordinary structural matching.
 * The view proposes bindings. Only the original input can enter a proof. */
typedef struct {
    void *data;
    tr_verdict (*next)(void *data, tr_term pattern, tr_term input, size_t *work,
                       void **cursor, tr_term *view);
    void (*close)(void *cursor);
    tr_verdict (*normalize)(void *data, tr_term *value, size_t *work);
    uint32_t computation;
    /* Check the endpoints of an already checked computation against
     * the caller without moving any address inside its proof. */
    tr_verdict (*answers)(void *data, tr_term request, const tc_call_evidence *reply, size_t *work);
    /* In a schematic question, distinct inputs can still coincide at
     * an instance. Check stability on the resolved operands. */
    tr_verdict (*apart)(void *data, tr_term left, tr_term right, size_t *work);
    /* At a binding site the caller and premise can spell a sort
     * differently. Neither spelling changes the terms in the proof. */
    bool (*same_sort)(void *data, tr_term left, tr_term right);
} TcInputViews;

void tc_query_input_views(tc_query_cursor *cursor, TcInputViews views);
tr_verdict tc_replay_with_views(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                const tc_call_evidence *nodes, size_t count,
                                const tc_assumption *context, size_t ncontext,
                                const tc_call_provider *providers, size_t nproviders,
                                tc_check_computation computed, void *data, size_t *work,
                                const tc_replay_observer *observer, TcInputViews views);

/* An optional index on a borrowed source. The reader may consume up to
 * limit consecutive occurrences whose outer constructors are refuted in
 * the supplied world. Zero asks for an ordinary read. */
typedef size_t (*TcSkipOccurrences)(void *cursor, const tr_state *world,
                                    tr_term pattern, size_t limit);
void tc_query_use_index(tc_query_cursor *cursor, TcSkipOccurrences skip);

/* Index only a rigid constructor whose identity is preserved by
 * comparison in this world. Other heads take the ordinary read path. */
uint32_t tc_rigid_stored_head(const tr_ctx *ctx, tr_term label);
bool tc_rigid_read_head(const tr_state *world, tr_term pattern, uint32_t *head);

#endif
