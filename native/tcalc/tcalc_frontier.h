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
bool tc_query_enumerate_arguments(tc_query_cursor *cursor, tr_term target,
                                  TcArgumentStream source, void *data);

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
