#ifndef CETTA_TCALC_FRONTIER_H
#define CETTA_TCALC_FRONTIER_H

#include "tcalc_calls.h"

/* An optional index on a borrowed source. The reader may consume up to
 * limit consecutive occurrences whose outer constructors are refuted in
 * the supplied world. Zero asks for an ordinary read. */
typedef size_t (*TcSkipOccurrences)(void *cursor, const tr_state *world,
                                    tr_term pattern, size_t limit);
void tc_query_use_index(tc_query_cursor *cursor, TcSkipOccurrences skip);

/* A producer joins a class only after its sequent has been checked
 * in the caller's scope. tc_call_formation supplies that judgment. */
uint32_t tc_rigid_stored_head(const tr_ctx *ctx, tr_term label);
bool tc_rigid_read_head(const tr_state *world, tr_term pattern, uint32_t *head);

#endif
