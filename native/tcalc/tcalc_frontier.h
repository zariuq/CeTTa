#ifndef CETTA_TCALC_FRONTIER_H
#define CETTA_TCALC_FRONTIER_H

#include "tcalc_calls.h"

/* An optional index on a borrowed source. The reader may consume up to
 * limit consecutive occurrences whose outer constructors are refuted in
 * the supplied world. Zero asks for an ordinary read. */
typedef size_t (*TcSkipOccurrences)(void *cursor, const tr_state *world,
                                    tr_term pattern, size_t limit);
void tc_query_use_index(tc_query_cursor *cursor, TcSkipOccurrences skip);

/* Equal outputs may have different typing requirements on a caller's
 * names. A history is never removed from the evidence array. */
typedef enum { TC_HISTORY_KEEP, TC_HISTORY_REPLACE, TC_HISTORY_DISTINCT,
               TC_HISTORY_EXHAUSTED } TcHistoryChoice;
typedef TcHistoryChoice (*TcCompareHistories)(const tc_call_evidence *history,
    size_t old, size_t next, bool shared_names, size_t *work, const void *data);
void tc_query_compare_histories(tc_query_cursor *cursor, TcCompareHistories compare);

uint32_t tc_rigid_stored_head(const tr_ctx *ctx, tr_term label);
bool tc_rigid_read_head(const tr_state *world, tr_term pattern, uint32_t *head);

#endif
