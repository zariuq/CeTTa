/* Verify `space_match_scan_step` and `space_match_scan_incompletion` keep
 * distinct cursor failure causes (`INVALIDATED`, `CAPACITY`, `INCOMPLETE`)
 * pairwise distinct (matching `Cursor.PollingOf` and `Polling.FailureViews`). */
#include "space_match_scan.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    /* 1. All 6 SpaceOccurrenceCursorStep values map faithfully. */
    assert(space_match_scan_step(SPACE_OCCURRENCE_CURSOR_ITEM)        == SPACE_MATCH_SCAN_OCCURRENCE);
    assert(space_match_scan_step(SPACE_OCCURRENCE_CURSOR_END)         == SPACE_MATCH_SCAN_END);
    assert(space_match_scan_step(SPACE_OCCURRENCE_CURSOR_PROGRESS)    == SPACE_MATCH_SCAN_WAITS);
    assert(space_match_scan_step(SPACE_OCCURRENCE_CURSOR_INVALIDATED) == SPACE_MATCH_SCAN_INVALIDATED);
    assert(space_match_scan_step(SPACE_OCCURRENCE_CURSOR_CAPACITY)    == SPACE_MATCH_SCAN_CAPACITY);
    assert(space_match_scan_step(SPACE_OCCURRENCE_CURSOR_INCOMPLETE)  == SPACE_MATCH_SCAN_INCOMPLETE);

    /* 2. The three failure causes are pairwise distinct. */
    SpaceMatchScanStep inv = space_match_scan_step(SPACE_OCCURRENCE_CURSOR_INVALIDATED);
    SpaceMatchScanStep cap = space_match_scan_step(SPACE_OCCURRENCE_CURSOR_CAPACITY);
    SpaceMatchScanStep inc = space_match_scan_step(SPACE_OCCURRENCE_CURSOR_INCOMPLETE);
    assert(inv != cap && inv != inc && cap != inc);

    /* 3. Evaluator completion mapping keeps all three causes distinct. */
    CettaEvalCompletion c_inv = space_match_scan_incompletion(inv);
    CettaEvalCompletion c_cap = space_match_scan_incompletion(cap);
    CettaEvalCompletion c_inc = space_match_scan_incompletion(inc);
    assert(c_inv == CETTA_EVAL_INCOMPLETE_INVALIDATED);
    assert(c_cap == CETTA_EVAL_INCOMPLETE_CAPACITY);
    assert(c_inc == CETTA_EVAL_INCOMPLETE_HOST_FAILURE);
    assert(space_match_scan_incompletion(SPACE_MATCH_SCAN_FAILED) == CETTA_EVAL_INCOMPLETE_CAPACITY);
    assert(space_match_scan_incompletion(SPACE_MATCH_SCAN_WAITS)  == CETTA_EVAL_INCOMPLETE_SUSPENDED);
    assert(c_inv != c_cap && c_inv != c_inc && c_cap != c_inc);

    puts("SPACE_MATCH_SCAN_CAUSES_PASSED");
    return 0;
}
