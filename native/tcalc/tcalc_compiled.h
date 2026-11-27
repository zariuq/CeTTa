#ifndef CETTA_TCALC_COMPILED_H
#define CETTA_TCALC_COMPILED_H

#include "tcalc_binder.h"

typedef struct TcCompiled TcCompiled;

TcCompiled *tc_compiled_new(uint32_t spaces, uint32_t work, uint32_t retained);
void tc_compiled_free(TcCompiled *session);
TcTerms *tc_compiled_terms(TcCompiled *session);
TcTerm tc_compiled_placement(TcCompiled *session, uint32_t space, TcTerm term);

/* The first take is in the work space. Persistent occurrences can be read
 * and made. The declaration boundary owns every other space. */
bool tc_compiled_rule(TcCompiled *session, const TcRule *rule, TcAsk ask, uint32_t fresh);
bool tc_compiled_seal(TcCompiled *session);

bool tc_compiled_begin(TcCompiled *session);
void tc_compiled_end(TcCompiled *session, bool accepted);
bool tc_compiled_put(TcCompiled *session, uint32_t space, TcTerm term);
TcDecision tc_compiled_step(TcCompiled *session);
bool tc_compiled_run(TcCompiled *session, size_t budget, size_t *committed);

size_t tc_compiled_count(const TcCompiled *session, uint32_t space);
size_t tc_compiled_rule_count(const TcCompiled *session);
uint64_t tc_compiled_epoch(const TcCompiled *session);
TcTerm tc_compiled_at(TcCompiled *session, uint32_t space, size_t index);
TcTerm tc_compiled_find(TcCompiled *session, uint32_t space, TcTerm head, TcTerm first);
size_t tc_compiled_count_head(TcCompiled *session, uint32_t space, TcTerm head);
TcTerm tc_compiled_at_head(TcCompiled *session, uint32_t space, TcTerm head, size_t index);
const char *tc_compiled_last_rule(const TcCompiled *session);

#endif
