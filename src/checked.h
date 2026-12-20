/* checked.h - checked execution: pairs of routes run in step and compared.
 *
 * An entry of the registry (lib/checked_routes.data) is a pair of routes that compute the same
 * observations: a fast route and a reference route, the schema by which their observations are
 * compared and the points at which they are observed.  One switch chooses which routes each
 * entry runs.  It is read once, at start-up, from the environment and then from the command line:
 *
 *   CETTA_CHECK=SPEC  or  --check SPEC
 *   SPEC    = SETTING{,SETTING}      read left to right, a later setting overriding an earlier one
 *   SETTING = MODE | ENTRY=MODE      a bare MODE sets every entry that admits it
 *   MODE    = fast | reference | checked | sampled:N
 *   A named kernel also admits checked:ENGINE+ENGINE. Each side
 *   consumes the same document. Only validated observations count.
 *
 * fast and reference run one route alone; checked runs both at every observation point and
 * compares them under the entry's schema; sampled:N does so at one point in N (the first, then
 * every N-th).  Unset, every entry runs as built, in its default mode.  An unknown entry or mode,
 * or a mode the entry does not admit, is refused with the spellings there are.
 *
 * A site reads its entry with one byte load and a branch not taken (CETTA_CHECK_ACTIVE), and with
 * nothing at all in a build with CETTA_CHECKED_EXECUTION_OFF, where every entry runs as built.
 * Each entry keeps its own reaction to a disagreement (a kernel aborts, the transform step
 * answers its error value, tcalc flags its outcome), so the outputs of a run are those of its
 * routes.  The verdicts are counted, agree, disagree, or not covered by cause, which is never
 * agreement, and are written only to CETTA_CHECK_REPORT=FILE.
 */
#ifndef CETTA_CHECKED_H
#define CETTA_CHECKED_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

#include "generated/checked_routes.generated.h"

typedef enum {
    CETTA_CHECK_VERDICT_AGREE,
    CETTA_CHECK_VERDICT_DISAGREE,
    CETTA_CHECK_VERDICT_UNCOVERED,
} CettaCheckVerdict;

/* An explicit pair answers through its first engine. AUTO in the
 * comparison field means the caller selected a single engine. */
typedef struct {
    CettaProofEngine primary;
    CettaProofEngine compare;
} CettaProofEngines;

const char *cetta_proof_engine_name(CettaProofEngine engine);
bool cetta_proof_engine_parse(const char *text, CettaProofEngine *engine);
CettaProofEngine cetta_proof_engine_default(CettaCheckRoute route);
/* An explicit choice of the built-in mode is still a choice. */
bool cetta_check_requested(CettaCheckRoute route);
CettaProofEngines cetta_check_engines(CettaCheckRoute route);
bool cetta_proof_select(CettaCheckRoute route, CettaProofEngine requested,
                        CettaProofEngines *selection, FILE *err);

/* Each entry's state: 0 while it runs as built, else 1 + the mode it runs in.  Set at start-up
 * and only read afterwards. */
extern uint8_t cetta_check_state[CETTA_CHECK_ROUTE_COUNT];

#ifdef CETTA_CHECKED_EXECUTION_OFF
#define CETTA_CHECK_ACTIVE(route) 0
#else
#define CETTA_CHECK_ACTIVE(route) __builtin_expect(cetta_check_state[(route)] != 0u, 0)
#endif

/* The mode the entry runs in. */
CettaCheckMode cetta_check_mode(CettaCheckRoute route);
/* Whether the observation met now is compared: always when checked, at one in N when sampled:N
 * (the first, then every N-th), never otherwise. */
bool cetta_check_sample(CettaCheckRoute route);
/* N when the entry runs sampled:N, 1 when checked, 0 when it runs one route alone. */
uint32_t cetta_check_period(CettaCheckRoute route);
const char *cetta_check_route_spelling(CettaCheckRoute route);

/* Verdicts at an observation point of an active entry.  A disagreement of an entry whose reaction
 * is to abort writes the report before the caller aborts. */
void cetta_check_count(CettaCheckRoute route, CettaCheckPoint point, CettaCheckVerdict verdict,
                       CettaCheckCause cause, uint64_t count);
static inline void cetta_check_agree(CettaCheckRoute route, CettaCheckPoint point) {
    cetta_check_count(route, point, CETTA_CHECK_VERDICT_AGREE, CETTA_CHECK_CAUSE_COUNT, 1u);
}
static inline void cetta_check_disagree(CettaCheckRoute route, CettaCheckPoint point) {
    cetta_check_count(route, point, CETTA_CHECK_VERDICT_DISAGREE, CETTA_CHECK_CAUSE_COUNT, 1u);
}
static inline void cetta_check_uncovered(CettaCheckRoute route, CettaCheckPoint point,
                                         CettaCheckCause cause) {
    cetta_check_count(route, point, CETTA_CHECK_VERDICT_UNCOVERED, cause, 1u);
}

/* Applies SPEC on top of the settings so far; `source` names it in a refusal (CETTA_CHECK or
 * --check).  False, with the reason written to `err`, when SPEC is refused: then nothing of it is
 * applied.  The constructor of this module applies CETTA_CHECK and exits with status 2 when it is
 * refused, so every program linking it is covered; a program's --check calls this. */
bool cetta_check_configure(const char *spec, const char *source, FILE *err);

/* Writes the counts of the active entries to CETTA_CHECK_REPORT, once: at exit, or before an
 * abort.  Nothing when CETTA_CHECK_REPORT is unset or no entry is active. */
void cetta_check_report(void);

#endif
