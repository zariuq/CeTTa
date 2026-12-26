#ifndef CETTA_LIBRARY_CSP_H
#define CETTA_LIBRARY_CSP_H
#include "call_outcome.h"
#include "term_equality.h"

/* Row ordinals identify subjects, even when two rows have equal menus.
 * The caller owns the family and retains its identities, equality and
 * revision while interpreting the borrowed values. A null equality
 * selects the exact atom operations of CettaAtomOrdinals. */
typedef struct {
    Atom *const *items;
    uint32_t count;
} CettaDistinctRow;
typedef struct {
    uint32_t group;
    Atom *value;
} CettaDistinctOffer;
typedef struct {
    uint32_t *groups, ngroups;
    Atom **values;
    uint32_t nvalues;
    uint8_t *supported;
} CettaDistinctProjection;
typedef enum {
    CETTA_DISTINCT_OPEN,         /* some input is undetermined */
    CETTA_DISTINCT_INTERRUPTED,  /* resource refusal, no logical result */
    CETTA_DISTINCT_ABSENT,       /* the requested pair is not offered */
    CETTA_DISTINCT_WITNESS,      /* one value per row in order */
    CETTA_DISTINCT_DOMAINS,      /* all supported offers, in input order */
    CETTA_DISTINCT_SHORTAGE,     /* fewer values than rows */
    CETTA_DISTINCT_EXCLUDED      /* other rows reserve the requested value */
} CettaDistinctStatus;

/* GROUPS and VALUES, if supplied, each have room for COUNT entries.
 * With ASK request a witness containing that offer. Without ASK,
 * supplying SUPPORTED (one byte per offer) requests all domains and
 * VALUES gives the pool occupied in every solution. Otherwise request
 * one witness. A witness depends on the selected edges and coverage of
 * the family. For SHORTAGE and EXCLUDED the named rows' complete menus
 * must lie inside the returned pool. Unnamed rows may change freely.
 * A shortage empties every domain. OPEN and INTERRUPTED give no evidence. */
CettaDistinctStatus cetta_distinct_project(const CettaTermEquality *eq,
                                            const CettaDistinctRow *rows, uint32_t count,
                                            const CettaDistinctOffer *ask,
                                            CettaDistinctProjection *out);

/* The existential observation used by asp:distinct. */
bool cetta_distinct_witness(Arena *, Atom *head, Atom **args, uint32_t nargs,
                            CettaCallOutcome *);
bool cetta_csp_call(const CettaTermEquality *, Arena *, Atom *head, Atom **args,
                    uint32_t nargs, CettaCallOutcome *);
#endif
