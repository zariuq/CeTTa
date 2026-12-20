/* rc_hole_ledger.h - kernel-agnostic hole-hypothesis ledger for rulec-compiled kernels.
 *
 * Records typed hole hypotheses introduced by incomplete proofs across any kernel
 * (Megalodon admit/aby/Admitted, HOL Light proof-less theorems, Lean sorryAx,
 * incomplete Metamath/MM0 proofs) and resolves transitive (axioms, open holes)
 * dependencies as holes are filled, upgrading dependents without rechecking.
 *
 * Contains zero language-specific code.
 */
#ifndef RC_HOLE_LEDGER_H
#define RC_HOLE_LEDGER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct {
    void *(*alloc)(size_t size);
    void *(*realloc)(void *ptr, size_t size);
    void (*free)(void *ptr);
} RcHoleAlloc;

typedef enum {
    RC_HOLE_OPEN = 0,
    RC_HOLE_FILLED = 1,
} RcHoleStatus;

typedef struct {
    uint32_t hole_id;             /* 0-based ledger position */
    uint32_t name_id;             /* kernel-assigned name id (0 if unused) */
    const char *name;             /* stable hole name, e.g. "<owner>.hole.<index>" */
    const char *owner;            /* owning theorem name */
    uint32_t owner_id;            /* owning theorem kernel id */
    uint32_t index;               /* 0-based index within owner (elaboration order) */
    uint64_t line;                /* source line of the hole step */
    const char *kind;             /* e.g. "admit", "aby", "sorry", "mk_thm" */
    const char *statement;        /* closed proposition statement (universal closure) */
    const char *const *hints;     /* named hint facts, if any */
    uint32_t hint_count;
    RcHoleStatus status;
    /* Dependencies of the proof that filled this hole (empty while open). */
    const uint32_t *fill_axioms;
    uint32_t fill_axiom_count;
    const uint32_t *fill_holes;
    uint32_t fill_hole_count;
} RcHoleView;

typedef struct RcHoleLedger RcHoleLedger;

/* Create a hole ledger; pass NULL for default stdlib malloc/realloc/free. */
RcHoleLedger *rc_hole_ledger_new(const RcHoleAlloc *alloc);
void rc_hole_ledger_free(RcHoleLedger *l);

uint32_t rc_hole_ledger_len(const RcHoleLedger *l);
uint32_t rc_hole_ledger_open_count(const RcHoleLedger *l);
uint32_t rc_hole_ledger_filled_count(const RcHoleLedger *l);

/* Record a new open hole hypothesis.  Returns false on OOM or duplicate name/name_id. */
bool rc_hole_ledger_add(RcHoleLedger *l, uint32_t name_id, const char *name,
                        const char *owner, uint32_t owner_id, uint32_t index,
                        uint64_t line, const char *kind, const char *statement,
                        const char *const *hints, uint32_t hint_count,
                        uint32_t *out_hole_id);

/* Read hole metadata; pointers remain valid until the ledger mutates or is freed. */
bool rc_hole_ledger_get(const RcHoleLedger *l, uint32_t hole_id, RcHoleView *out);
bool rc_hole_ledger_find_by_name_id(const RcHoleLedger *l, uint32_t name_id,
                                    uint32_t *out_hole_id);
bool rc_hole_ledger_find_by_name(const RcHoleLedger *l, const char *name,
                                 uint32_t *out_hole_id);

/* Mark an open hole as filled with a proof whose transitive dependencies are
 * (fill_axioms, fill_holes).  Refuses invalid ids, already-filled holes, and
 * cyclic fills (where hole_id is reachable from fill_holes through filled holes). */
bool rc_hole_ledger_fill(RcHoleLedger *l, uint32_t hole_id,
                         const uint32_t *fill_axioms, uint32_t fill_axiom_count,
                         const uint32_t *fill_holes, uint32_t fill_hole_count);

/* Resolve a theorem's recorded (base_axioms, base_holes) against the current
 * open/filled status of holes in the ledger, expanding filled holes transitively
 * without rechecking the theorem.  Outputs are sorted, unique arrays owned by
 * the caller and released with rc_hole_ledger_free_buf(). */
bool rc_hole_ledger_resolve(const RcHoleLedger *l,
                            const uint32_t *base_axioms, uint32_t base_axiom_count,
                            const uint32_t *base_holes, uint32_t base_hole_count,
                            uint32_t **out_axioms, uint32_t *out_axiom_count,
                            uint32_t **out_open_holes, uint32_t *out_open_hole_count);

void rc_hole_ledger_free_buf(const RcHoleLedger *l, void *buf);

#endif /* RC_HOLE_LEDGER_H */
