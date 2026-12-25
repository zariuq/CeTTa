/* mm0.h - native Metamath Zero verifier: public interface.
 *
 * A theory (Mm0Theory) is an append-only list of admitted MM0 declarations:
 * sorts, terms and definitions, axioms and theorems.  Declarations reach a
 * theory only through checked routes:
 *
 *   - mm0_load_mmb: an MMB proof file checked against its .mm0 specification
 *     (the allocation-sensitive command machine of mm0-c/mmb.md);
 *   - mm0_add_* and mm0_prove (mm0_semantic.h): declarations and proofs given
 *     as data, checked by the semantic rules of mm0.md (hypothesis, theorem
 *     application, conversion).
 *
 * A theory owns no global state, so separate theories may be used from
 * separate threads.  One theory must not be used by two threads at once.
 *
 * Every failure is reported as a status with a static reason.  A failed
 * operation leaves the theory as it was.
 */
#ifndef CETTA_MM0_H
#define CETTA_MM0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef enum {
    MM0_OK = 0,
    MM0_MALFORMED,   /* the bytes, text or data do not have the required shape */
    MM0_REFUSED,     /* well-formed, but a logical check failed */
    MM0_UNSUPPORTED, /* MM0 this verifier does not check (input/output) */
    MM0_LIMIT,       /* the caller's step budget ran out */
    MM0_NOMEM,       /* an allocation failed */
    MM0_INTERRUPTED, /* the caller's poll function asked to stop */
    MM0_FOREIGN,     /* a value that belongs to another theory or builder */
    MM0_CAPACITY,    /* a fixed table or identifier space of the host is full */
    MM0_CLOSED,      /* the host's registry no longer accepts objects */
    MM0_FAULT        /* a file could not be read or written */
} Mm0Status;

const char *mm0_status_name(Mm0Status status);

/* Where a failure happened.  `reason` is a static string. */
typedef struct {
    Mm0Status status;
    const char *reason;
    int64_t offset;     /* byte offset in the MMB file of the failing command, or -1 */
    uint32_t line;      /* 1-based .mm0 position of the failure, or 0 */
    uint32_t column;
    char decl[96];      /* the declaration being checked, when known */
} Mm0Error;

typedef bool (*Mm0PollFn)(void *context);

typedef struct {
    /* Steps allowed before MM0_LIMIT; UINT64_MAX (the default) means no
     * budget.  A step is one proof, unify or specification command. */
    uint64_t budget;
    /* Polled every 4096 steps; returning true stops with MM0_INTERRUPTED. */
    Mm0PollFn poll;
    void *poll_context;
    /* Check an MMB file without a specification.  Its statements then come
     * from the file alone and carry no names: what is proved is only that
     * the file's theorems follow from the file's own axioms. */
    bool without_spec;
    /* Check only, retaining no declarations, as mm0-c does.  Used to compare
     * the two verifiers on the same work. */
    bool check_only;
} Mm0Options;

void mm0_options_init(Mm0Options *options);

typedef struct Mm0Theory Mm0Theory;

Mm0Theory *mm0_theory_new(void);
void mm0_theory_free(Mm0Theory *theory);

/* Check an MMB proof file against a .mm0 specification and append its
 * declarations to `theory`, which must be empty.  The specification is read
 * in step with the file, as mm0-c does: every sort, term, axiom, public
 * definition and public theorem must match the next statement of the
 * specification, and neither may continue past the other.  The load is all
 * or nothing: on failure the theory is left empty. */
Mm0Status mm0_load_mmb(Mm0Theory *theory, const uint8_t *mmb, size_t mmb_len,
                       const char *spec, size_t spec_len,
                       const Mm0Options *options, Mm0Error *error);

typedef struct {
    size_t sorts, terms, theorems;
    size_t bytes;        /* bytes held by the theory's tables and statements,
                          * without the names in the ledger of holes */
} Mm0TheoryStats;

Mm0TheoryStats mm0_theory_stats(const Mm0Theory *theory);

/* A borrowed byte string or a borrowed input stream at the start of
 * either document. Neither stream needs to support seeking. */
typedef struct {
    const uint8_t *bytes;
    size_t size;
    FILE *stream;
} Mm0Source;

/* A supplied library makes the public claims independent. Proofs may
 * cite the library and prior private lemmas. Counts become available
 * only after the entire file and specification agree. */
typedef struct {
    const Mm0Theory *library;
    size_t claims;
    Mm0TheoryStats *counts;
    uint64_t *bytes_read;
} Mm0Verification;

/* As mm0_load_mmb, from memory or from streams, which are read in step with
 * the checking. */
Mm0Status mm0_load_mmb_with(Mm0Verification, Mm0Theory *, Mm0Source proof,
                            Mm0Source spec, const Mm0Options *, Mm0Error *);

/* ---- incomplete proofs ---------------------------------------------------
 * A theory refuses a proof that leaves something out, unless holes were
 * permitted before its first declaration.  What a proof leaves out is then a
 * hole of its theorem, and the theory knows of every theorem which axioms and
 * which open holes it rests on.  A hole is filled later by a checked proof of
 * its statement (mm0_semantic.h); no proof is checked again for that.
 *
 * Whoever permits holes has to ask for verdicts: a load that succeeds, or a
 * theorem that is admitted, may be incomplete.  A load that retains nothing
 * (check_only) refuses holes in any theory. */
struct RcHoleLedger;

/* MM0_MALFORMED when the theory has declarations already: what their proofs
 * use was not recorded. */
Mm0Status mm0_theory_permit_holes(Mm0Theory *theory);
/* The holes in the order in which they were opened, with their names, owners
 * and fillings (native/rule_module/rc_hole_ledger.h); NULL when holes are not
 * permitted. */
const struct RcHoleLedger *mm0_theory_holes(const Mm0Theory *theory);

typedef enum {
    MM0_VERDICT_ABSENT = 0,  /* there is no such theorem */
    MM0_VERDICT_AXIOM,
    MM0_VERDICT_VERIFIED,    /* proved from axioms, no open hole anywhere below */
    MM0_VERDICT_ADMITTED,    /* its own proof has an open hole */
    MM0_VERDICT_DEPENDENT    /* its own proof has none, but something it uses has */
} Mm0ThmVerdict;

Mm0ThmVerdict mm0_theorem_verdict(Mm0Theory *theory, uint32_t thm);

/* What a theorem rests on: axioms by theorem index, open holes by position in
 * the ledger, both ascending.  A theorem is complete when it has no holes. */
typedef struct {
    uint32_t *axioms, *holes;
    uint32_t naxioms, nholes;
} Mm0Basis;

/* MM0_MALFORMED for an unknown theorem or a theory without a record of its
 * proofs.  Release the result with mm0_basis_free. */
Mm0Status mm0_theorem_basis(const Mm0Theory *theory, uint32_t thm, Mm0Basis *basis);
void mm0_basis_free(Mm0Basis *basis);

#endif
