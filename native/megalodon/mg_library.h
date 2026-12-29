#ifndef CETTA_MEGALODON_LIBRARY_H
#define CETTA_MEGALODON_LIBRARY_H

/*
 * Source libraries and portable evidence.
 *
 *   - Native import of upstream `megalodon -sexprinfo` exports.  OCaml is
 *     the development oracle that produces an export; checking it here runs
 *     no OCaml.  Every definition is type-checked and normal-checked, every
 *     theorem proof is checked by the native kernel against its stated
 *     proposition; primitives must agree with the selected profile;
 *     parameters and axioms are admitted only under the importing
 *     authority's explicit policy.  Admitted-but-unproved theorems
 *     (ADMITTED, QEDWITHADMITS) grant nothing and are counted.  Unknown
 *     export forms are reported, never skipped silently.
 *   - CeTTa-native libraries: a theory's live declarations, in admission
 *     order, with theorem evidence, as ordinary wire-syntax data.  Loading
 *     one rechecks everything; the file is untrusted data, not a cache.
 *   - Portable evidence: a theorem's derivation as rows (NativeCursorWire),
 *     premises before conclusions, recheckable by a session.
 *
 * Callers hold the theory lock; deep work belongs on a big-stack worker.
 */

#include "mg_core.h"
#include "mg_session.h"
#include "../rule_module/rc_hole_ledger.h"

#include <stdio.h>

/* ── portable evidence ────────────────────────────────────────────────── */

/* Rows at addresses 0..row_count-1, every parent before its child; the
 * root is the last row.  Lazy evidence states judgments in source form
 * (derived under lazy conversion): it is rechecked by a lazy session, which
 * accepts it exactly when the rows' normal forms are exact evidence. */
struct MgEvidence {
    MgRow *rows;
    uint64_t *addresses;
    uint64_t *parent_store;
    uint32_t row_count;
    uint64_t root;
    bool lazy;
};

/* The derivation of a theorem (caller holds its theory's lock). */
MgStatus mg_evidence_of(const MgThm *thm, MgEvidence *out);
/* The same derivation as the proof tree it is, interned in STORE (the
 * theorem's theory's store; caller holds its lock): a rule step is its
 * rule's proof constructor over its premises' trees, a checked tree is
 * itself, a known is cited by name.  What the derivation shares, the store
 * shares.  REFUSED when the derivation holds a finished session's root,
 * whose derivation exists as rows only. */
MgStatus mg_thm_tree(MgStore *store, const MgThm *thm, MgPf **out);
void mg_evidence_free(MgEvidence *ev);
/* Owned copy (NULL on allocation failure). */
MgEvidence *mg_evidence_clone(const MgEvidence *ev);
void mg_evidence_destroy(MgEvidence *ev);
/* Check evidence rows in a fresh session (lazy for lazy evidence) against
 * the theory's live snapshot; the root judgment becomes a theorem. */
MgStatus mg_evidence_check(MgTheory *theory, const MgEvidence *ev,
                           MgBudget *budget, const char **reason,
                           MgThm **out);

/* ── imports and libraries ────────────────────────────────────────────── */

typedef struct {
    bool all_axioms;           /* the authority accepts every axiom */
    const char **axioms;       /* else: accepted axiom source names or hashes */
    uint32_t axiom_count;
} MgImportPolicy;

typedef struct {
    uint64_t primitives, parameters, definitions, axioms, theorems;
    uint64_t repeated;         /* repeated definitions, axioms, parameters */
    uint64_t reproved;         /* proofs, checked, of propositions already known */
    uint64_t normalized;       /* source definitions admitted in beta-eta
                                * normal form (NativeAdmission requires it;
                                * conversion is unchanged) */
    uint64_t identities;       /* content identities recomputed and matched */
    uint64_t realized;         /* content-addressed parameters realized by
                                * the definition their name identifies */
    uint64_t unproved;         /* ADMITTED / QEDWITHADMITS: no authority */
    uint64_t dependent;        /* proofs citing an unproved theorem: not
                                * checkable, skipped, and unproved in turn */
    uint64_t unsupported;      /* forms this importer does not know */
    uint64_t revision;
    bool stopped;              /* stopped at an item; nothing after it */
    uint64_t line;             /* export line of the stopping item */
    MgStatus status;
    char message[512];
} MgImportReport;

/* Import an upstream export.  Stops at the first item that does not check
 * (report->stopped, line, message); items before it stay admitted, each
 * having been admitted atomically on its own.  A theorem without a proof
 * (ADMITTED, QEDWITHADMITS) is never admitted; a later proof that cites one
 * is not checkable and is skipped the same way (report->dependent), since
 * the front end lets such proofs continue.  No skipped theorem becomes a
 * known. */
MgStatus mg_import_sexprinfo(MgTheory *theory, const char *text, size_t len,
                             const char *origin, const MgImportPolicy *policy,
                             MgBudget *budget, MgImportReport *report);
MgStatus mg_import_sexprinfo_file(MgTheory *theory, const char *path,
                                  const MgImportPolicy *policy,
                                  MgBudget *budget, MgImportReport *report);

/* The same admission, item by item, for a front end that states
 * declarations itself (mg_elab.c): each item as the export would state it,
 * with its source name, its identity (64 hexadecimal digits), its type
 * binders, and its type, body, proposition or proof in the kernel's
 * conventions, type binders included.  Every identity is recomputed and
 * every item checked; a false return stops the admission (report->stopped,
 * line, message).  A theorem waits for mg_admit_proof or
 * mg_admit_unproved; mg_admission_finish ends the session (a theorem still
 * waiting has no authority) and frees it. */
typedef struct MgAdmission MgAdmission;
MgAdmission *mg_admission_new(MgTheory *theory, const char *origin,
                              const MgImportPolicy *policy, MgBudget *budget,
                              MgImportReport *report);
bool mg_admit_prim(MgAdmission *a, const char *name, const char *hash, uint32_t prim,
                   MgTp *type, uint64_t line);
bool mg_admit_param(MgAdmission *a, const char *name, const char *hash, uint32_t levels,
                    MgTp *type, uint64_t line);
bool mg_admit_def(MgAdmission *a, const char *name, const char *hash, uint32_t levels,
                  MgTp *type, MgTm *body, uint64_t line);
bool mg_admit_axiom(MgAdmission *a, const char *name, const char *hash, uint32_t levels,
                    MgTm *prop, uint64_t line);
bool mg_admit_theorem(MgAdmission *a, const char *name, const char *hash, uint32_t levels,
                      MgTm *prop, uint64_t line);
/* Admit a typed hole hypothesis (admit/aby/Admitted) into the kernel via
 * MG_ITEM_HOLE (type-checking `prop`) and record its metadata in the ledger's
 * RcHoleLedger.  Returns the interned kernel name id in *out_hole_name_id. */
bool mg_admit_hole(MgAdmission *a, const char *hole_name, const char *owner,
                   uint32_t owner_id, uint32_t index, uint64_t line,
                   const char *kind, const char *statement,
                   const char *const *hints, uint32_t hint_count,
                   uint32_t levels, MgTm *prop, uint32_t *out_hole_name_id);
bool mg_admission_exhausted(const MgAdmission *a);
bool mg_admit_proof(MgAdmission *a, MgPf *proof);
bool mg_admit_unproved(MgAdmission *a);
MgStatus mg_admission_finish(MgAdmission *a);

/* ── verdicts: what each theorem rests on ─────────────────────────────── */

/* Where an admitted axiom or theorem was stated. */
typedef enum {
    MG_ORIGIN_DOCUMENT = 0,   /* by the document being checked */
    MG_ORIGIN_SIGNATURE,      /* by a signature it is checked against (megalodon -I) */
} MgOrigin;

/* What became of a theorem. */
typedef enum {
    MG_VERDICT_CHECKED = 1,   /* the kernel checked its proof with zero open holes */
    MG_VERDICT_REPROVED,      /* checked with zero open holes; proposition was already known */
    MG_VERDICT_DEPENDENT,     /* checked relative to open holes of cited theorems (or cites EXHAUSTED/PENDING) */
    MG_VERDICT_ADMITTED,      /* checked relative to its own open admit hole(s) */
    MG_VERDICT_ABY,           /* checked relative to its own open aby hole(s) */
    MG_VERDICT_PENDING,       /* document processing stopped inside its proof */
    MG_VERDICT_EXHAUSTED,     /* checking it used up its work budget: undecided */
} MgVerdict;

/* The ledger of an admission: every axiom and theorem in the order
 * admitted, each theorem with its verdict and what its proof rests on.
 * The kernel decides authority; the ledger records it. */
typedef struct MgLedger MgLedger;

typedef struct {
    const char *name;
    uint32_t id;               /* identity: the name id of its 64-digit hash */
    uint64_t line;
    bool theorem;              /* else an axiom */
    MgOrigin origin;
    MgVerdict verdict;         /* a theorem's */
    /* A checked theorem's document axioms: those its proof cites, directly
     * or through the checked theorems it cites (ledger positions,
     * ascending).  Signature axioms are the theory and are not listed. */
    const uint32_t *axioms;
    uint32_t axiom_count;
    /* A dependent theorem's cited theorems without authority (EXHAUSTED/PENDING). */
    const uint32_t *unproved;
    uint32_t unproved_count;
    /* Open hole hypotheses this theorem currently rests on (0-based hole ids in
     * mg_ledger_holes(l), ascending).  Empty once all holes are filled. */
    const uint32_t *holes;
    uint32_t hole_count;
    /* Cited knowns admitted before this ledger began (their verdicts are
     * recorded elsewhere). */
    uint32_t external_count;
    /* The work units checking the theorem used, when the admission budgets
     * each theorem (mg_admission_budget_theorems); else 0. */
    uint64_t work;
    /* The conversions the tactic engine was asked for while the theorem's
     * proof script ran (mg_admission_proof_conversions); 0 when the
     * admission is not told. */
    uint64_t conversions;
} MgLedgerEntry;

MgLedger *mg_ledger_new(void);
void mg_ledger_free(MgLedger *l);
/* False once the ledger failed to record an item (out of memory, or its
 * view of a citation disagreed with the kernel's): its entries are then
 * not a verdict. */
bool mg_ledger_complete(const MgLedger *l);
uint32_t mg_ledger_len(const MgLedger *l);
/* Entry i; its arrays stay valid until the ledger next records or fills a hole. */
void mg_ledger_get(const MgLedger *l, uint32_t i, MgLedgerEntry *out);
/* The generic hole ledger recording every hole hypothesis introduced during admission. */
const RcHoleLedger *mg_ledger_holes(const MgLedger *l);
/* Fill an open hole in `theory` with `proof`, update `ledger`, and upgrade all
 * dependent theorems in `ledger` via transitive resolution with no proof rechecks. */
MgStatus mg_ledger_fill_hole(MgTheory *theory, MgLedger *ledger, MgBudget *budget,
                             const char *hole_name, MgPf *proof);

/* Record this admission's axioms and theorems in `ledger`, which the
 * caller owns and which outlives the admission. */
void mg_admission_record(MgAdmission *a, MgLedger *ledger);
/* The origin of the axioms and theorems admitted from now on. */
void mg_admission_set_origin(MgAdmission *a, MgOrigin origin);
/* The pending theorem has no authority, for `why` (ADMITTED, ABY,
 * PENDING or EXHAUSTED); mg_admit_unproved is ADMITTED. */
bool mg_admit_unproved_as(MgAdmission *a, MgVerdict why);
/* Each theorem from now on is checked within `work` units (zero:
 * unlimited), counted from its statement through its proof's kernel check,
 * the elaborator's work included when it shares the admission's budget.  A
 * theorem whose budget runs out gets the verdict EXHAUSTED and the
 * admission goes on; work outside theorems is not limited. */
void mg_admission_budget_theorems(MgAdmission *a, uint64_t work);
/* What the pending theorem's proof script cost the tactic engine, told
 * before its proof (or its lack of one) is admitted. */
void mg_admission_proof_conversions(MgAdmission *a, uint64_t conversions);

/* CeTTa-native libraries. */
MgStatus mg_library_save(MgTheory *theory, FILE *out, const char **reason);
MgStatus mg_library_save_file(MgTheory *theory, const char *path,
                              const char **reason);
MgStatus mg_library_load(MgTheory *theory, const char *text, size_t len,
                         const char *origin, const MgImportPolicy *policy,
                         MgBudget *budget, MgImportReport *report);
MgStatus mg_library_load_file(MgTheory *theory, const char *path,
                              const MgImportPolicy *policy, MgBudget *budget,
                              MgImportReport *report);

/* Wire-syntax printers (iterative; shared nodes print as trees). */
bool mg_print_tp(FILE *out, const MgTp *t);
bool mg_print_tm(FILE *out, const MgStore *s, const MgTm *m);
bool mg_print_pf(FILE *out, const MgStore *s, const MgPf *p);
bool mg_print_row(FILE *out, const MgStore *s, const MgRow *row);

#endif /* CETTA_MEGALODON_LIBRARY_H */
