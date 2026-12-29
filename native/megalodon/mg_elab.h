#ifndef CETTA_MEGALODON_ELAB_H
#define CETTA_MEGALODON_ELAB_H

/*
 * Megalodon document evaluation (megalodon.ml evaluate_docitem over
 * interpret.ml's elaboration): each item read by mg_source becomes what
 * Megalodon makes of it.  Types and terms are elaborated against the
 * signature and the section context, through the notation the document
 * declared (infix, prefix and postfix operators, user binders, set
 * formers, numerals, strings), and every declaration receives Megalodon's
 * identities: the content hash of its normal form, and for monomorphic
 * propositions the Proofgold identity in the selected theory.  With a rows
 * stream, the evaluation prints Megalodon's -sexprinfo rows.
 *
 * A failure stops the document with Megalodon's message, at the position
 * Megalodon reports.
 */

#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mg_core.h"
#include "mg_source.h"

typedef struct MgElab MgElab;
typedef struct MgLedger MgLedger;

/* Search engine selector for aby steps:
 *   - MG_ABY_NATIVE_ORACLE: Phase 1 default while compiled GSLT search is opt-in
 *     until corpus parity; test-only oracle once GSLT search becomes default.
 *   - MG_ABY_GSLT:          rulec-compiled MegalodonAbySearch.module (--aby=gslt).
 *   - MG_ABY_DIFF:          differential mode (--aby=diff): run compiled GSLT search
 *                           and native oracle side by side, refusing on disagreement.
 * Plain "native" is rejected so the oracle never reads like a permanent backend. */
typedef enum {
    MG_ABY_NATIVE_ORACLE = 0,
    MG_ABY_GSLT = 1,
    MG_ABY_DIFF = 2
} MgAbyMode;

static inline const char *mg_aby_mode_name(MgAbyMode mode) {
    switch (mode) {
    case MG_ABY_NATIVE_ORACLE: return "native-oracle";
    case MG_ABY_GSLT: return "gslt";
    case MG_ABY_DIFF: return "diff";
    }
    return "unknown";
}

static inline bool mg_aby_mode_parse_value(const char *val, MgAbyMode *out) {
    if (!val || !out)
        return false;
    if (strcmp(val, "gslt") == 0) {
        *out = MG_ABY_GSLT;
        return true;
    }
    if (strcmp(val, "diff") == 0) {
        *out = MG_ABY_DIFF;
        return true;
    }
    if (strcmp(val, "native-oracle") == 0) {
        *out = MG_ABY_NATIVE_ORACLE;
        return true;
    }
    return false;
}

static inline bool mg_aby_mode_parse_flag(const char *arg, MgAbyMode *out) {
    static const char prefix[] = "--aby=";
    if (!arg || strncmp(arg, prefix, sizeof(prefix) - 1u) != 0)
        return false;
    return mg_aby_mode_parse_value(arg + (sizeof(prefix) - 1u), out);
}

static inline bool mg_aby_mode_parse_env(const char *env_var, const char *tool_name,
                                         MgAbyMode *out) {
    if (!env_var || !out)
        return true;
    const char *v = getenv(env_var);
    if (!v || !*v)
        return true;
    if (mg_aby_mode_parse_value(v, out))
        return true;
    fprintf(stderr, "%s: unknown %s='%s' (expected 'gslt', 'diff', or 'native-oracle')\n",
            tool_name ? tool_name : "aby", env_var, v);
    return false;
}

typedef struct {
    MgProfileTag theory;   /* Egal unless -hf, -mizar, -hoas or -setmm */
    FILE *rows;            /* -sexprinfo rows, or NULL */
    /* Admit every declaration into the kernel theory as it is evaluated
     * (mg_library.h MgAdmission): identities recomputed, items checked,
     * the document's axioms accepted as its authority, theorems without a
     * checked proof left without authority. */
    bool kernel;
    /* With kernel: record each axiom and theorem, with its origin
     * (signature or document) and each theorem's verdict and what its
     * proof rests on (mg_library.h MgLedger, owned by the caller). */
    MgLedger *ledger;
    /* With kernel: each theorem is checked within this many work units
     * (mg_admission_budget_theorems; zero: unlimited), its proof script's
     * evaluation included.  A theorem that runs out has the verdict
     * EXHAUSTED and the document goes on. */
    uint64_t theorem_work;
    /* Bounded aby proof search: an aby step is first proved by search from
     * its goal's context and the facts it names, within deterministic budgets
     * aby_max_steps (0: 200,000) and aby_max_depth (0: 8); what the search
     * finds is the step's proof, checked by the kernel like any other.  Off,
     * aby introduces a typed hole hypothesis with reason "aby" (unless
     * strict_aby or forbid_holes refuses it). */
    bool prove_aby;
    MgAbyMode aby_mode;
    uint64_t aby_max_steps;
    uint32_t aby_max_depth;
    /* Explicit hole-policy refusal modes:
     *   strict_aby:   refuse any aby step that does not produce a kernel-checked proof.
     *   forbid_holes: refuse every hole introduction (admit, Admitted, unproved aby). */
    bool strict_aby;
    bool forbid_holes;
    /* The tactic engine's conversion as Megalodon's syntax.ml runs it,
     * remembering nothing (mg_proof.c conv2).  The answers are the same;
     * the count of conversions is then what Megalodon itself pays, proof
     * by proof. */
    bool reference_conversion;
    /* Asked during the kernel's work and between two items (NULL: never).
     * Once it says yes the run ends and has no verdict. */
    bool (*interrupted)(void *context);
    void *interrupt_context;
} MgElabOptions;

MgElab *mg_elab_new(const MgElabOptions *options);
bool mg_elab_interrupted(const MgElab *e);
/* The aby steps native aby tried and proved so far. */
void mg_elab_aby_counts(const MgElab *e, uint64_t *tried, uint64_t *proved);
/* The conversions the tactic engine was asked for so far (rewrite, apply,
 * exact and the others compare terms up to beta, eta and definitions): an
 * exact count of its work, as the kernel's work units are of the kernel's. */
uint64_t mg_elab_conversion_steps(const MgElab *e);
void mg_elab_free(MgElab *e);

/* Megalodon's mgcheck of the next file: sections and the local context
 * start empty, everything declared stays.  A signature (-I) may not state
 * theorems. */
void mg_elab_begin_file(MgElab *e, bool signature);

/* Keep the original request when the elaborator has no evidence for a
 * tactic. No later item can finish the interrupted proof. */
enum { MG_ELAB_PENDING = -5 };

/* Evaluate one item that mg_source_next returned, at the position
 * Megalodon evaluates it (item->end_line, item->end_char).  0, or -1 with
 * mg_elab_error; -2 when Megalodon itself would stop with an uncaught
 * exception (it exits 2 then); -3 when the kernel refuses an item that
 * Megalodon accepts (a disagreement, never Megalodon's own outcome); -4 when
 * memory or stack ran out, or the caller gave the run up: nothing is said of
 * the item. MG_ELAB_PENDING leaves the current goal open, without an
 * error message or an admission. */
int mg_elab_item(MgElab *e, const MgSourceItem *item);

/* "Failure at line L char C: MESSAGE", as Megalodon prints it, the uncaught
 * exception ("Fatal error: exception ..."), the kernel's refusal, or why the
 * item is not decided. */
const char *mg_elab_error(const MgElab *e);

/* Tactics passed over on budget exhaustion. A pending tactic instead
 * stops elaboration at the open goal. */
uint64_t mg_elab_unchecked_tactics(const MgElab *e);

MgTheory *mg_elab_theory(MgElab *e);

/* End the kernel admission (with options.kernel): the report of what the
 * kernel admitted, and MG_OK or why it stopped. MG_ELAB_PENDING gives
 * MG_UNFINISHED even when no kernel was requested. */
MgStatus mg_elab_finish(MgElab *e, char *summary, size_t cap);

#endif
