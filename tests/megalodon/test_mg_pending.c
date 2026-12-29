/* An open tactic cannot authorize the enclosing claim or any later item. */
#include "mg_library.h"
#include "mg_run.h"
#include "mg_session.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define REQUIRE(condition) do { \
    if (!(condition)) { \
        fprintf(stderr, "line %d: %s\n", __LINE__, #condition); \
        exit(EXIT_FAILURE); \
    } \
} while (0)

static void pending_file(void) {
    MgLedger *ledger = mg_ledger_new();
    REQUIRE(ledger);
    MgElabOptions opt = {.theory = MG_PROFILE_EGAL, .kernel = true, .ledger = ledger, .forbid_holes = true};
    MgElab *e = mg_elab_new(&opt);
    REQUIRE(e);
    MgRunFile file = {.path = "tests/megalodon/verdict/pending-cases.mg"};
    char msg[512];
    REQUIRE(mg_run_files(e, &file, 1, msg, sizeof msg) == MG_RUN_PENDING);
    REQUIRE(!*msg && !mg_elab_unchecked_tactics(e));
    REQUIRE(mg_elab_finish(e, msg, sizeof msg) == MG_UNFINISHED);
    REQUIRE(mg_ledger_complete(ledger) && mg_ledger_len(ledger) == 2);
    MgLedgerEntry checked, open;
    mg_ledger_get(ledger, 0, &checked);
    mg_ledger_get(ledger, 1, &open);
    REQUIRE(!strcmp(checked.name, "Keep") && checked.verdict == MG_VERDICT_CHECKED);
    REQUIRE(!strcmp(open.name, "OpenCase") && open.verdict == MG_VERDICT_PENDING);
    REQUIRE(!open.hole_count && !rc_hole_ledger_len(mg_ledger_holes(ledger)));

    MgThm *proof = NULL;
    REQUIRE(mg_thm_from_known(mg_elab_theory(e), checked.id, NULL, &proof) == MG_OK);
    REQUIRE(proof);
    mg_thm_release(proof);
    REQUIRE(mg_thm_from_known(mg_elab_theory(e), open.id, NULL, &proof) == MG_REFUSED);
    REQUIRE(!proof);
    mg_elab_free(e);
    mg_ledger_free(ledger);
}

static void pending_items(bool kernel) {
    const char *input = "Theorem Id : forall P:prop, P -> P. let P. assume H. "
                        "cases H: branch: P. exact H. Qed.";
    MgElabOptions opt = {.theory = MG_PROFILE_EGAL, .kernel = kernel};
    MgElab *e = mg_elab_new(&opt);
    MgSource *source = mg_source_new(input, strlen(input));
    REQUIRE(e && source);
    mg_elab_begin_file(e, false);
    const MgSourceItem *item = NULL;
    for (unsigned i = 0; i < 3; ++i) {
        REQUIRE(mg_source_next(source, &item) == 1);
        REQUIRE(mg_elab_item(e, item) == 0);
    }
    REQUIRE(mg_source_next(source, &item) == 1 && item->kind == MG_TAC_CASES);
    REQUIRE(mg_elab_item(e, item) == MG_ELAB_PENDING);
    REQUIRE(mg_elab_item(e, item) == MG_ELAB_PENDING);
    /* Even a valid proof of the original goal cannot silently step over
     * the pending command. The reader and its item storage remain separate. */
    REQUIRE(mg_source_next(source, &item) == 1 && item->kind == MG_TAC_EXACT);
    REQUIRE(mg_elab_item(e, item) == MG_ELAB_PENDING);
    REQUIRE(mg_source_next(source, &item) == 1 && item->kind == MG_TAC_QED);
    REQUIRE(mg_elab_item(e, item) == MG_ELAB_PENDING);
    mg_source_free(source);
    MgSourceItem admission = {.tactic = true, .kind = MG_TAC_ADMITTED};
    REQUIRE(mg_elab_item(e, &admission) == MG_ELAB_PENDING);
    REQUIRE(!*mg_elab_error(e));
    char msg[512];
    REQUIRE(mg_elab_finish(e, msg, sizeof msg) == MG_UNFINISHED);
    REQUIRE(mg_elab_finish(e, msg, sizeof msg) == MG_UNFINISHED);
    mg_elab_free(e);
}

/* A pending command is distinct from a malformed use of a tactic. */
static void malformed_tactic(const char *input, unsigned valid, const char *why) {
    MgElabOptions opt = {.theory = MG_PROFILE_EGAL, .kernel = true};
    MgElab *e = mg_elab_new(&opt);
    MgSource *source = mg_source_new(input, strlen(input));
    REQUIRE(e && source);
    mg_elab_begin_file(e, false);
    const MgSourceItem *item = NULL;
    for (unsigned i = 0; i < valid; ++i) {
        REQUIRE(mg_source_next(source, &item) == 1);
        REQUIRE(mg_elab_item(e, item) == 0);
    }
    REQUIRE(mg_source_next(source, &item) == 1);
    REQUIRE(mg_elab_item(e, item) == -1);
    REQUIRE(strstr(mg_elab_error(e), why));
    mg_source_free(source);
    mg_elab_free(e);
}

int main(void) {
    pending_file();
    pending_items(false);
    pending_items(true);
    malformed_tactic("Theorem Id : forall P:prop, P -> P. let P. assume H. prove P, P.",
                     3, "one proposition");
    malformed_tactic("Theorem Id : forall P:prop, P -> P. let P. assume H. "
                     "prove P. exact H. cases H: branch: P.", 5, "no claim");
    puts("A pending case analysis leaves the claim open and earlier proofs intact.");
    return 0;
}
