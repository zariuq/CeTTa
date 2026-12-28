/* File and interactive execution use the same scoped document service.
 * A submission is fully read before the first directive is observed. */
#include "native/source_region_module_v1.h"

static bool relay_show_outcome(void *context, const EvalOutcome *outcome) {
    (void)context;
    bool waiting = outcome->completion == CETTA_EVAL_INCOMPLETE_SUSPENDED;
    if (waiting) fprintf(stderr, "relay: suspended (%zu answers so far)\n",
                         (size_t)outcome->results.len);
    if (outcome->completion == CETTA_EVAL_COMPLETE || (waiting && !g_count_only)) {
        ResultSet visible = outcome->results;
        write_results(stdout, &visible, CETTA_LANGUAGE_RELAY, NULL);
        fflush(stdout);
    }
    return !ferror(stdout);
}

static int relay_repl(CettaRuntimeSession *runtime, Arena *persistent,
                      const char *syntax, const GSLTPresentationTablesV1 *presentation) {
    CettaLibraryContext *ctx = &runtime->libraries;
    TermUniverse *u = cetta_library_context_universe(ctx);
    bool machine = syntax && !strcmp(syntax, "atoms");
    bool balanced = !syntax || machine || !strcmp(syntax, "sexpr");
    if (syntax && !presentation && !machine) return 2;
    for (;;) {
        Arena input;
        if (!arena_try_init_detached(&input)) return 1;
        Atom *form = cetta_read_submission_v1(&input, false, true, balanced);
        if (!form) { arena_free(&input); return 1; }
        if (atom_is_symbol(form, "SourceEOFV1")) { arena_free(&input); return 0; }
        if (atom_is_symbol(form, "SourceCancelledV1")) { arena_free(&input); continue; }
        if (form->kind != ATOM_EXPR || form->expr.len != 3 ||
            !atom_is_symbol(form->expr.elems[0], "SourceSubmissionV1")) {
            bool invalid = form->kind == ATOM_EXPR && form->expr.len &&
                atom_is_symbol(form->expr.elems[0], "SourceInputInvalidV1");
            fputs(invalid ? "invalid input\n" : "incomplete input\n", stderr);
            arena_free(&input);
            if (!invalid) return 1;
            continue;
        }
        Atom *text = form->expr.elems[1];
        if (!text || text->kind != ATOM_GROUNDED || text->ground.gkind != GV_STRING) {
            arena_free(&input);
            return 1;
        }
        const char *src = text->ground.sval;
        size_t len = text->ground.slen;
        char error[512] = {0};
        AtomId *ids = NULL;
        int n = machine ?
            gslt_presentation_v1_read_canonical(GSLT_PRES_GROUNDING_RELAY, src, len, u, &ids,
                                                 error, sizeof error) :
            presentation ?
            gslt_presentation_v1_read_ids(presentation, GSLT_PRES_GROUNDING_RELAY,
                                           src, len, u, &ids, error, sizeof error) :
            parse_metta_text_ids_diagnostic(src, u, &ids, error, sizeof error);
        int rc = 0;
        if (n < 0 || memchr(src, 0, len)) {
            fprintf(stderr, "error: %s\n", error[0] ? error : "invalid source");
        } else if (n) {
            CettaDocumentRunReport report = {0};
            bool ok = cetta_library_run_forms(ctx, &runtime->space, &runtime->registry,
                ids, n, &input, persistent, relay_show_outcome, NULL, &report);
            if (!ok && report.completion != CETTA_EVAL_INCOMPLETE_SUSPENDED) {
                fputs("error: ", stderr);
                if (report.detail) atom_print(report.detail, stderr);
                else fputs(report.completion == CETTA_EVAL_COMPLETE ?
                    "document refused" : eval_completion_reason(report.completion), stderr);
                fputs("\n", stderr);
                if (report.status == CETTA_DOCUMENT_RESOURCE_FAILURE ||
                    report.status == CETTA_DOCUMENT_OBSERVER_REFUSED) rc = 1;
            }
        }
        free(ids);
        arena_free(&input);
        if (rc) return rc;
    }
}
