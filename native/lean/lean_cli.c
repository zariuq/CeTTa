/* lean_cli.c - `cetta --lang lean` runner over single-source lean_kernel.tcalc. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "lean_cli.h"
#include "lean_tcalc_session.h"
#include "lean_compiled.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void profile_to_config(CettaLeanProfile p,
                              lean_tcalc_backend *out_b,
                              lean_tcalc_profile *out_p,
                              bool *out_unsafe,
                              bool *out_partial) {
    *out_b = LEAN_TCALC_BACKEND_FAST;
    *out_p = LEAN_TCALC_PROFILE_STANDARD;
    *out_unsafe = false;
    *out_partial = false;
    switch (p) {
    case CETTA_LEAN_PROFILE_STANDARD:
        break;
    case CETTA_LEAN_PROFILE_OPEN:
        *out_p = LEAN_TCALC_PROFILE_OPEN;
        break;
    case CETTA_LEAN_PROFILE_SEALED:
        *out_p = LEAN_TCALC_PROFILE_SEALED;
        break;
    case CETTA_LEAN_PROFILE_VERICORE:
        *out_b = LEAN_TCALC_BACKEND_VERICORE;
        break;
    case CETTA_LEAN_PROFILE_VERICORE_OPEN:
        *out_b = LEAN_TCALC_BACKEND_VERICORE;
        *out_p = LEAN_TCALC_PROFILE_OPEN;
        break;
    case CETTA_LEAN_PROFILE_VERICORE_SEALED:
        *out_b = LEAN_TCALC_BACKEND_VERICORE;
        *out_p = LEAN_TCALC_PROFILE_SEALED;
        break;
    case CETTA_LEAN_PROFILE_CHECKED:
        *out_b = LEAN_TCALC_BACKEND_CHECKED;
        break;
    case CETTA_LEAN_PROFILE_C11:
        *out_b = LEAN_TCALC_BACKEND_C;
        break;
    }
}

int cetta_lean_run_file(const char *path, const CettaLeanCliOpts *opts) {
    if (!path || !*path || !opts) {
        fputs("(lean:error \"missing NDJSON input path\")\n", stderr);
        return 3;
    }

    lean_tcalc_backend backend;
    lean_tcalc_profile profile;
    bool allow_unsafe = false, allow_partial = false;
    profile_to_config(opts->profile, &backend, &profile, &allow_unsafe, &allow_partial);
    if (opts->verified_tcalc) backend = LEAN_TCALC_BACKEND_CHECKED;
    if (opts->allow_unsafe) allow_unsafe = true;
    if (opts->allow_partial) allow_partial = true;

    char rules_path[4096];
    bool use_compiled = cetta_lean_execution && backend == LEAN_TCALC_BACKEND_FAST;
    if (!use_compiled && !lean_tcalc_resolve_rules_path(opts->argv0, rules_path, sizeof rules_path)) {
        if (opts->explain) {
            printf("{\"verdict\":\"fault\",\"reason\":\"cannot locate lean_kernel.tcalc (set CETTA_LEAN_RULES)\",\"checker_backend\":\"%s\"}\n",
                   lean_tcalc_backend_name(backend));
        } else {
            fputs("(lean:error \"cannot locate lean_kernel.tcalc (set CETTA_LEAN_RULES)\")\n", stderr);
        }
        return 3;
    }

    char err[512] = {0};
    lean_tcalc_session *s = lean_tcalc_session_new_with_execution(
        use_compiled ? NULL : rules_path, backend, profile, allow_unsafe, allow_partial,
        opts->max_steps ? (size_t)opts->max_steps : 50000000u,
        cetta_lean_execution,
        err, sizeof err);
    if (!s) {
        if (opts->explain) {
            printf("{\"verdict\":\"fault\",\"reason\":\"session init failed\",\"checker_backend\":\"%s\"}\n",
                   lean_tcalc_backend_name(backend));
        } else {
            fprintf(stderr, "(lean:error \"%s\")\n", err[0] ? err : "session init failed");
        }
        return 3;
    }
    backend = lean_tcalc_session_backend(s);

    lean_tcalc_batch_result res = {0};
    lean_tcalc_verdict v = lean_tcalc_session_load_file(s, path, &res);

    int rc = 0;
    if (opts->explain) {
        lean_tcalc_verdict ev = v;
        char *json = lean_tcalc_session_explain_json(s, opts->root_name, &res, &ev);
        if (json) {
            puts(json);
            free(json);
        }
        rc = (int)ev;
    } else {
        if (v == LEAN_TCALC_ACCEPTED && opts->root_name && *opts->root_name) {
            if (!lean_tcalc_session_lookup_decl(s, opts->root_name, NULL)) {
                v = LEAN_TCALC_FAULT;
                snprintf(res.reason, sizeof res.reason,
                         "requested --root '%s' not found in checked environment", opts->root_name);
            }
        }
        rc = (int)v;
        if (v == LEAN_TCALC_ACCEPTED) {
            if (opts->count_only) {
                if (!opts->no_results) printf("%zu\n", res.decl_count);
            } else if (!opts->no_results) {
                printf("(lean:accepted %zu %zu \"%s\")\n",
                       res.decl_count, res.steps, lean_tcalc_backend_name(backend));
            }
        } else if (v == LEAN_TCALC_REJECTED) {
            fprintf(stderr, "(lean:refused \"%s\")\n", res.reason);
        } else if (v == LEAN_TCALC_DECLINED) {
            fprintf(stderr, "(lean:declined \"%s\")\n", res.reason);
        } else {
            fprintf(stderr, "(lean:error \"%s\")\n", res.reason[0] ? res.reason : "fault");
        }
    }

    if (opts->statistics) {
        fprintf(stderr,
                "(LeanTCalcStats decls=%zu rules=%zu steps=%zu elapsed-ms=%.2f backend=\"%s\")\n",
                res.decl_count, lean_tcalc_session_rule_count(s),
                res.steps, res.elapsed_ms, lean_tcalc_backend_name(backend));
    }

    if (fflush(stdout) || ferror(stdout)) rc = 4;
    lean_tcalc_batch_result_free(&res);
    lean_tcalc_session_free(s);
    return rc;
}
