/*
 * mg-check [-hf|-mizar|-hoas|-setmm] [-I SIGNATURE]... [--theorem NAME]...
 *          [--allow-axiom NAME]... [--allow-document-axioms] [--theorem-work UNITS]
 *          [--prove-aby [--aby-steps N] [--aby-depth N]] [--verbose]
 *          [--reference-conversion] [--check SPEC] FILE
 * mg-check --help
 *
 * A theorem is verified when the selected kernel has checked the proof
 * and every document axiom it uses, directly or indirectly, is approved.
 * The signature imports (-I) specify the starting theory.
 *
 * With --prove-aby, each aby step is first proved by search from its
 * goal's context and the facts it names (native/megalodon/mg_aby.c); a
 * proof found is the step's proof, checked by the kernel with the rest,
 * and the theorem can be verified.  The search takes at most --aby-steps
 * steps (default 200,000) and --aby-depth levels of iterative deepening
 * (default 8) for each step.
 *
 * Each theorem is checked within a work budget (--theorem-work, in the
 * kernel's work units; 0 for none).  A theorem whose checking uses it up
 * is undecided: not verified, and the document goes on.
 *
 * The report lists every theorem that is not verified (every theorem, with
 * the work its checking took, with --verbose) and every axiom the document
 * itself states, then a summary and the verdict. See --help for exit codes.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mg_cli.h"
#include "mg_gslt_reader.h"
#include "mg_core.h"
#include "mg_compiled_kernel.h"
#include "mg_elab.h"
#include "mg_library.h"
#include "mg_run.h"
#include "mg_sexpr.h"

#define USAGE \
    "usage: mg-check [-hf|-mizar|-hoas|-setmm] [-I SIGNATURE]... [--theorem NAME]...\n" \
    "                [--allow-axiom NAME]... [--allow-document-axioms] [--theorem-work UNITS]\n" \
    "                [--prove-aby [--aby-steps N] [--aby-depth N] [--aby=gslt|diff|native-oracle]]\n" \
    "                [--strict-aby] [--forbid-holes] [--fill-hole NAME=PF]... [--verbose]\n" \
    "                [--reference-conversion] [--check SPEC]\n" \
    "                [--kernel=compiled|tcalc-binder|paper] FILE\n"

#define HELP_1 \
    "mg-check: check a Megalodon document with its imported signatures.\n" \
    "\n" \
    USAGE \
    "\n" \
    "Use - for one input from standard input. The document is read by the compiled\n" \
    "Megalodon syntax GSLT, evaluated and proved\n" \
    "as Megalodon does it (its items, notations, tactics and megaauto), and the\n" \
    "selected proof kernel admits every declaration and checks\n" \
    "every proof.  A theorem is verified when the kernel checked its proof and every\n" \
    "axiom of the document that the proof rests on, directly or through the theorems\n" \
    "it cites, is approved.  The signatures are the theory: their axioms need no\n" \
    "approval.\n" \
    "\n" \
    "Theory (as Megalodon's flags; Egal without one): -hf, -mizar, -hoas, -setmm.\n" \
    "\n" \
    "  -I SIGNATURE             read a signature first, as megalodon -I does\n" \
    "  --theorem NAME           the theorems the exit status follows (repeatable)\n" \
    "  --allow-axiom NAME       approve a document axiom, by name or identity\n" \
    "                           (repeatable)\n" \
    "  --allow-document-axioms  approve every axiom the document states\n" \
    "  --theorem-work UNITS     each theorem's budget, in kernel work units\n" \
    "                           (default 1000000000; 0 for none); a theorem whose\n" \
    "                           checking uses it up is undecided, and the document\n" \
    "                           goes on\n" \
    "  --prove-aby              prove each aby step by search, from its goal's\n" \
    "                           context and the facts it names; a proof found is\n" \
    "                           checked by the kernel with the rest\n" \
    "  --aby-steps N            deterministic step budget per aby step (default 200000)\n" \
    "  --aby-depth N            deterministic iterative-deepening depth budget per aby\n" \
    "                           step (default 8, at most 64)\n" \
    "  --aby=gslt|diff|native-oracle\n" \
    "                           select aby search engine: rulec-compiled GSLT search\n" \
    "                           (gslt), differential check against native oracle (diff),\n" \
    "                           or test-only native oracle (native-oracle); MG_ABY sets\n" \
    "                           the same modes\n"

#define HELP_2 \
    "  --strict-aby             refuse any aby step that does not produce a kernel-checked\n" \
    "                           proof (no aby hole is admitted)\n" \
    "  --forbid-holes           refuse every hole introduction (admit, Admitted, unproved aby)\n" \
    "  --fill-hole NAME=PF      discharge an open hole NAME after document checking using\n" \
    "                           kernel wire proof PF (or @THEOREM to cite a ledger theorem),\n" \
    "                           upgrading dependent theorems with zero rechecks (repeatable)\n" \
    "  --verbose                list every theorem, with its identity, the\n" \
    "                           conversions its proof script asked of the tactic\n" \
    "                           engine and the work its checking took\n" \
    "  --reference-conversion   run the tactic engine's conversion as Megalodon\n" \
    "                           does, remembering nothing: the same answers, and\n" \
    "                           the conversions counted are what Megalodon pays\n" \
    "  --check SPEC             checked execution (also CETTA_CHECK=SPEC);\n" \
    "                           kernel.mg=checked runs both the compiled\n" \
    "                           MegalodonKernel.module kernel and the hand-written\n" \
    "                           C oracle, refusing on any disagreement;\n" \
    "                           kernel.mg=fast runs the hand-written C oracle alone,\n" \
    "                           for differential testing\n" \
    "  --kernel=compiled        default rulec-compiled MegalodonKernel.module kernel\n" \
    "                           (governed by --check kernel.mg / CETTA_CHECK)\n" \
    "  --kernel=tcalc-binder    opt-in rulec-compiled binder-native tcalc kernel\n" \
    "  --kernel=paper           opt-in rulec-compiled 72-rule paper tcalc kernel\n" \
    "                           (MG_KERNEL sets the same selector; rejected if\n" \
    "                           kernel.mg requests checked or fast)\n" \
    "  --help                   print this help\n" \
    "\n" \
    "The report lists every theorem that is not verified, with its verdict:\n" \
    "checked, assuming document axioms; checked relative to holes (admitted, aby,\n" \
    "or dependent), listing each open hole's name, kind, hint facts and statement;\n" \
    "unfinished at the end of the document; or not decided, as it used up its work\n" \
    "budget.  Then every axiom the document itself states, a summary (including\n" \
    "hole counts) and the verdict.\n" \
    "\n" \
    "Exit 0 means every requested theorem is verified. Exit 1 means at least\n" \
    "one is unverified. Exit 2 indicates a document error or refusal, 3 an\n" \
    "I/O or implementation failure, 4 a reader resource failure and 64 a usage error.\n"

/* The default budget of one theorem, in work units: far above what any
 * theorem of the example corpus takes (tests/megalodon/corpus_verdicts.py
 * --work reports the largest). */
#ifndef MG_CHECK_THEOREM_WORK_DEFAULT
#define MG_CHECK_THEOREM_WORK_DEFAULT 1000000000
#endif
#define MG_CHECK_THEOREM_WORK ((uint64_t)(MG_CHECK_THEOREM_WORK_DEFAULT))

typedef struct {
    const char **v;
    int len;
} Names;

static bool names_has(const Names *n, const char *name, const char *hash) {
    for (int i = 0; i < n->len; ++i)
        if (strcmp(n->v[i], name) == 0 || (hash && strcmp(n->v[i], hash) == 0))
            return true;
    return false;
}

static const char *theory_name(MgProfileTag t) {
    switch (t) {
    case MG_PROFILE_HF: return "hf";
    case MG_PROFILE_MIZAR: return "mizar";
    case MG_PROFILE_HOAS: return "hoas";
    case MG_PROFILE_SETMM: return "setmm";
    default: return "egal";
    }
}

static const char *id_text(MgTheory *t, uint32_t id) {
    const MgName *n = mg_name_get(&t->store, id);
    return n ? n->text : "";
}

static bool checked(const MgLedgerEntry *x) {
    return x->verdict == MG_VERDICT_CHECKED || x->verdict == MG_VERDICT_REPROVED;
}

typedef struct {
    const MgLedger *ledger;
    MgTheory *theory;
    const Names *allowed;
    bool allow_all;
    uint64_t work;             /* each theorem's budget */
} Ctx;

static bool axiom_approved(const Ctx *c, uint32_t pos) {
    if (c->allow_all)
        return true;
    MgLedgerEntry a;
    mg_ledger_get(c->ledger, pos, &a);
    return a.origin == MG_ORIGIN_SIGNATURE || names_has(c->allowed, a.name, id_text(c->theory, a.id));
}

static bool verified(const Ctx *c, const MgLedgerEntry *x) {
    if (!checked(x))
        return false;
    for (uint32_t k = 0; k < x->axiom_count; ++k)
        if (!axiom_approved(c, x->axioms[k]))
            return false;
    return true;
}

static void print_names(const Ctx *c, const uint32_t *pos, uint32_t n, bool only_unapproved) {
    bool first = true;
    for (uint32_t k = 0; k < n; ++k) {
        if (only_unapproved && axiom_approved(c, pos[k]))
            continue;
        MgLedgerEntry a;
        mg_ledger_get(c->ledger, pos[k], &a);
        printf("%s%s", first ? "" : ", ", a.name);
        first = false;
    }
}

static void print_holes(const Ctx *c, const MgLedgerEntry *x) {
    const RcHoleLedger *hl = mg_ledger_holes(c->ledger);
    for (uint32_t k = 0; k < x->hole_count; ++k) {
        RcHoleView hv;
        if (!rc_hole_ledger_get(hl, x->holes[k], &hv))
            continue;
        printf("  hole %s (%s", hv.name, hv.kind ? hv.kind : "hole");
        if (hv.hint_count > 0u) {
            printf(", hints: ");
            for (uint32_t j = 0; j < hv.hint_count; ++j)
                printf("%s%s", j ? ", " : "", hv.hints[j]);
        }
        printf("): %s\n", hv.statement ? hv.statement : "");
    }
}

static void print_theorem(const Ctx *c, const MgLedgerEntry *x, bool verbose) {
    printf("theorem %s line %llu: ", x->name, (unsigned long long)x->line);
    switch (x->verdict) {
    case MG_VERDICT_CHECKED:
    case MG_VERDICT_REPROVED:
        if (verified(c, x)) {
            printf("verified");
        } else {
            printf("checked, assuming document axioms ");
            print_names(c, x->axioms, x->axiom_count, true);
        }
        break;
    case MG_VERDICT_DEPENDENT:
        if (x->unproved_count > 0u) {
            printf("not checked: it cites theorems without proof: ");
            print_names(c, x->unproved, x->unproved_count, false);
        } else {
            printf("checked relative to holes (dependent)");
        }
        break;
    case MG_VERDICT_ADMITTED:
        if (x->hole_count > 0u)
            printf("checked relative to holes (admitted)");
        else
            printf("admitted by the document");
        break;
    case MG_VERDICT_ABY:
        if (x->hole_count > 0u)
            printf("checked relative to holes (aby)");
        else
            printf("left to automation (aby)");
        break;
    case MG_VERDICT_PENDING: printf("unfinished at the end of the document"); break;
    case MG_VERDICT_EXHAUSTED:
        printf("not decided: checking it used up its work budget of %llu units", (unsigned long long)c->work);
        break;
    }
    if (verbose)
        printf(" (id %s, %llu conversions, %llu work units)", id_text(c->theory, x->id),
               (unsigned long long)x->conversions, (unsigned long long)x->work);
    printf("\n");
    if (x->hole_count > 0u)
        print_holes(c, x);
}

typedef struct {
    const char *hole_name;
    size_t hole_name_len;
    const char *proof_spec;
} FillSpec;

static bool apply_fill_spec(MgTheory *theory, MgLedger *ledger, const FillSpec *fs,
                            uint64_t work_limit, char *err, size_t err_cap) {
    char hole_name[256];
    if (!fs->hole_name_len || fs->hole_name_len >= sizeof hole_name) {
        snprintf(err, err_cap, "fill-hole: invalid hole name");
        return false;
    }
    memcpy(hole_name, fs->hole_name, fs->hole_name_len);
    hole_name[fs->hole_name_len] = '\0';

    MgPf *pf = NULL;
    if (fs->proof_spec[0] == '@') {
        const char *ref_name = fs->proof_spec + 1;
        uint32_t n = mg_ledger_len(ledger);
        bool found = false;
        for (uint32_t i = 0; i < n; ++i) {
            MgLedgerEntry x;
            mg_ledger_get(ledger, i, &x);
            if (strcmp(x.name, ref_name) == 0) {
                pf = mg_pf_known(&theory->store, x.id);
                found = true;
                break;
            }
        }
        if (!found || !pf) {
            snprintf(err, err_cap, "fill-hole %s: unknown theorem reference '%s'", hole_name, ref_name);
            return false;
        }
    } else {
        MgSxArena *arena = mg_sx_arena_new();
        if (!arena) {
            snprintf(err, err_cap, "fill-hole %s: out of memory", hole_name);
            return false;
        }
        MgSxReader r;
        mg_sx_reader_init(&r, fs->proof_spec, strlen(fs->proof_spec));
        MgSx *sx = mg_sx_read(&r, arena);
        MgSx *extra = sx ? mg_sx_read(&r, arena) : NULL;
        if (!sx || extra || r.error) {
            snprintf(err, err_cap, "fill-hole %s: malformed wire proof", hole_name);
            mg_sx_arena_free(arena);
            return false;
        }
        pf = mg_sx_wire_pf(&theory->store, sx);
        mg_sx_arena_free(arena);
        if (!pf) {
            snprintf(err, err_cap, "fill-hole %s: invalid wire proof term", hole_name);
            return false;
        }
    }

    MgBudget b = {.work_limit = work_limit};
    MgStatus st = mg_ledger_fill_hole(theory, ledger, &b, hole_name, pf);
    if (st != MG_OK) {
        snprintf(err, err_cap, "fill-hole %s refused (status %d)", hole_name, (int)st);
        return false;
    }
    return true;
}

int cetta_mg_run_files(int argc, char **argv, CettaProofPrograms *programs) {
    MgElabOptions options = {.theory = MG_PROFILE_EGAL, .kernel = true};
    MgRunFile files[256];
    int nfiles = 0, nsig = 0;
    const char *wanted_v[256], *allowed_v[256];
    Names wanted = {wanted_v, 0}, allowed = {allowed_v, 0};
    FillSpec fills[64];
    int nfills = 0;
    bool allow_all = false, verbose = false, kernel_stats = false;
    options.theorem_work = MG_CHECK_THEOREM_WORK;
    if (!mg_kernel_mode_parse_env("MG_KERNEL", "mg-check", &options.kernel_mode))
        return 64;
    if (!mg_aby_mode_parse_env("MG_ABY", "mg-check", &options.aby_mode))
        return 64;
    for (int i = 0; i < argc; ++i) {
        const char *a = argv[i];
        if (strcmp(a, "-hf") == 0) options.theory = MG_PROFILE_HF;
        else if (strcmp(a, "-mizar") == 0) options.theory = MG_PROFILE_MIZAR;
        else if (strcmp(a, "-hoas") == 0) options.theory = MG_PROFILE_HOAS;
        else if (strcmp(a, "-setmm") == 0) options.theory = MG_PROFILE_SETMM;
        else if (strncmp(a, "--check=", 8) == 0) {
            if (!cetta_check_configure(a + 8, "--check", stderr))
                return 64;
        } else if (strcmp(a, "--check") == 0 && i + 1 < argc) {
            if (!cetta_check_configure(argv[++i], "--check", stderr))
                return 64;
        } else if (mg_kernel_mode_parse_flag(a, &options.kernel_mode)) {
        } else if (strncmp(a, "--kernel=", 9) == 0) {
            fprintf(stderr, "mg-check: unknown kernel '%s' (expected 'compiled', 'tcalc-binder', or 'paper'; use --check kernel.mg=checked|fast)\n", a + 9);
            return 64;
        } else if (mg_aby_mode_parse_flag(a, &options.aby_mode)) {}
        else if (strcmp(a, "--kernel-stats") == 0) { kernel_stats = true; mg_ck_set_timing(true); }
        else if (strcmp(a, "-I") == 0 && i + 1 < argc && nfiles < 255) {
            files[nfiles++] = (MgRunFile){argv[++i], true};
            ++nsig;
        } else if (strcmp(a, "--theorem") == 0 && i + 1 < argc && wanted.len < 256)
            wanted.v[wanted.len++] = argv[++i];
        else if (strcmp(a, "--allow-axiom") == 0 && i + 1 < argc && allowed.len < 256)
            allowed.v[allowed.len++] = argv[++i];
        else if (strcmp(a, "--allow-document-axioms") == 0) allow_all = true;
        else if (strcmp(a, "--prove-aby") == 0) options.prove_aby = true;
        else if (strcmp(a, "--strict-aby") == 0) options.strict_aby = true;
        else if (strcmp(a, "--forbid-holes") == 0) options.forbid_holes = true;
        else if (strcmp(a, "--fill-hole") == 0 && i + 1 < argc && nfills < 64) {
            const char *spec = argv[++i];
            const char *eq = strchr(spec, '=');
            if (!eq || eq == spec || !eq[1]) {
                fputs(USAGE, stderr);
                return 64;
            }
            fills[nfills++] = (FillSpec){spec, (size_t)(eq - spec), eq + 1};
        }
        else if (strcmp(a, "--reference-conversion") == 0) options.reference_conversion = true;
        else if (strcmp(a, "--aby-steps") == 0 && i + 1 < argc) {
            char *end;
            const char *v = argv[++i];
            unsigned long long w = strtoull(v, &end, 10);
            if (!*v || *end || v[0] == '-') {
                fputs(USAGE, stderr);
                return 64;
            }
            options.aby_max_steps = (uint64_t)w;
        } else if (strcmp(a, "--aby-depth") == 0 && i + 1 < argc) {
            char *end;
            const char *v = argv[++i];
            unsigned long w = strtoul(v, &end, 10);
            if (!*v || *end || v[0] == '-' || w > 64u) {
                fputs(USAGE, stderr);
                return 64;
            }
            options.aby_max_depth = (uint32_t)w;
        }
        else if (strcmp(a, "--theorem-work") == 0 && i + 1 < argc) {
            char *end;
            const char *v = argv[++i];
            unsigned long long w = strtoull(v, &end, 10);
            if (!*v || *end || v[0] == '-') {
                fputs(USAGE, stderr);
                return 64;
            }
            options.theorem_work = (uint64_t)w;
        }
        else if (strcmp(a, "--verbose") == 0) verbose = true;
        else if (strcmp(a, "--help") == 0) {
            fputs(HELP_1, stdout);
            fputs(HELP_2, stdout);
            return 0;
        }
        else if ((a[0] != '-' || !strcmp(a, "-")) && nfiles < 255)
            files[nfiles++] = (MgRunFile){a, false};
        else {
            fputs(USAGE, stderr);
            return 64;
        }
    }
    if (programs && programs->primary.engine &&
        (options.reference_conversion || options.kernel_mode == MG_KERNEL_TCALC_BINDER ||
                  options.kernel_mode == MG_KERNEL_PAPER)) {
        fputs("mg-check: a named engine uses lazy conversion and its own proof procedure\n", stderr);
        return 64;
    }
    if (mg_kernel_mode_conflicts_checked(options.kernel_mode)) {
        fprintf(stderr, "mg-check: cannot combine --kernel=%s with active checked execution on kernel.mg\n",
                mg_kernel_mode_name(options.kernel_mode));
        return 64;
    }
    if (!nfiles || files[nfiles - 1].signature) {
        fputs(USAGE, stderr);
        return 64;
    }
    const char *document = files[nfiles - 1].path;
    bool stdin_used = false;
    for (int i = 0; i < nfiles; ++i) {
        if (strcmp(files[i].path, "-")) continue;
        if (stdin_used) {
            fputs("mg-check: standard input supplies one document or signature\n", stderr);
            return 64;
        }
        stdin_used = true;
        files[i].path = NULL;
    }
    MgLedger *ledger = mg_ledger_new();
    options.ledger = ledger;
    MgElab *e = ledger ? mg_elab_new(&options) : NULL;
    if (!e) {
        fprintf(stderr, "mg-check: cannot start the checker\n");
        mg_ledger_free(ledger);
        return 2;
    }
    mg_theory_take_programs(mg_elab_theory(e), programs);
    char message[4096];
    MgRunStatus run = mg_run_files(e, files, nfiles, message, sizeof message);
    char summary[512];
    MgStatus fin = mg_elab_finish(e, summary, sizeof summary);
    char fill_err[512] = {0};
    bool fill_failed = false;
    if (run == MG_RUN_OK && fin == MG_OK && mg_ledger_complete(ledger)) {
        for (int k = 0; k < nfills; ++k) {
            if (!apply_fill_spec(mg_elab_theory(e), ledger, &fills[k], options.theorem_work,
                                 fill_err, sizeof fill_err)) {
                fill_failed = true;
                break;
            }
        }
    }
    Ctx c = {ledger, mg_elab_theory(e), &allowed, allow_all, options.theorem_work};

    printf("mg-check: %s (theory %s, %d signature%s)\n", document,
           theory_name(options.theory), nsig, nsig == 1 ? "" : "s");
    uint32_t n = mg_ledger_len(ledger);
    uint64_t thms = 0, nchecked = 0, nverified = 0, admitted = 0, aby = 0, dependent = 0, pending = 0, exhausted = 0, daxioms = 0, dapproved = 0, most_work = 0;
    bool all_ok = true;
    for (uint32_t i = 0; i < n; ++i) {
        MgLedgerEntry x;
        mg_ledger_get(ledger, i, &x);
        if (!x.theorem) {
            if (x.origin != MG_ORIGIN_DOCUMENT)
                continue;
            bool ok = axiom_approved(&c, i);
            ++daxioms;
            dapproved += ok;
            printf("axiom %s line %llu: stated by the document%s\n", x.name, (unsigned long long)x.line,
                   ok ? ", approved" : "");
            continue;
        }
        ++thms;
        bool v = verified(&c, &x);
        nchecked += checked(&x);
        nverified += v;
        admitted += x.verdict == MG_VERDICT_ADMITTED;
        aby += x.verdict == MG_VERDICT_ABY;
        dependent += x.verdict == MG_VERDICT_DEPENDENT;
        pending += x.verdict == MG_VERDICT_PENDING;
        exhausted += x.verdict == MG_VERDICT_EXHAUSTED;
        if (x.work > most_work)
            most_work = x.work;
        bool selected = wanted.len == 0 || names_has(&wanted, x.name, NULL);
        if (selected && !v)
            all_ok = false;
        if (verbose || (selected && (!v || wanted.len)))
            print_theorem(&c, &x, verbose);
    }
    for (int k = 0; k < wanted.len; ++k) {
        bool found = false;
        for (uint32_t i = 0; i < n && !found; ++i) {
            MgLedgerEntry x;
            mg_ledger_get(ledger, i, &x);
            found = x.theorem && strcmp(x.name, wanted.v[k]) == 0;
        }
        if (!found) {
            printf("theorem %s: not found\n", wanted.v[k]);
            all_ok = false;
        }
    }
    const RcHoleLedger *hl = mg_ledger_holes(ledger);
    uint32_t total_holes = rc_hole_ledger_len(hl);
    uint32_t open_holes = rc_hole_ledger_open_count(hl);
    printf("summary: %llu theorems: %llu checked (%llu verified), %llu admitted, %llu aby, "
           "%llu dependent, %llu unfinished, %llu out of budget; "
           "%llu document axioms (%llu approved); %u holes (%u open)\n",
           (unsigned long long)thms, (unsigned long long)nchecked, (unsigned long long)nverified,
           (unsigned long long)admitted, (unsigned long long)aby,
           (unsigned long long)dependent, (unsigned long long)pending, (unsigned long long)exhausted,
           (unsigned long long)daxioms, (unsigned long long)dapproved,
           total_holes, open_holes);
    if (options.prove_aby) {
        uint64_t tried, proved;
        mg_elab_aby_counts(e, &tried, &proved);
        printf("aby: %llu of %llu steps proved by search\n", (unsigned long long)proved,
               (unsigned long long)tried);
    }
    if (verbose) {
        printf("%s\nwork: the costliest theorem took %llu units (budget %llu)\n", summary,
               (unsigned long long)most_work, (unsigned long long)options.theorem_work);
        printf("reading: %llu work units\n", (unsigned long long)mg_gslt_reader_work());
        printf("elaboration: %llu conversions\n", (unsigned long long)mg_elab_conversion_steps(e));
    }
    if (kernel_stats && c.theory->ck) {
        MgCkStats st = mg_ck_stats(c.theory->ck);
        fprintf(stderr,
                "kernel-stats: calls=%llu rule_apps=%llu sync=%.2fms encode=%.2fms module=%.2fms decode=%.2fms total=%.2fms\n",
                (unsigned long long)st.calls, (unsigned long long)st.rule_apps,
                (double)st.sync_ns / 1e6, (double)st.encode_ns / 1e6,
                (double)st.module_ns / 1e6, (double)st.decode_ns / 1e6,
                (double)(st.sync_ns + st.encode_ns + st.module_ns + st.decode_ns) / 1e6);
        if (verbose)
            mg_ck_dump_profile(stderr);
    }
    int status;
    if (run == MG_RUN_RESOURCE) {
        fputs("(mg:resource \"document reader\")\n", stderr);
        status = 4;
    } else if (run == MG_RUN_UNREADABLE) {
        fputs("(mg:error \"cannot read document\")\n", stderr);
        status = 3;
    } else if (c.theory->disagreement) {
        fputs("(mg:error \"proof procedure disagreement\")\n", stderr);
        status = 3;
    } else if (run != MG_RUN_OK) {
        const char *nl = strchr(message, '\n');
        printf("verdict: failed: %.*s\n", nl ? (int)(nl - message) : (int)strlen(message), message);
        status = 2;
    } else if (fin != MG_OK || !mg_ledger_complete(ledger)) {
        printf("verdict: failed: %s\n", fin != MG_OK ? summary : "the verdict ledger is incomplete");
        status = 2;
    } else if (fill_failed) {
        printf("verdict: failed: %s\n", fill_err);
        status = 2;
    } else {
        printf("verdict: %s\n", all_ok ? "verified" : "not verified");
        status = all_ok ? 0 : 1;
    }
    mg_elab_free(e);
    mg_ledger_free(ledger);
    return status;
}
