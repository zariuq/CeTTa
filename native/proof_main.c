/* proof_main.c - the proof kernels as programs of their own, without the
 * MeTTa languages.
 *
 *   cetta-lean [OPTIONS] EXPORT.ndjson
 *   cetta-proofs --lang lean [OPTIONS] EXPORT.ndjson
 *   cetta-proofs --lang mm0 [OPTIONS] PROOF.mmb STATEMENT.mm0
 *   cetta-proofs --lang hol-light [OPTIONS] PROOF.holr
 *   cetta-proofs --lang megalodon [OPTIONS] DOCUMENT.mg
 *   cetta-proofs --lang dedukti [OPTIONS] FILE.dk...
 *
 * Options, answers and exit status are those of `cetta --lang`. A program
 * offers the kernels that it is linked with: the entry points are weak, and
 * one that is missing is null. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "eval.h"
#include "native/dedukti/dk_cli.h"
#include "native/hol_light/hol_cli.h"
#include "native/lean/lean_cli.h"
#include "native/lean/lean_kernel.h"
#include "native/megalodon/mg_cli.h"
#include "native/mm0/mm0_cetta_module.h"

#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __GLIBC__
#include <malloc.h>
#endif

#pragma weak cetta_dk_run_files
#pragma weak cetta_hol_run_file
#pragma weak cetta_mg_run_files
#pragma weak cetta_mm0_run_files

/* The kernels ask their host two things. In a MeTTa program the evaluator
 * answers them. Here a signal ends the process, so nothing is left to poll.
 * Lean's front end, which goes on after a question, has its own answer. */
__attribute__((weak)) bool eval_native_interrupted(void) { return false; }

/* How far a recursion may go from here, less what it takes to report that
 * it went too far. */
void eval_c_stack_boundary_capture(CettaEvalCStackBoundary *boundary) {
    const uint64_t reserve = UINT64_C(256) << 10, most = UINT64_C(16) << 20;
    if (!boundary) return;
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    uint64_t room = UINT64_C(1) << 20;
#ifdef __linux__
    pthread_attr_t attributes;
    if (pthread_getattr_np(pthread_self(), &attributes) == 0) {
        void *low = NULL;
        size_t size = 0;
        if (pthread_attr_getstack(&attributes, &low, &size) == 0 &&
            here > (uintptr_t)low && here - (uintptr_t)low <= size)
            room = here - (uintptr_t)low;
        (void)pthread_attr_destroy(&attributes);
    }
#endif
    room = room > reserve ? room - reserve : 0;
    boundary->anchor = here;
    boundary->budget_bytes = room < most ? room : most;
}

typedef enum { NO_KERNEL, LEAN, MM0, HOL_LIGHT, MEGALODON, DEDUKTI } Kernel;

/* Wrong use of the program is no answer about a proof. */
enum { USAGE = 64 };

enum {
    PROFILE = 1, THREADS = 2, ROOT = 4, EXPLAIN = 8, STEPS = 16, FUEL = 32, DEPTH = 64, EMIT_MMB = 128,
    CHECK_MMB = 256, EMIT_LEANB = 512, COUNT = 1024, SILENT = 2048, STATISTICS = 4096, QUIET = 8192
};

static const struct { const char *name; unsigned bit; bool value; } options[] = {
    {"--profile", PROFILE, true}, {"-j", THREADS, true}, {"--num-threads", THREADS, true}, {"--root", ROOT, true},
    {"--explain", EXPLAIN, false}, {"--steps", STEPS, true}, {"--fuel", FUEL, true}, {"--hol-max-depth", DEPTH, true},
    {"--emit-mmb", EMIT_MMB, true}, {"--check-mmb", CHECK_MMB, true}, {"--emit-leanb", EMIT_LEANB, true},
    {"--count-only", COUNT, false}, {"--no-results", SILENT, false}, {"--emit-runtime-stats", STATISTICS, false},
    /* The answers have no clutter that this could hide. */
    {"--quiet", QUIET, false},
};
enum { OPTIONS = sizeof options / sizeof *options };

/* What applies to a kernel. Megalodon and Dedukti read their own options. */
static const unsigned applies[] = {
    [LEAN] = PROFILE | THREADS | ROOT | EXPLAIN | STEPS | FUEL | EMIT_MMB | CHECK_MMB | EMIT_LEANB | COUNT | SILENT |
        STATISTICS | QUIET,
    [MM0] = STEPS | COUNT | SILENT | QUIET,
    [HOL_LIGHT] = PROFILE | FUEL | DEPTH | COUNT | SILENT | STATISTICS | QUIET,
};

static int usage(FILE *out) {
    bool others = cetta_mm0_run_files && cetta_hol_run_file && cetta_mg_run_files && cetta_dk_run_files;
    fprintf(out, "usage: %s [OPTIONS] EXPORT.ndjson\n", others ? "cetta-proofs --lang lean" : "cetta-lean");
    if (others)
        fputs("       cetta-proofs --lang mm0 [--steps N] PROOF.mmb STATEMENT.mm0\n"
              "       cetta-proofs --lang hol-light [--profile standard|open|sealed] PROOF.holr\n"
              "       cetta-proofs --lang megalodon [-hf|-mizar|-hoas|-setmm] [-I SIG.mgs]... DOCUMENT.mg\n"
              "       cetta-proofs --lang dedukti [--folder DIR]... [--steps N] [OPTION VALUE]... FILE.dk...\n", out);
    fputs("options for a Lean export:\n"
          "  --profile standard|open|sealed   which axioms it may use: Lean's three (default), any, none\n"
          "  -j N               check with N threads\n"
          "  --explain          say what was checked, as JSON\n"
          "  --root NAME        the declaration that --explain describes\n"
          "  --steps N          allow N units of work for the whole file\n"
          "  --emit-mmb FILE    also write the proof for Metamath Zero, and its statements beside it\n"
          "  --check-mmb FILE   check such a proof against the export\n"
          "  --emit-leanb FILE  only write the export in its compact form\n"
          "  --no-results       print nothing for an accepted file\n"
          "exit status: 0 accepted, 1 refused, 2 declined, anything else no verdict\n", out);
    return out == stdout ? 0 : USAGE;
}

static int misuse(const char *what, const char *which) {
    fprintf(stderr, "error: %s%s\n", which, what);
    return USAGE;
}

static bool number(const char *text, uint64_t most, uint64_t *value) {
    char *end;
    errno = 0;
    unsigned long long n = strtoull(text, &end, 10);
    *value = n;
    return *text >= '0' && *text <= '9' && !*end && !errno && n <= most;
}

static Kernel kernel_named(const char *name) {
    if (!strcmp(name, "lean") || !strcmp(name, "lean4")) return LEAN;
    if (cetta_mm0_run_files && !strcmp(name, "mm0")) return MM0;
    if (cetta_hol_run_file && (!strcmp(name, "hol-light") || !strcmp(name, "hol"))) return HOL_LIGHT;
    if (cetta_mg_run_files && (!strcmp(name, "megalodon") || !strcmp(name, "mg"))) return MEGALODON;
    if (cetta_dk_run_files && (!strcmp(name, "dedukti") || !strcmp(name, "dk"))) return DEDUKTI;
    return NO_KERNEL;
}

int main(int argc, char **argv) {
#ifdef __GLIBC__
    /* As in cetta: large blocks go back to the system when they are freed. */
    if (!getenv("MALLOC_MMAP_THRESHOLD_")) (void)mallopt(M_MMAP_THRESHOLD, 1 << 20);
#endif
    bool others = cetta_mm0_run_files || cetta_hol_run_file || cetta_mg_run_files || cetta_dk_run_files;
    Kernel kernel = others ? NO_KERNEL : LEAN;
    int first = 1;
    if (argc > 1 && (!strcmp(argv[1], "--help") || !strcmp(argv[1], "-h"))) return usage(stdout);
    if (argc > 2 && !strcmp(argv[1], "--lang")) {
        kernel = kernel_named(argv[2]);
        if (!kernel) return misuse(": this program has no kernel for it", argv[2]);
        first = 3;
    }
    if (!kernel) return usage(stderr);
    if (kernel == MEGALODON) return cetta_mg_run_files(argc - first, argv + first);
    if (kernel == DEDUKTI) return cetta_dk_run_files(argc - first, argv + first);

    CettaLeanCliOpts lean = {.max_steps = CETTA_LEAN_DECLARATION_WORK, .per_declaration = true};
    uint64_t steps = UINT64_MAX, fuel = 0, depth = 0, threads = 0;
    const char *files[2] = {NULL, NULL};
    unsigned seen = 0;
    int count = 0;
    for (int i = first; i < argc; ++i) {
        const char *a = argv[i], *v = NULL;
        if (a[0] != '-' || !a[1]) {
            if (count == 2) return misuse(": too many files", a);
            files[count++] = a;
            continue;
        }
        int o = 0;
        while (o < OPTIONS && strcmp(a, options[o].name)) ++o;
        if (o == OPTIONS) return misuse(": unknown option", a);
        if (!(applies[kernel] & options[o].bit)) return misuse(": does not apply to this kernel", a);
        if (seen & options[o].bit) return misuse(": given twice", a);
        seen |= options[o].bit;
        if (options[o].value && !(v = argv[++i])) return misuse(": needs a value", a);
        bool good = true;
        switch (options[o].bit) {
        case PROFILE:
            if (!strcmp(v, "open")) lean.profile = CETTA_LEAN_PROFILE_OPEN;
            else if (!strcmp(v, "sealed")) lean.profile = CETTA_LEAN_PROFILE_SEALED;
            else good = !strcmp(v, "standard");
            break;
        case THREADS: good = number(v, 1024, &threads); lean.num_threads = (uint32_t)threads; break;
        case STEPS: good = number(v, UINT64_MAX, &steps); break;
        case FUEL: good = number(v, 100000000, &fuel) && fuel; break;
        case DEPTH: good = number(v, UINT32_MAX, &depth) && depth; break;
        case ROOT: lean.root_name = v; break;
        case EMIT_MMB: lean.emit_mmb = v; break;
        case CHECK_MMB: lean.check_mmb = v; break;
        case EMIT_LEANB: lean.emit_leanb = v; break;
        case EXPLAIN: lean.explain = true; break;
        case COUNT: lean.count_only = true; break;
        case SILENT: lean.no_results = true; break;
        case STATISTICS: lean.statistics = true; break;
        default: break;
        }
        if (!good) return misuse(": wrong value", v);
    }
    if (lean.emit_mmb && lean.check_mmb) return misuse(": not together with --check-mmb", "--emit-mmb");
    if (lean.emit_leanb && (seen & (EMIT_MMB | CHECK_MMB | EXPLAIN | ROOT)))
        return misuse(" only writes the compact form: check the export in a run of its own", "--emit-leanb");
    if (count != (kernel == MM0 ? 2 : 1)) return usage(stderr);
    if (kernel == MM0) return cetta_mm0_run_files(files[0], files[1], steps, lean.count_only, lean.no_results);
    if (kernel == HOL_LIGHT)
        return cetta_hol_run_file(files[0], lean.profile == CETTA_LEAN_PROFILE_OPEN ? HOL_AXIOMS_OPEN :
            lean.profile == CETTA_LEAN_PROFILE_SEALED ? HOL_AXIOMS_SEALED : HOL_AXIOMS_STANDARD,
            fuel, (uint32_t)depth, lean.count_only, lean.no_results, lean.statistics);
    if (seen & (STEPS | FUEL)) {
        lean.max_steps = seen & STEPS ? steps : fuel;
        lean.per_declaration = false;
    }
    return cetta_lean_check_export(files[0], &lean);
}
