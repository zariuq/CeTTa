#define _XOPEN_SOURCE 700
/* compiled_pipeline.c - A language's pipeline of stages run with its programs compiled.
 *
 * The manifest (gslt-language-pipeline-v1 (name NAME) (presentation P) [(refuse ENTRY)]
 * (stage STAGE PROGRAM ENTRY [INPUT]) ... (build-stage STAGE PROGRAM ENTRY [INPUT]) ...) is read as
 * lib/language_pipeline.metta reads it: the source text read with the presentation, each stage's
 * entry applied to its input's value (the stage it names, or the one before it; the presentation's
 * tree for the first), only the stages the stage to stop at needs, the last one's value printed.  A
 * source the presentation refuses, or a stage whose value is an (Error WHERE WHY), is reported by
 * the language's refusal (ENTRY SOURCE WHY FULL), FULL whether the run goes through the last stage,
 * or as SOURCE: WHY, with status 1; a stage with no value as SOURCE: internal error in stage STAGE.
 * A value one stage hands another crosses exactly, as between linked modules (rc_linked.h); only the
 * value printed is written as the PeTTa lane writes it (its booleans PeTTa's).
 * A build stage is one the manifest's run never asks (its last stage is the pipeline's last
 * (stage ...)): the language's build asks it by name.  The entries are the compiled language's
 * functions, asked by their names (ENTRY#1, ENTRY#3) of the module that links them (rc_linked.h);
 * a function that ends the run (a stage that runs the program) ends the process itself. */
#include "native/compiled_pipeline.h"
#include "native/compiled_languages.h"

#include "src/eval.h"
#include "src/gslt_presentation_v1.h"
#include "src/library_fs.h"
#include "src/library_syntax.h"
#include "src/parser.h"
#include "src/symbol.h"

#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef bool (*CettaCompiledFn)(const char *judgment, Atom **args, uint32_t n, Arena *arena, Atom **out);
/* the module's functions applied one to the next's value, the values between them kept as its terms
 * (rc_linked.h's FN_chain) */
typedef bool (*CettaCompiledChainFn)(const char *const *judgments, uint32_t k, Atom *input, Arena *arena,
                                     Atom **out, uint32_t *at);

/* the compiled languages linked in (native/compiled_languages.h): a manifest's (name NAME), the
 * module whose functions its programs are */
static const struct { const char *name; CettaCompiledFn call; CettaCompiledChainFn chain; } cp_languages[] = {
#define X(NAME, FN) {NAME, FN, FN##_chain},
    CETTA_COMPILED_LANGUAGES
#undef X
    {NULL, NULL, NULL}};
/* the languages the build leaves out (a build setting builds each): a manifest naming one is refused,
 * since its programs' stage operations are its compiled module's */
static const struct { const char *name, *language, *setting; } cp_absent[] = {
#define X(NAME, LANGUAGE, SETTING) {NAME, LANGUAGE, SETTING},
    CETTA_ABSENT_LANGUAGES
#undef X
    {NULL, NULL, NULL}};

/* whether a call between compiled modules is in progress (rc_linked.h) */
_Thread_local bool cetta_linked_crossing;

static const char *cp_source, *cp_manifest;
static int cp_argc;
static char *const *cp_argv;
const char *cetta_compiled_pipeline_source(void) { return cp_source; }
const char *cetta_compiled_pipeline_manifest(void) { return cp_manifest; }
int cetta_compiled_pipeline_argc(void) { return cp_argc; }
char *const *cetta_compiled_pipeline_argv(void) { return cp_argv; }

typedef struct {
    const char *name, *entry, *input;
    bool build;
} CpStage;

static const char *cp_text(const Atom *a) {
    if (!a) return NULL;
    if (a->kind == ATOM_SYMBOL) return symbol_bytes(g_symbols, atom_symbol_current_id(a));
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_STRING) return a->ground.sval;
    return NULL;
}
static bool cp_head(const Atom *a, const char *name) {
    return a && a->kind == ATOM_EXPR && a->expr.len >= 1u && a->expr.elems[0]->kind == ATOM_SYMBOL &&
           strcmp(symbol_bytes(g_symbols, atom_symbol_current_id(a->expr.elems[0])), name) == 0;
}

/* SOURCE: WHY on standard error, status 1 (pipeline:refuse) */
static int cp_refuse_plain(Arena *a, const char *source, Atom *why) {
    const char *t = cp_text(why);
    if (t) fprintf(stderr, "%s: %s\n", source, t);
    else {
        size_t n = 0;
        char *s = atom_to_source_bytes(a, why, true, &n);
        fprintf(stderr, "%s: %.*s\n", source, (int)n, s ? s : "");
    }
    return 1;
}

int cetta_compiled_pipeline_run(const char *manifest_path, const char *source_path, const char *stage,
                                int prog_argc, char *const *prog_argv) {
    Arena arena;
    SymbolTable symbol_table;
    VarInternTable var_intern_table;
    HashConsTable hashcons_table;
    arena_init(&arena);
    arena_set_runtime_kind(&arena, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    symbol_table_init(&symbol_table);
    symbol_table_init_builtins(&symbol_table, &g_builtin_syms);
    g_symbols = &symbol_table;
    var_intern_init(&var_intern_table);
    g_var_intern = &var_intern_table;
    hashcons_init(&hashcons_table);
    g_hashcons = &hashcons_table;
    arena_set_hashcons(&arena, &hashcons_table);
    CettaLanguageId prev_lang = eval_set_active_language_id(CETTA_LANGUAGE_PETTA);
    bool prev_raw = atom_print_raw_string_bytes();
    atom_print_set_raw_string_bytes(true);
    int rc = -1;

    /* the manifest's fields */
    Atom **atoms = NULL;
    int na = parse_metta_file(manifest_path, &arena, &atoms);
    Atom *root = NULL;
    for (int i = 0; i < na && !root; i++) if (cp_head(atoms[i], "gslt-language-pipeline-v1")) root = atoms[i];
    const char *name = NULL, *presentation = NULL, *refuse = NULL;
    CpStage stages[32];
    size_t ns = 0, nrun = 0;
    for (CettaExprIndex i = 1; root && i < root->expr.len && ns < 32u; i++) {
        Atom *f = root->expr.elems[i];
        if (cp_head(f, "name") && f->expr.len == 2u) name = cp_text(f->expr.elems[1]);
        else if (cp_head(f, "presentation") && f->expr.len == 2u) presentation = cp_text(f->expr.elems[1]);
        else if (cp_head(f, "refuse") && f->expr.len == 2u) refuse = cp_text(f->expr.elems[1]);
        else if ((cp_head(f, "stage") || cp_head(f, "build-stage")) && (f->expr.len == 4u || f->expr.len == 5u)) {
            bool build = cp_head(f, "build-stage");
            /* a stage's input: the stage it names, else the one before it (the source's tree first) */
            const char *before = nrun ? stages[nrun - 1u].name : NULL;
            stages[ns] = (CpStage){cp_text(f->expr.elems[1]), cp_text(f->expr.elems[3]),
                                   f->expr.len == 5u ? cp_text(f->expr.elems[4]) : before, build};
            if (!build) nrun = ns + 1u;
            ns++;
        }
    }
    CettaCompiledFn call = NULL;
    CettaCompiledChainFn chain = NULL;
    for (size_t i = 0; name && cp_languages[i].name; i++)
        if (strcmp(cp_languages[i].name, name) == 0) call = cp_languages[i].call, chain = cp_languages[i].chain;
    for (size_t i = 0; name && !call && cp_absent[i].name; i++)
        if (strcmp(cp_absent[i].name, name) == 0) {
            fprintf(stderr, "error: %s is not built into this binary (it is built with %s)\n", cp_absent[i].language,
                    cp_absent[i].setting);
            rc = 2;
            goto cleanup;
        }
    if (!call || !presentation || !nrun) goto cleanup;   /* no compiled language: the PeTTa lane's */

    /* the stage to stop at, and the stages it needs */
    const char *stop = stage && stage[0] ? stage : stages[nrun - 1u].name;
    bool needed[32] = {false};
    const char *want = stop;
    while (want) {
        size_t k = ns;
        for (size_t i = 0; i < ns; i++) if (strcmp(stages[i].name, want) == 0) k = i;
        if (k == ns) {
            if (want == stop) { fprintf(stderr, "%s: no stage %s\n", manifest_path, stop); rc = 1; goto cleanup; }
            break;
        }
        needed[k] = true;
        want = stages[k].input;
    }
    bool full = strcmp(stop, stages[nrun - 1u].name) == 0;

    char abs_manifest[PATH_MAX];
    if (!realpath(manifest_path, abs_manifest)) snprintf(abs_manifest, sizeof abs_manifest, "%s", manifest_path);
    cp_source = source_path;
    cp_manifest = abs_manifest;
    cp_argc = prog_argc > 0 && prog_argv ? prog_argc : 0;
    cp_argv = cp_argc > 0 ? prog_argv : NULL;

    /* the source read with the presentation */
    size_t slen = 0;
    char why[160];
    char *text = cetta_fs_read_file(source_path, &slen, why, sizeof why);
    if (!text) { fprintf(stderr, "%s: %s\n", source_path, why); rc = 1; goto cleanup; }
    Atom *value = cetta_syntax_read_presented(&arena, presentation, text, slen, GSLT_PRES_GROUNDING_PETTA);
    free(text);
    Atom *refused = NULL;
    if (value && cp_head(value, "Syntax:Fault") && value->expr.len >= 2u) refused = value->expr.elems[value->expr.len - 1u];

    /* the needed stages, each reading the one before it (the first the source's tree): the module runs
     * them one after another, the values between them kept as its terms (its chain); the value the
     * pipeline prints, or a stage's error, is written out */
    size_t order[32], nk = 0;
    for (size_t i = 0; i < ns; i++) if (needed[i]) order[nk++] = i;
    bool chained = chain && nk > 0 && !stages[order[0]].input;
    for (size_t q = 1; chained && q < nk; q++)
        chained = stages[order[q]].input && strcmp(stages[order[q]].input, stages[order[q - 1u]].name) == 0;
    if (!refused && chained) {
        char fnbuf[32][256];
        const char *fns[32];
        for (size_t q = 0; q < nk; q++) {
            snprintf(fnbuf[q], sizeof fnbuf[q], "%s#1", stages[order[q]].entry);
            fns[q] = fnbuf[q];
        }
        Atom *out = NULL;
        uint32_t at = 0;
        cetta_linked_crossing = false;
        bool answered = value && chain(fns, (uint32_t)nk, value, &arena, &out, &at) && out;
        if (!answered) {
            fprintf(stderr, "%s: internal error in stage %s\n", source_path, stages[order[at < nk ? at : 0]].name);
            rc = 1;
            goto cleanup;
        }
        if (cp_head(out, "Error") && out->expr.len == 3u) {
            refused = out->expr.elems[2];
        } else {
            atom_print_petta(out, stdout);
            fputc('\n', stdout);
            rc = 0;
            goto cleanup;
        }
    }
    Atom *values[32] = {NULL};
    for (size_t i = 0; !refused && i < ns; i++) {
        if (!needed[i]) continue;
        Atom *in = value;
        if (stages[i].input) {
            in = NULL;
            for (size_t k = 0; k < i; k++) if (needed[k] && strcmp(stages[k].name, stages[i].input) == 0) in = values[k];
        }
        char fn[256];
        snprintf(fn, sizeof fn, "%s#1", stages[i].entry);
        Atom *out = NULL;
        /* a value another stage reads crosses exactly (each value read back as itself); the value
         * printed is written as the PeTTa lane writes it */
        bool printed = strcmp(stages[i].name, stop) == 0;
        cetta_linked_crossing = !printed;
        bool answered = in && call(fn, &in, 1u, &arena, &out) && out;
        cetta_linked_crossing = false;
        if (!answered) {
            fprintf(stderr, "%s: internal error in stage %s\n", source_path, stages[i].name);
            rc = 1;
            goto cleanup;
        }
        if (cp_head(out, "Error") && out->expr.len == 3u) { refused = out->expr.elems[2]; break; }
        values[i] = out;
        if (printed) {
            atom_print_petta(out, stdout);
            fputc('\n', stdout);
            rc = 0;
            goto cleanup;
        }
    }
    if (refused) {
        rc = 1;
        if (!refuse) { (void)cp_refuse_plain(&arena, source_path, refused); goto cleanup; }
        char fn[256];
        snprintf(fn, sizeof fn, "%s#3", refuse);
        Atom *args[3] = {atom_string(&arena, source_path), refused, atom_bool(&arena, full)};
        Atom *out = NULL;
        cetta_linked_crossing = true;
        bool answered = call(fn, args, 3u, &arena, &out);
        cetta_linked_crossing = false;
        if (!answered) (void)cp_refuse_plain(&arena, source_path, refused);
        goto cleanup;
    }
    rc = 0;

cleanup:
    fflush(stdout);
    fflush(stderr);
    cp_source = cp_manifest = NULL;
    cp_argc = 0;
    cp_argv = NULL;
    atom_print_set_raw_string_bytes(prev_raw);
    eval_set_active_language_id(prev_lang);
    g_hashcons = NULL;
    g_var_intern = NULL;
    g_symbols = NULL;
    hashcons_free(&hashcons_table);
    var_intern_free(&var_intern_table);
    symbol_table_free(&symbol_table);
    arena_free(&arena);
    return rc;
}
