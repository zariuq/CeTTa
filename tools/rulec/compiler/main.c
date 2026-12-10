/* main.c - see rulec.h */
#include "rulec.h"

/* The compiler, once per process (its state is global): the options of the command line.  Returns 0
 * when the module was compiled, 1 when a check failed, 2 when the input was refused. */
int rulec_main(int argc, char **argv) {
    jmp_buf refused;
    rulec_die_jump = &refused;
    if (setjmp(refused)) { rulec_die_jump = NULL; return 2; }
    if (argc == 4 && !strcmp(argv[2], "--emit-tcalc-catalogue")) {
        load_wire(argv[1]);
        if (nerrors) { rulec_die_jump = NULL; return 1; }
        emit_tcalc_catalogue(argv[3]);
        rulec_die_jump = NULL;
        return 0;
    }
    if (argc == 5 && !strcmp(argv[2], "--emit-tcalc-native")) {
        load_wire(argv[1]);
        if (nerrors) { rulec_die_jump = NULL; return 1; }
        emit_tcalc_native(argv[3], argv[4]);
        rulec_die_jump = NULL;
        return 0;
    }
    const char *wire = NULL, *census = NULL, *census_tsv = NULL, *dag = NULL, *emit = NULL, *emit_h = NULL;
    const char *emit_wire = NULL;
    const char *binder_inputs[16]; int nbinder_inputs = 0;
    const char *binder_rt = NULL;
    const char *emit_flat_tcalc = NULL, *emit_bindings = NULL;
    const char *emit_reference = NULL;
    const char *emit_call_schedule = NULL;
    bool input_tcalc = false, input_tcalc_binder = false, input_tcalc_paper = false;
    bool discard_step_outputs = false;
    bool trace_call_ports = false;
    bool checked_admissions = false;
    const char *split_command_input = NULL;
    const char *tcalc_step = NULL, *emit_tcalc = NULL;
    const char *native_sorts[16]; int nns = 0;
    const char *native_op_specs[64]; int nos = 0;
    const char *law_specs[64]; int nls = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--census") && i + 1 < argc) census = argv[++i];
        else if (!strcmp(argv[i], "--census-tsv") && i + 1 < argc) census_tsv = argv[++i];
        else if (!strcmp(argv[i], "--dag") && i + 1 < argc) dag = argv[++i];
        else if (!strcmp(argv[i], "--emit") && i + 1 < argc) emit = argv[++i];
        else if (!strcmp(argv[i], "--emit-h") && i + 1 < argc) emit_h = argv[++i];
        else if (!strcmp(argv[i], "--emit-wire") && i + 1 < argc) emit_wire = argv[++i];
        else if (!strcmp(argv[i], "--tcalc")) input_tcalc = true;
        else if (!strcmp(argv[i], "--tcalc-binder")) input_tcalc_binder = true;
        else if (!strcmp(argv[i], "--tcalc-paper")) input_tcalc_paper = true;
        else if (!strcmp(argv[i], "--discard-step-outputs")) discard_step_outputs = true;
        else if (!strcmp(argv[i], "--split-command-input") && i + 1 < argc) split_command_input = argv[++i];
        else if (!strcmp(argv[i], "--emit-flat-tcalc") && i + 1 < argc) emit_flat_tcalc = argv[++i];
        else if (!strcmp(argv[i], "--emit-reference") && i + 1 < argc) emit_reference = argv[++i];
        else if (!strcmp(argv[i], "--emit-call-schedule") && i + 1 < argc) emit_call_schedule = argv[++i];
        else if (!strcmp(argv[i], "--trace-call-ports")) trace_call_ports = true;
        else if (!strcmp(argv[i], "--checked-admissions")) checked_admissions = true;
        else if (!strcmp(argv[i], "--emit-bindings") && i + 1 < argc) emit_bindings = argv[++i];
        else if (!strcmp(argv[i], "--binder-rt") && i + 1 < argc) binder_rt = argv[++i];
        else if (!strcmp(argv[i], "--emit-tcalc-step") && i + 2 < argc) {
            tcalc_step = argv[++i];
            emit_tcalc = argv[++i];
        }
        else if (!strcmp(argv[i], "--safepoint") && i + 1 < argc) safepoint_name = argv[++i];
        else if (!strcmp(argv[i], "--no-musttail")) no_musttail = true;
        else if (!strcmp(argv[i], "--collection-report") && i + 1 < argc) collection_report = argv[++i];
        else if (!strcmp(argv[i], "--census-only")) census_only = true;
        else if (!strcmp(argv[i], "--functional")) functional_only = true;
        else if (!strcmp(argv[i], "--cache-constants")) cache_constants = true;
        else if (!strcmp(argv[i], "--compact")) compact_code = true;
        else if (!strcmp(argv[i], "--include-rt") && i + 1 < argc) include_rt = argv[++i];
        else if ((!strcmp(argv[i], "--blocks") || !strcmp(argv[i], "--bindings")) && i + 1 < argc) blocks_file = argv[++i];
        else if (!strcmp(argv[i], "--component-prefix") && i + 1 < argc) component_prefix = argv[++i];
        else if (!strcmp(argv[i], "--source-digest") && i + 1 < argc) source_digest = argv[++i];
        else if (!strcmp(argv[i], "--native-sort") && i + 1 < argc) native_sorts[nns++] = argv[++i];
        else if (!strcmp(argv[i], "--native-op") && i + 1 < argc) native_op_specs[nos++] = argv[++i];
        else if (!strcmp(argv[i], "--refl-law") && i + 1 < argc) law_specs[nls++] = argv[++i];
        else if (!strcmp(argv[i], "--layers") && i + 1 < argc) {
            char *s = xstrdup(argv[++i]);
            for (char *t = strtok(s, ","); t && nlayers < MAXLAYERS; t = strtok(NULL, ",")) {
                char *eq = strchr(t, '=');
                if (!eq) die("bad --layers");
                *eq = 0;
                layer_name[nlayers] = t; layer_first[nlayers++] = eq + 1;
            }
        } else if (argv[i][0] != '-') {
            if (!wire) wire = argv[i];
            if (nbinder_inputs < 16) binder_inputs[nbinder_inputs++] = argv[i];
            else die("too many input files");
        }
        else die("usage: rulec WIRE [--emit-tcalc-catalogue FILE | --emit-tcalc-native ENTRY FILE] or rulec WIRE [--census F] [--census-tsv F] [--dag F] [--emit F.c] [--emit-h F.h] [--emit-tcalc-step JUDGMENT FILE] [--layers L=label,...] [--safepoint J] [--functional] [--native-sort S=kind(...)] [--native-op J=fn[:why]]");
    }
    if (input_tcalc_paper) {
        if (!wire || nbinder_inputs != 1) die("tcalc-paper: expected exactly one input file");
        if (emit_call_schedule && !emit) die("--emit-call-schedule requires --emit");
        if (trace_call_ports && !emit) die("--trace-call-ports requires --emit");
        if (checked_admissions && !emit) die("--checked-admissions requires --emit");
        compile_tcalc_paper(wire, emit_flat_tcalc, emit_bindings, emit, emit_h, binder_rt,
                            emit_reference, emit_call_schedule, discard_step_outputs,
                            split_command_input, trace_call_ports, checked_admissions);
        rulec_die_jump = NULL;
        return 0;
    }
    if (emit_reference) die("--emit-reference requires --tcalc-paper");
    if (discard_step_outputs) die("--discard-step-outputs requires --tcalc-paper");
    if (split_command_input) die("--split-command-input requires --tcalc-paper");
    if (emit_call_schedule) die("--emit-call-schedule requires --tcalc-paper");
    if (trace_call_ports) die("--trace-call-ports requires --tcalc-paper");
    if (checked_admissions) die("--checked-admissions requires --tcalc-paper");
    if (input_tcalc_binder) {
        compile_tcalc_binder(binder_inputs, nbinder_inputs, blocks_file, emit, emit_h, binder_rt);
        rulec_die_jump = NULL;
        return 0;
    }
    if (!wire) die("no wire file");
    if (nbinder_inputs > 1) die("multiple input files require --tcalc-binder");
    if (input_tcalc) load_tcalc_demand(wire);
    else load_wire(wire);
    flatten_calls();
    check_heads();
    for (int i = 0; i < nns; i++) parse_native_sort(native_sorts[i]);
    if (blocks_file) read_blocks(blocks_file);
    if (emit_wire) write_wire_file(emit_wire);
    check_rules();
    if (nerrors) { fprintf(stderr, "rulec: %d check failures; nothing emitted\n", nerrors); rulec_die_jump = NULL; return 1; }
    check_reps();
    apply_tests();
    apply_blocks();
    apply_folds();
    for (int i = 0; i < nos; i++) {
        char *s = xstrdup(native_op_specs[i]), *eq = strchr(s, '='), *colon;
        if (!eq) die("bad --native-op");
        *eq = 0;
        colon = strchr(eq + 1, ':');
        if (colon) *colon = 0;
        int c = map_get(&ctor_map, s);
        if (c < 0 || !ctors[c].defined) die("--native-op: %s is not a judgment", s);
        NativeOp op = {c, eq + 1, colon ? colon + 1 : NULL, xstrdup(s),
            colon && !strncmp(colon + 1, "proved", 6) ? "proved" : colon && !strncmp(colon + 1, "trusted", 7) ? "trusted" : "checked", NULL};
        VEC_PUSH(native_ops, nnative_ops, native_op_cap, op);
    }
    assign_layers();
    build_dags();
    analyse_determinism();
    analyse_calls();
    check_safepoint();
    apply_laws();
    /* laws need the coverage analysis */
    for (int i = 0; i < nls; i++) {
        /* J=RESULT[@justification]: J has two arguments of one sort; RESULT is a nullary constructor of J's sort */
        char *s = xstrdup(law_specs[i]), *eq = strchr(s, '='), *colon;
        if (!eq) die("bad --refl-law");
        *eq = 0;
        colon = strchr(eq + 1, '@');
        if (colon) *colon = 0;
        int c = map_get(&ctor_map, s), r = map_get(&ctor_map, eq + 1);
        if (c < 0 || !ctors[c].defined || ctors[c].arity != 2 || ctors[c].asort[0] != ctors[c].asort[1])
            die("--refl-law: %s is not a judgment of two arguments of one sort", s);
        if (r < 0 || ctors[r].defined || ctors[r].arity != 0 || ctors[r].sort != ctors[c].sort)
            die("--refl-law: %s is not a nullary constructor of %s's sort", eq + 1, s);
        if (native_op_of(c) >= 0) die("--refl-law: %s already has a native operation", s);
        if (!ctors[c].complete) die("--refl-law: %s does not cover every input, so it cannot be reflexive on every input", s);
        laws[nlaws++] = (Law){c, r, colon ? colon + 1 : NULL, xstrdup(s), colon && !strncmp(colon + 1, "proved", 6) ? "proved" : "checked", LAW_REFL, -1};
    }
    /* answers kept, blocks, laws and the safepoint are for judgments of at most one result */
    for (int c = 0; c < nctors; c++) {
        if (!ctors[c].nondet) continue;
        if (ctors[c].memo) die("memo: %s may give several results", ctors[c].name);
        if (native_op_of(c) >= 0) die("block: %s may give several results", ctors[c].name);
        if (law_of(c) >= 0) die("law: %s may give several results", ctors[c].name);
        if (c == safepoint_ctor) die("safepoint: %s may give several results", ctors[c].name);
        if (ctors[c].region) die("region: %s may give several results", ctors[c].name);
    }
    if (safepoint_ctor >= 0 && ctors[safepoint_ctor].region) die("region: %s is the safepoint", ctors[safepoint_ctor].name);
    if (nerrors) { fprintf(stderr, "rulec: %d check failures; nothing emitted\n", nerrors); rulec_die_jump = NULL; return 1; }
    int nj = 0, nnd = 0;
    for (int c = 0; c < nctors; c++) if (ctors[c].defined) { nj++; if (ctors[c].nondet) nnd++; }
    fprintf(stderr, "rulec: %s/%s: %d sorts, %d constructors, %d judgments (%d nondet), %d rules, %d DAG nodes, %d occurrences\n",
            module_name, theory_name, nsorts, nctors, nj, nnd, nrules, nnodes, noccs);
    number_trmc();
    if (census) { write_census(census, census_tsv); write_census_blocks(census); }
    if (dag) { write_dag(dag); write_block_table(dag, "a"); }
    if ((emit || emit_tcalc) && census_only) die("--census-only: nothing is emitted");
    if (emit_tcalc) emit_tcalc_step(tcalc_step, emit_tcalc);
    if (emit) emit_c(emit, emit_h, wire);
    rulec_die_jump = NULL;
    return 0;
}

#ifndef RULEC_LIBRARY
int main(int argc, char **argv) { return rulec_main(argc, argv); }
#endif
