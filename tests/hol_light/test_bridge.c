#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "checked.h"
#include "hol_cetta_module.h"
#include "hol_kernel.h"
#include "hol_tcalc_graph.h"
#include "library.h"
#include "runtime_names.h"
#include "seal.h"
#include "test_util.h"
#include <time.h>
#include <pthread.h>

static bool stop;
bool eval_native_interrupted(void) { return stop; }

static Arena arena;
static CettaLibraryContext *host;

static Atom *sym(const char *s) { return atom_symbol(&arena, s); }
static Atom *str(const char *s) { return atom_string(&arena, s); }
static Atom *one(const char *s, Atom *a) { return atom_expr2(&arena, sym(s), a); }
static Atom *two(const char *s, Atom *a, Atom *b) {
    return atom_expr(&arena, (Atom *[]){sym(s), a, b}, 3);
}
static Atom *call(const char *name, Atom **args, uint32_t n) {
    char op[80];
    snprintf(op, sizeof op, "__cetta_lib_hol_%s", name);
    return cetta_hol_dispatch(host, NULL, &arena, sym(op), args, n);
}
static bool tag(Atom *a, const char *s) {
    return a && a->kind == ATOM_EXPR && a->expr.len && atom_is_symbol(a->expr.elems[0], s);
}
static bool handle(Atom *a, const char *kind) {
    return cetta_hol_test_is_value(a, kind);
}
static unsigned live_values(void) {
    return (unsigned)cetta_hol_test_live_values();
}

typedef struct {
    Atom *kernel, *term, *refl_head, *sequent_head;
    unsigned failures;
    CettaNameContext names;
} ConcurrentCheck;

static void *concurrent_checks(void *data) {
    ConcurrentCheck *work = data;
    CettaNameContext previous = cetta_name_context_current();
    cetta_name_context_install(&work->names);
    for (unsigned round = 0; round < 128; ++round) {
        Arena local;
        arena_init_detached(&local);
        Atom *args[] = {work->kernel, work->term};
        Atom *theorem = cetta_hol_dispatch(host, NULL, &local, work->refl_head, args, 2);
        if (!cetta_hol_test_is_value(theorem, "hol-thm")) ++work->failures;
        Atom *proof_args[] = {theorem};
        Atom *view = cetta_hol_dispatch(host, NULL, &local, work->sequent_head, proof_args, 1);
        if (!tag(view, "thm")) ++work->failures;
        arena_free(&local);
    }
    cetta_name_context_install(&previous);
    return NULL;
}

/* A faulty issuer returns an actual theorem for a different sequent. The
   selected Transform rule still has to protect the public theorem store. */
static bool substitute_eq_mp;
HolStatus __real_hol_EQ_MP(HolKernel *,HolRef,HolRef,HolRef *);
HolStatus __wrap_hol_EQ_MP(HolKernel *k,HolRef eq,HolRef p,HolRef *out) {
    return substitute_eq_mp ? hol_ref_dup(k,eq,out) : __real_hol_EQ_MP(k,eq,p,out);
}

static void graph_physical_result(void) {
    const char *transport=getenv("TCALC_HOL_TRANSPORT");
    if (transport && !strcmp(transport,"worker")) return;
    SECTION("Transform commit checks the independent compiled result");
    Atom *s=cetta_hol_graph_dispatch(&arena,"tcalc",(Atom *[]){sym("sealed")},1);
    Atom *d=cetta_hol_graph_dispatch(&arena,"view",(Atom *[]){s,sym("dag")},2);
    Atom *ty=cetta_hol_graph_dispatch(&arena,"type",(Atom *[]){s,str("bool"),atom_expr(&arena,NULL,0)},3);
    Atom *x=cetta_hol_graph_dispatch(&arena,"var",(Atom *[]){s,str("p"),ty},3);
    Atom *one=atom_expr(&arena,&x,1);
    Atom *premise=cetta_hol_graph_dispatch(&arena,"infer",(Atom *[]){d,sym("ASSUME"),one},3);
    Atom *equality=cetta_hol_graph_dispatch(&arena,"infer",(Atom *[]){d,sym("REFL"),one},3);
    Atom *args[]={d,sym("EQ_MP"),atom_expr(&arena,(Atom *[]){equality,premise},2)};
    substitute_eq_mp=true;
    Atom *wrong=cetta_hol_graph_dispatch(&arena,"infer",args,3);
    substitute_eq_mp=false;
    Atom *counts=cetta_hol_graph_dispatch(&arena,"stats",&s,1);
    CHECK(tag(wrong,"hol:error") && counts->kind==ATOM_EXPR && counts->expr.elems[0]->ground.ival==2);
    Atom *right=cetta_hol_graph_dispatch(&arena,"infer",args,3);
    Atom *concl=cetta_hol_graph_dispatch(&arena,"concl",&right,1);
    Atom *same=cetta_hol_graph_dispatch(&arena,"same",(Atom *[]){x,concl},2);
    CHECK(same->kind==ATOM_GROUNDED && same->ground.bval);
}
static void graph_root_lifetime(void) {
    const char *transport=getenv("TCALC_HOL_TRANSPORT");
    if (transport && !strcmp(transport,"worker") && !getenv("TCALC_HOL_BIN")) return;
    SECTION("managed Transform graph seal lifetime");
    Arena temporary;
    arena_init_detached(&temporary);
    Atom *s=cetta_hol_graph_dispatch(&arena,"tcalc",(Atom *[]){sym("sealed")},1);
    Atom *v=cetta_hol_graph_dispatch(&arena,"view",(Atom *[]){s,sym("dag")},2);
    Atom *empty=atom_expr(&temporary,NULL,0);
    Atom *ty=cetta_hol_graph_dispatch(&temporary,"type",(Atom *[]){s,str("bool"),empty},3);
    Atom *p=cetta_hol_graph_dispatch(&temporary,"var",(Atom *[]){s,str("p"),ty},3);
    Atom *q=cetta_hol_graph_dispatch(&temporary,"var",(Atom *[]){s,str("q"),ty},3);
    Atom *z1=cetta_hol_graph_dispatch(&temporary,"var",(Atom *[]){s,str("z"),ty},3);
    Atom *z2=cetta_hol_graph_dispatch(&arena,"var",(Atom *[]){s,str("z"),ty},3);
    Atom *zid=cetta_hol_graph_dispatch(&arena,"id",&z1,1);
    Atom *p_args=atom_expr(&temporary,(Atom *[]){p},1), *q_args=atom_expr(&temporary,(Atom *[]){q},1);
    /* A client that cannot receive the seal must not leave a theorem behind. */
    Atom *before=cetta_hol_graph_dispatch(&temporary,"stats",&s,1);
    cetta_seal_test_fail_allocation(1);
    Atom *failed=cetta_hol_graph_dispatch(&temporary,"infer",(Atom *[]){v,sym("ASSUME"),q_args},3);
    Atom *after=cetta_hol_graph_dispatch(&temporary,"stats",&s,1);
    CHECK(tag(failed,"hol:error") && before->kind==ATOM_EXPR && before->expr.len==3 &&
          after->kind==ATOM_EXPR && after->expr.len==3 &&
          before->expr.elems[0]->ground.ival==after->expr.elems[0]->ground.ival);
    Atom *dead=cetta_hol_graph_dispatch(&temporary,"infer",(Atom *[]){v,sym("ASSUME"),q_args},3);
    Atom *r=cetta_hol_graph_dispatch(&temporary,"infer",(Atom *[]){v,sym("REFL"),p_args},3);
    Atom *rid=cetta_hol_graph_dispatch(&arena,"id",&r,1);
    Atom *parent_args=atom_expr(&temporary,(Atom *[]){r,r},2);
    Atom *root=cetta_hol_graph_dispatch(&arena,"infer",(Atom *[]){v,sym("TRANS"),parent_args},3);
    Atom *alive=cetta_hol_graph_dispatch(&arena,"collect",&s,1);
    CHECK(dead && alive && alive->kind==ATOM_EXPR && alive->expr.len==6 &&
          alive->expr.elems[0]->ground.ival==0);
    arena_free(&temporary);
    Atom *swept=cetta_hol_graph_dispatch(&arena,"collect",&s,1);
    CHECK(swept && swept->kind==ATOM_EXPR && swept->expr.len==6 &&
          swept->expr.elems[0]->ground.ival==2 && swept->expr.elems[1]->ground.ival==1 &&
          swept->expr.elems[2]->ground.ival==1 && swept->expr.elems[3]->ground.ival==1 &&
          swept->expr.elems[4]->ground.ival==1 && swept->expr.elems[5]->ground.ival>0);
    Atom *other=cetta_hol_graph_dispatch(&arena,"id",&z2,1);
    Atom *zty=cetta_hol_graph_dispatch(&arena,"type-of",&z2,1);
    CHECK(zid->ground.ival==other->ground.ival && !tag(zty,"hol:refused") && !tag(zty,"hol:error"));
    Atom *ports=cetta_hol_graph_dispatch(&arena,"ports",&root,1);
    CHECK(ports && ports->kind==ATOM_EXPR && ports->expr.len==3 && atom_is_symbol(ports->expr.elems[0],"TRANS"));
    if (ports && ports->kind==ATOM_EXPR && ports->expr.len==3) {
        Atom *left=cetta_hol_graph_dispatch(&arena,"id",&ports->expr.elems[1],1);
        Atom *right=cetta_hol_graph_dispatch(&arena,"id",&ports->expr.elems[2],1);
        CHECK(left->ground.ival==rid->ground.ival && right->ground.ival==rid->ground.ival);
    }
}

int main(int argc, char **argv) {
    size_t node_count = 10000;
    if (argc > 2) return 2;
    if (argc == 2) {
        char *end;
        unsigned long long count = strtoull(argv[1], &end, 10);
        if (!*argv[1] || *end || !count || count > UINT32_MAX ||
            count > SIZE_MAX / sizeof(Atom *) || count > INT64_MAX / 20) return 2;
        node_count = (size_t)count;
    }
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    arena_init_detached(&arena);
    host = calloc(1, sizeof *host);
    if (!host) return 2;
    cetta_seal_test_fail_allocation(1);
    CHECK(tag(call("kernel", NULL, 0), "hol:error"));
    CHECK(live_values() == 0);
    Atom *k = call("kernel", NULL, 0);
    CHECK(handle(k, "hol-kernel"));
    if (!handle(k, "hol-kernel")) {
        arena_free(&arena); free(host);
        symbol_table_free(&symbols); g_symbols = NULL;
        return test_summary("test-hol-bridge");
    }

    SECTION("borrowed shared input and shared output");
    Atom *b = one("T", str("bool"));
    Atom *bb = atom_expr(&arena, (Atom *[]){sym("T"), str("fun"), b, b}, 4);
    Atom *f_ty = atom_expr(&arena, (Atom *[]){sym("T"), str("fun"), b, bb}, 4);
    Atom *f = two("v", str("f"), f_ty), *x = two("v", str("x"), b);
    Atom *term = x;
    for (unsigned i = 0; i < 40; ++i) term = two("A", two("A", f, term), term);
    Atom *resident = call("term", (Atom *[]){k, term}, 2);
    CHECK(handle(resident, "hol-term"));
    size_t before = arena_accounted_live_bytes(&arena);
    Atom *data = call("term-data", (Atom *[]){resident}, 1);
    size_t materialized = arena_accounted_live_bytes(&arena) - before;
    CHECK(tag(data, "A"));
    /* The expanded tree has over a trillion leaves. Each pair of child
     * occurrences must still point at the one materialized child node. */
    Atom *cursor = data;
    for (unsigned i = 0; i < 40; ++i) {
        CHECK(tag(cursor, "A") && tag(cursor->expr.elems[1], "A"));
        CHECK(cursor->expr.elems[1]->expr.elems[2] == cursor->expr.elems[2]);
        cursor = cursor->expr.elems[2];
    }
    CHECK(tag(cursor, "v"));
    CHECK(materialized < 100000);
    Atom *again = call("term", (Atom *[]){k, data}, 2);
    CHECK(handle(again, "hol-term"));
    Atom *equal = call("aconv", (Atom *[]){k, resident, again}, 3);
    CHECK(equal && equal->kind == ATOM_GROUNDED && equal->ground.gkind == GV_BOOL && equal->ground.bval);
    printf("HolBridgeSharing depth=40 expanded-leaves=1099511627776 materialized-bytes=%zu\n", materialized);

    SECTION("iterative conversion and explicit work quotas");
    Atom *unary = two("v", str("unary"), bb);
    Atom *deep = x;
    const size_t term_depth = 4096;
    for (size_t i = 0; i < term_depth; ++i) deep = two("A", unary, deep);
    Atom *deep_handle = call("term", (Atom *[]){k, deep}, 2);
    CHECK(handle(deep_handle, "hol-term"));
    Atom *deep_data = call("term-data", (Atom *[]){deep_handle}, 1);
    bool deep_ok = true;
    cursor = deep_data;
    for (size_t i = 0; i < term_depth && deep_ok; ++i) {
        deep_ok = tag(cursor, "A") && cursor->expr.len == 3 && tag(cursor->expr.elems[1], "v");
        if (deep_ok) cursor = cursor->expr.elems[2];
    }
    CHECK(deep_ok && tag(cursor, "v"));
    CHECK(handle(call("term", (Atom *[]){k, deep_data}, 2), "hol-term"));
    CHECK(atom_is_symbol(call("budget", (Atom *[]){k, atom_int(&arena, 2)}, 2), "hol:ok"));
    CHECK(tag(call("term", (Atom *[]){k, deep}, 2), "hol:error"));
    CHECK(atom_is_symbol(call("budget", (Atom *[]){k, atom_int(&arena, -1)}, 2), "hol:ok"));
    CHECK(handle(call("term", (Atom *[]){k, deep}, 2), "hol-term"));
    /* Quote envelopes stress the host walk beyond the kernel's recursive
     * term height without constructing a deeper logical term. */
    Arena literal_source;
    arena_init_detached(&literal_source);
    Atom *quoted = x;
    const size_t quote_depth = 1000001;
    for (size_t i = 0; i < quote_depth; ++i)
        quoted = atom_expr2(&literal_source, sym("quote"), quoted);
    Atom *quoted_handle = call("term", (Atom *[]){k, quoted}, 2);
    CHECK(handle(quoted_handle, "hol-term"));
    arena_free(&literal_source);
    CHECK(tag(call("term-data", (Atom *[]){quoted_handle}, 1), "v"));
    Atom *deep_cycle = two("A", unary, x);
    Atom *wrapped_cycle = deep_cycle;
    for (size_t i = 0; i < term_depth; ++i) wrapped_cycle = one("quote", wrapped_cycle);
    deep_cycle->expr.elems[2] = wrapped_cycle;
    CHECK(tag(call("term", (Atom *[]){k, wrapped_cycle}, 2), "hol:error"));
    printf("HolBridgeDepth logical=%zu literal-envelopes=%zu\n", term_depth, quote_depth);

    SECTION("cycles, interruption and retry");
    Atom *cycle = two("A", f, x);
    cycle->expr.elems[2] = cycle;
    CHECK(tag(call("term", (Atom *[]){k, cycle}, 2), "hol:error"));
    stop = true;
    CHECK(tag(call("refl", (Atom *[]){k, resident}, 2), "hol:error"));
    stop = false;
    Atom *th = call("refl", (Atom *[]){k, resident}, 2);
    CHECK(handle(th, "hol-thm"));

    SECTION("borrowed proof rows, sparse IDs and repeated premise edges");
    Arena source;
    arena_init_detached(&source);
    Atom *eq_ty = atom_expr(&arena, (Atom *[]){sym("T"), str("fun"), b, bb}, 4);
    Atom *eq_xx = two("A", two("A", two("c", str("="), eq_ty), x), x);
    Atom *empty = atom_expr(&arena, NULL, 0);
    Atom *claim = two("thm", empty, eq_xx);
    Atom *refl_request = one("REFL", x), *trans_request = atom_expr(&arena, (Atom *[]){sym("TRANS")}, 1);
    Atom **nodes = calloc(node_count, sizeof *nodes);
    if (!nodes) return 2;
    for (size_t i = 0; i < node_count; ++i) {
        Atom *parent = i ? atom_int(&source, (int64_t)((i - 1) * 17 + 3)) : NULL;
        Atom *parents = i ? atom_expr2(&source, parent, parent) : empty;
        nodes[i] = atom_expr(&source, (Atom *[]){sym("HolNode"), atom_int(&source, (int64_t)(i * 17 + 3)),
                            i ? trans_request : refl_request, parents, claim}, 5);
    }
    Atom *rows = atom_expr(&source, nodes, (CettaExprLen)node_count);
    Atom *root_id = atom_int(&arena, (int64_t)((node_count - 1) * 17 + 3));
    unsigned handles_before = live_values();
    size_t source_bytes = arena_accounted_live_bytes(&source);
    before = arena_accounted_live_bytes(&arena);
    struct timespec started, finished;
    if (clock_gettime(CLOCK_MONOTONIC, &started)) return 2;
    Atom *root = call("check-dag", (Atom *[]){k, rows, root_id}, 3);
    if (clock_gettime(CLOCK_MONOTONIC, &finished)) return 2;
    double elapsed_ms = (double)(finished.tv_sec - started.tv_sec) * 1000.0 +
                        (double)(finished.tv_nsec - started.tv_nsec) / 1000000.0;
    size_t publication_bytes = arena_accounted_live_bytes(&arena) - before;
    CHECK(handle(root, "hol-thm"));
    CHECK(live_values() == handles_before + 1);
    CHECK(publication_bytes < 4096); /* no copied source rows in the output arena */
    CHECK(arena_accounted_live_bytes(&source) == source_bytes);
    bool unchanged = true;
    for (size_t i = 0; i < node_count; ++i)
        unchanged = unchanged && rows->expr.elems[i] == nodes[i] &&
                    nodes[i]->expr.elems[4] == claim &&
                    nodes[i]->expr.elems[1]->ground.ival == (int64_t)(i * 17 + 3);
    CHECK(unchanged);
    /* A late invalid claim publishes nothing and leaves the earlier root live. */
    nodes[node_count - 1]->expr.elems[4] = two("thm", empty, x);
    CHECK(tag(call("check-dag", (Atom *[]){k, rows, root_id}, 3), "hol:refused"));
    CHECK(live_values() == handles_before + 1);
    nodes[node_count - 1]->expr.elems[4] = claim;
    free(nodes);
    arena_free(&source);
    CHECK(tag(call("sequent", (Atom *[]){root}, 1), "thm"));
    CHECK(handle(root, "hol-thm")); /* source storage has actually been released */
    printf("HolBridgeProofDag nodes=%zu source-bytes=%zu output-arena-bytes=%zu query-ms=%.3f\n",
           node_count, source_bytes, publication_bytes, elapsed_ms);

    SECTION("immutable checking environments and nested theory changes");
    Atom *checkpoint = call("checkpoint", (Atom *[]){k}, 1);
    CHECK(handle(checkpoint, "hol-env"));
    Atom *one_row = atom_expr(&arena, (Atom *[]){
        atom_expr(&arena, (Atom *[]){sym("HolNode"), atom_int(&arena, 7),
                                   refl_request, empty, claim}, 5)}, 1);
    Atom *seven = atom_int(&arena, 7);
    Atom *at_old = call("check-dag-at", (Atom *[]){checkpoint, one_row, seven}, 3);
    CHECK(handle(at_old, "hol-thm"));
    Atom *at_admitted = call("admits-at", (Atom *[]){checkpoint, at_old}, 2);
    CHECK(at_admitted && at_admitted->kind == ATOM_GROUNDED &&
          at_admitted->ground.gkind == GV_BOOL && at_admitted->ground.bval);
    CHECK(atom_is_symbol(call("new-constant", (Atom *[]){k, str("later"), b}, 3), "hol:ok"));
    Atom *later = two("c", str("later"), b);
    Atom *later_value = call("term", (Atom *[]){k, later}, 2);
    CHECK(handle(later_value, "hol-term"));
    Atom *new_row = atom_expr(&arena, (Atom *[]){
        atom_expr(&arena, (Atom *[]){sym("HolNode"), seven, one("REFL", later), empty}, 4)}, 1);
    CHECK(handle(call("check-dag", (Atom *[]){k, new_row, seven}, 3), "hol-thm"));
    CHECK(tag(call("check-dag-at", (Atom *[]){checkpoint, new_row, seven}, 3), "hol:refused"));
    /* A sealed term is authentic, but not thereby available in an older
     * environment. It cannot bypass the declaration-history check. */
    Atom *borrowed_row = atom_expr(&arena, (Atom *[]){
        atom_expr(&arena, (Atom *[]){sym("HolNode"), seven, one("REFL", later_value), empty}, 4)}, 1);
    CHECK(tag(call("check-dag-at", (Atom *[]){checkpoint, borrowed_row, seven}, 3), "hol:refused"));
    CHECK(handle(call("check-dag-at", (Atom *[]){checkpoint, one_row, seven}, 3), "hol-thm"));
    /* Checking the old world must leave the new current world intact. */
    CHECK(handle(call("term", (Atom *[]){k, later}, 2), "hol-term"));
    Atom *other_kernel = call("kernel", NULL, 0);
    Atom *other_env = call("checkpoint", (Atom *[]){other_kernel}, 1);
    CHECK(tag(call("admits-at", (Atom *[]){other_env, at_old}, 2), "hol:refused"));
    CHECK(tag(call("check-dag-at", (Atom *[]){sym("forged-environment"), one_row, seven}, 3), "hol:error"));

    SECTION("equal spelling names do not identify different definition histories");
    CHECK(atom_is_symbol(call("restore", (Atom *[]){k, checkpoint}, 2), "hol:ok"));
    Atom *branch_name = two("v", str("branch_identity"), bb);
    Atom *eq_bb_type = atom_expr(&arena, (Atom *[]){sym("T"), str("fun"), bb,
        atom_expr(&arena, (Atom *[]){sym("T"), str("fun"), bb, b}, 4)}, 4);
    Atom *define_head = two("A", two("c", str("="), eq_bb_type), branch_name);
    CHECK(handle(call("new-definition", (Atom *[]){k, two("A", define_head, two("L", x, x))}, 2), "hol-thm"));
    Atom *left_env = call("checkpoint", (Atom *[]){k}, 1);
    Atom *branch_constant = two("c", str("branch_identity"), bb);
    Atom *left_term = call("term", (Atom *[]){k, branch_constant}, 2);
    CHECK(handle(left_term, "hol-term"));
    CHECK(atom_is_symbol(call("restore", (Atom *[]){k, checkpoint}, 2), "hol:ok"));
    CHECK(handle(call("new-definition", (Atom *[]){k,
        two("A", define_head, two("L", x, eq_xx))}, 2), "hol-thm"));
    Atom *right_env = call("checkpoint", (Atom *[]){k}, 1);
    Atom *branch_rows = atom_expr(&arena, (Atom *[]){
        atom_expr(&arena, (Atom *[]){sym("HolNode"), seven, one("REFL", branch_constant), empty}, 4)}, 1);
    Atom *left_proof = call("check-dag-at", (Atom *[]){left_env, branch_rows, seven}, 3);
    Atom *right_proof = call("check-dag-at", (Atom *[]){right_env, branch_rows, seven}, 3);
    CHECK(handle(left_proof, "hol-thm") && handle(right_proof, "hol-thm"));
    Atom *right_admits_left = call("admits-at", (Atom *[]){right_env, left_proof}, 2);
    CHECK(right_admits_left && right_admits_left->kind == ATOM_GROUNDED &&
          right_admits_left->ground.gkind == GV_BOOL && !right_admits_left->ground.bval);
    Atom *branch_borrow = atom_expr(&arena, (Atom *[]){
        atom_expr(&arena, (Atom *[]){sym("HolNode"), seven, one("REFL", left_term), empty}, 4)}, 1);
    CHECK(tag(call("check-dag-at", (Atom *[]){right_env, branch_borrow, seven}, 3), "hol:refused"));
    CHECK(handle(call("check-dag-at", (Atom *[]){left_env, branch_borrow, seven}, 3), "hol-thm"));

    SECTION("shared sealed session across independent calling arenas");
    pthread_t threads[4];
    ConcurrentCheck work[4];
    unsigned created = 0;
    Atom *refl_head = sym("__cetta_lib_hol_refl");
    Atom *sequent_head = sym("__cetta_lib_hol_sequent");
    unsigned concurrent_before = live_values();
    for (unsigned i = 0; i < 4; ++i) {
        work[i] = (ConcurrentCheck){k, x, refl_head, sequent_head, 0,
                                    cetta_name_context_current()};
        if (pthread_create(&threads[i], NULL, concurrent_checks, &work[i])) break;
        ++created;
    }
    CHECK(created == 4);
    for (unsigned i = 0; i < created; ++i) {
        CHECK(pthread_join(threads[i], NULL) == 0);
        CHECK(work[i].failures == 0);
    }
    CHECK(live_values() == concurrent_before);

    SECTION("atomic publication of both type-definition theorems");
    Atom *identity = two("L", x, x);
    Atom *witness = call("refl", (Atom *[]){k, identity}, 2);
    CHECK(handle(witness, "hol-thm"));
    unsigned live = live_values();
    Atom *args[] = {k, str("unit_type"), str("unit_abs"), str("unit_rep"), witness};
    cetta_seal_test_fail_allocation(2);
    Atom *failed = call("new-type-definition", args, 5);
    CHECK(tag(failed, "hol:error"));
    CHECK(live_values() == live); /* no leaked first theorem handle */
    Atom *result = call("new-type-definition", args, 5);
    CHECK(result && result->kind == ATOM_EXPR && result->expr.len == 2);
    if (result && result->kind == ATOM_EXPR && result->expr.len == 2) {
        CHECK(handle(result->expr.elems[0], "hol-thm"));
        CHECK(handle(result->expr.elems[1], "hol-thm"));
        Atom *admitted = call("admits", (Atom *[]){k, result->expr.elems[0]}, 2);
        CHECK(admitted && admitted->kind == ATOM_GROUNDED && admitted->ground.bval);
    }

    SECTION("retained sessions keep the selected backend");
    CHECK(cetta_hol_test_compiled_calls(k) == 0);
    CHECK(cetta_check_configure("kernel.hol=reference", "test", stderr));
    Atom *reference = call("kernel", NULL, 0);
    CHECK(handle(reference, "hol-kernel"));
    CHECK(handle(call("refl", (Atom *[]){reference, x}, 2), "hol-thm"));
    CHECK(cetta_hol_test_compiled_calls(reference) > 0);
    CHECK(handle(call("refl", (Atom *[]){k, x}, 2), "hol-thm"));
    CHECK(cetta_hol_test_compiled_calls(k) == 0);

    SECTION("kernel.hol=native is refused: the native kernel is no peer mode");
    {
        CettaCheckMode before = cetta_check_mode(CETTA_CHECK_KERNEL_HOL);
        FILE *quiet = tmpfile();
        CHECK(quiet != NULL);
        if (quiet) {
            CHECK(!cetta_check_configure("kernel.hol=native", "test", quiet));
            CHECK(!cetta_check_configure("kernel.hol=native-oracle", "test", quiet));
            fclose(quiet);
        }
        CHECK(cetta_check_mode(CETTA_CHECK_KERNEL_HOL) == before);
        CHECK(handle(call("kernel", NULL, 0), "hol-kernel"));
    }

    graph_root_lifetime();
    graph_physical_result();
    arena_free(&arena);
    CHECK(live_values() == 0);
    free(host);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    return test_summary("test-hol-bridge");
}
