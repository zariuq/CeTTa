#include "tcalc_context.h"
#include "tcalc_collection.h"
#include "tcalc_syntax.h"

#include <assert.h>
#include <string.h>

static void check_collection(const char *text) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(program);
    size_t count;
    const TcTerm *inputs = tc_program_atoms(program, &count);
    assert(count > 0);
    TcInterpretation step = {.step = TC_STEP_ONE, .budget = 100000};
    TcOutcomes *moves = tc_successors(program, &step, inputs, 1);
    assert(moves && tc_outcomes_finished(moves));
    assert(tc_outcomes_count(moves) == count - 1);
    const ProgramView no_laws = {0};
    for (size_t i = 1; i < count; ++i) {
        uint64_t remaining = step.budget;
        TcTerm value;
        assert(tc_normalize_value(terms, inputs[i], false, &no_laws, &value, &remaining) == TC_DECIDED_ADMITTED);
        bool seen = false;
        for (size_t j = 0; j < tc_outcomes_count(moves); ++j) {
            size_t n;
            const TcTerm *result = tc_outcome_atoms(moves, j, &n);
            assert(n == 1);
            if (result[0] == value) seen = true;
        }
        if (!seen) {
            tc_print(terms, value, stderr);
            fputc('\n', stderr);
        }
        assert(seen);
    }
    tc_outcomes_free(moves);
    tc_program_free(program);
    tc_terms_free(terms);
}

static void check_refused(const char *text, const char *reason) {
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcDeclarations declarations;
    TcSyntaxError error = {0};
    TcProgram *program = tc_read_program(terms, text, strlen(text), &declarations, &error);
    assert(!program && strstr(error.message, reason));
    tc_terms_free(terms);
}

int main(void) {
    const char *source =
        "(native-binder lam)\n"
        "(context Lam 0 body)\n"
        "(context Pair each)\n"
        "(rewrite Beta (App (Lam (a. (@apply $body a))) $arg) ~> (@apply $body $arg))\n"
        "(Lam (x. (App (Lam (y. (Lam (z. (Pair y x))))) x)))\n"
        "(Lam (a. (Lam (b. (Pair a a)))))\n"
        "(App (Lam (z. z)) Goal)\n"
        "Goal\n"
        "(Quote (App (Lam (z. z)) Goal))\n"
        "(Pair (App (Lam (z. z)) Left) (App (Lam (z. z)) Right))\n"
        "(Pair (x. (App (Lam (y. y)) x)) Inert)\n";
    TcTerms *terms = tc_terms_new();
    assert(terms);
    TcSyntaxError error = {0};
    TcDeclarations declarations;
    TcProgram *program = tc_read_program(terms, source, strlen(source), &declarations, &error);
    assert(program);
    size_t count;
    const TcTerm *atoms = tc_program_atoms(program, &count);
    assert(count == 7 && tc_program_rules(program) == 1);
    TcInterpretation step = {.step = TC_STEP_ONE, .budget = 100000};
    uint64_t remaining = step.budget;
    TcTerm result = 0;
    const uint32_t under_binder[] = {0, 0};
    assert(tc_contract_at(program, 0, &step, atoms[0], under_binder, 2, &result, &remaining) == TC_DECIDED_ADMITTED);
    assert(result == atoms[1]);
    assert(tc_contract_at(program, 0, &step, atoms[2], NULL, 0, &result, &remaining) == TC_DECIDED_ADMITTED);
    assert(result == atoms[3]);
    const uint32_t missing[] = {0, 1};
    assert(tc_contract_at(program, 0, &step, atoms[0], missing, 2, &result, &remaining) == TC_DECIDED_DECLINED);
    assert(result == 0);
    remaining = 1;
    assert(tc_contract_at(program, 0, &step, atoms[0], under_binder, 2, &result, &remaining) == TC_DECIDED_INTERRUPTED);
    assert(result == 0);
    TcOutcomes *moves = tc_successors(program, &step, &atoms[0], 1);
    assert(moves && tc_outcomes_finished(moves) && tc_outcomes_count(moves) == 1);
    size_t produced;
    const TcTerm *next = tc_outcome_atoms(moves, 0, &produced);
    assert(produced == 1 && next[0] == atoms[1]);
    tc_outcomes_free(moves);
    moves = tc_successors(program, &step, &atoms[4], 1);
    assert(moves && tc_outcomes_finished(moves) && tc_outcomes_count(moves) == 0);
    tc_outcomes_free(moves);
    moves = tc_successors(program, &step, &atoms[5], 1);
    assert(moves && tc_outcomes_finished(moves) && tc_outcomes_count(moves) == 2);
    tc_outcomes_free(moves);
    moves = tc_successors(program, &step, &atoms[6], 1);
    assert(moves && tc_outcomes_finished(moves) && tc_outcomes_count(moves) == 0);
    tc_outcomes_free(moves);
    tc_program_free(program);
    tc_terms_free(terms);

    check_collection(
        "(rewrite Pick (bag (Box (bag (Actor $x) (@rest $inner))) (Target $x) (@rest $outer))\n"
        "   ~> (bag (Took $x $inner) (@rest $outer)))\n"
        "(bag (Box (bag (Actor A) Mid (Actor B))) (Target A) Out (Target B))\n"
        "(bag (Took A (bag Mid (Actor B))) Out (Target B))\n"
        "(bag (Took B (bag (Actor A) Mid)) (Target A) Out)\n");
    check_collection(
        "(rewrite Cover (set $x $x (@rest $residual)) ~> (Observed $residual))\n"
        "(set A A)\n"
        "(Observed (set))\n"
        "(Observed (set A))\n");
    check_collection(
        "(rewrite NeedTwo (bag $x $x (@rest $residual)) ~> (Observed $residual))\n"
        "(bag A)\n");
    check_collection(
        "(rewrite Duplicate (Input $x) ~> (set $x $x))\n"
        "(Input A)\n"
        "(set A)\n");
    check_collection(
        "(rewrite Rotate (vec $first (@rest $tail)) ~> (vec (@rest $tail) $first))\n"
        "(vec A B C)\n"
        "(vec B C A)\n");
    check_collection(
        "(native-binder lam)\n"
        "(context Lam 0 body)\n"
        "(rewrite Communicate (bag (Send $x $y) (Receive $x (z. (@apply $body z))) (@rest $other))\n"
        "   ~> (bag (@apply $body $y) (@rest $other)))\n"
        "(Lam (x. (bag (Send x x) Untouched (Receive x (y. (Lam (z. (Pair x y))))))))\n"
        "(Lam (x. (bag Untouched (Lam (z. (Pair x x))))))\n");
    check_collection(
        "(collection bag flatten (unit Zero))\n"
        "(rewrite Split (Wrap (bag $a X)) ~> (Done $a))\n"
        "(Wrap (bag X A (bag Zero B)))\n"
        "(Done (bag A B))\n");
    check_collection(
        "(collection bag flatten (unit Zero))\n"
        "(rewrite Split (Wrap (bag Zero $a X)) ~> (Done $a))\n"
        "(Wrap (bag X A B))\n"
        "(Done (bag A B))\n");
    check_collection(
        "(rewrite Split (Wrap (bag $a X)) ~> (Done $a))\n"
        "(Wrap (bag X A Zero B))\n");
    check_collection(
        "(collection vec flatten (unit Zero))\n"
        "(rewrite Split (Wrap (vec $parts X)) ~> (Done $parts))\n"
        "(Wrap (vec A (vec Zero B) X))\n"
        "(Done (vec A B))\n");
    check_collection(
        "(collection vec flatten (unit Zero))\n"
        "(rewrite Split (Wrap (vec $parts X)) ~> (Done $parts))\n"
        "(Wrap (vec A X B))\n");
    check_collection(
        "(collection bag flatten (unit Zero))\n"
        "(context bag each)\n"
        "(rewrite Join (bag A B) ~> D)\n"
        "(bag A B C)\n"
        "(bag C D)\n");
    check_collection(
        "(collection bag flatten (unit Zero))\n"
        "(rewrite Join (bag A B) ~> D)\n"
        "(bag A B C)\n");
    check_collection(
        "(collection vec flatten (unit Zero))\n"
        "(context vec each)\n"
        "(rewrite Join (vec A B) ~> D)\n"
        "(vec Before A B After)\n"
        "(vec Before D After)\n");
    check_collection(
        "(equation Reflect (Quote (Drop $n)) = $n)\n"
        "(rewrite Agree (Pair $n $n) ~> Equal)\n"
        "(Pair (Quote (Drop A)) A)\n"
        "Equal\n");
    check_collection(
        "(equation Reflect $n = (Quote (Drop $n)))\n"
        "(rewrite Agree (Pair $n $n) ~> Equal)\n"
        "(Pair (Drop (Quote A)) A)\n");
    check_refused(
        "(equation Reflect (Quote (Drop $n)) = $n)\n"
        "(rewrite Look (Quote $p) ~> (Found $p))\n",
        "inspects its erased constructor");
    check_refused(
        "(equation Reflect (Quote (Drop $n)) = $n)\n"
        "(context Quote 0)\n",
        "inspects its erased constructor");
    check_collection(
        "(collection ProcSet set (sort ProcSet))\n"
        "(collection GuardSet set (sort GuardSet))\n"
        "(collection (HashSet Proc) set (sort (HashSet Proc)))\n"
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Comm (Par (Send $x) (Recv $x) (@rest $r)) ~> (Done $r))\n"
        "(Par (Choice ((HashBag Guard) Alone)) (Send N) (Recv N))\n"
        "(Done ((HashBag Proc) (Choice ((HashBag Guard) Alone))))\n");
    check_collection(
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "((HashBag Guard) Alone)\n");
    check_collection(
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Splice (Input $r) ~> (Par (@rest $r)))\n"
        "(Input ((HashBag Guard) Alone))\n");
    check_refused(
        "(collection (HashSet Proc) set (sort (HashSet Proc)))\n"
        "(collection Par bag flatten (unit Zero) (rest (HashSet Proc)) (sort Proc))\n",
        "a plain remainder carrier of the same kind");
    check_collection(
        "(result-sort GuardLeaf Guard)\n"
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "(GuardLeaf)\n");
    check_collection(
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "((Free Guard) g)\n");
    check_collection(
        "(native-binder lam)\n"
        "(result-sort Binder Scope)\n"
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(context Binder 0 (body Proc))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "(Binder (x. x))\n"
        "(Binder (x. (Found x)))\n");
    check_collection(
        "(native-binder lam)\n"
        "(result-sort Binder Scope)\n"
        "(collection Par bag flatten (unit Zero) (rest (HashBag Proc)) (sort Proc))\n"
        "(context Binder 0 (body Guard))\n"
        "(rewrite Singleton (Par $p) ~> (Found $p))\n"
        "(Binder (x. x))\n");
    return 0;
}
