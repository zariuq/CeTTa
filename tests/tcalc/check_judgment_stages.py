#!/usr/bin/env python3
"""Check complete judgment claims through projections, growth and interpretation."""

import argparse
import json
from pathlib import Path
import re
import subprocess

from check_contextual_gslt import run
from guest_derivations import display, forms


HERE = Path(__file__).resolve().parent
IMPORT = f'!(import! &self {json.dumps(str(HERE.parents[1] / "lib/tcalc_gslt_growth.metta"))})'
SORT = '("lean:sort" ("lean:zero"))'
ID = f'("lean:lam" {SORT} (lam ^0))'
TYPE = f'("lean:pi" {SORT} (lam {SORT}))'
CLAIM = f'(eq {ID} {ID} {TYPE})'


def identity_tree(program, proof):
    """Expand ordered citations, including repeated uses of one node."""
    labels = re.findall(r"^\(infer (\S+)", program, re.MULTILINE)
    [tree] = forms(proof)
    assert tree[0] == "derivation" and len(tree) > 1, tree
    nodes = []
    for node in tree[1:]:
        if node[0] == "assumption":
            nodes.append(f"(assumption {int(node[-1])})")
            continue
        assert node[0] == "inference" and node[4][0] == "parents", node
        site = node[2]
        if isinstance(site, tuple):
            assert site[0] == "instance", node
            site = site[1]
        rule = int(site)
        parents = [int(x) for x in node[4][1:]]
        assert 0 <= rule < len(labels) and all(1 <= i <= len(nodes) for i in parents), node
        children = "".join(" " + nodes[i - 1] for i in parents)
        nodes.append(f"({rule} {labels[rule]}{children})")
    return nodes[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, modules, work = args.cetta.resolve(strict=True), args.modules.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def evaluate(label, setup, *calls):
        path = work / f"{label}.metta"
        path.write_text("\n".join([IMPORT, setup, *[f"!{call}" for call in calls], ""]))
        lines = run(binary, path).splitlines()
        assert lines[0] == "true" and len(lines) == len(calls) + 1, (label, lines[:3])
        return lines[1:]

    def native(label, text, reject=False):
        path = work / f"{label}.tcalc"
        path.write_text(text + "\n")
        result = subprocess.run([binary, "--lang", "tcalc", "--profile", "budget=35000", path],
                                text=True, capture_output=True)
        if reject:
            assert result.returncode != 0, (label, result.stdout)
            return result.stderr
        assert result.returncode == 0, (label, result.stderr)
        return result.stdout.splitlines()

    base = f'''
(= (fixture) {json.dumps(str(modules / "LeanLogicFixtures.module"))})
(= (library) (LCons {json.dumps(str(modules))} LNil))
(= (start) (stage (fixture) ""))
(= (here 0) (some (visit (start) (via))))
(= (identity-point) (at (start) {CLAIM}))
(= (compile-at $choices $target)
   (case (gslt:compile-transform-observing (fixture) "" (library) $choices)
     (((Compiled $rules $frames $text)
       (let $saved (fs:write $target $text) (compiled $rules $frames))) ($bad $bad))))
'''
    target = [work / f"reading-{i}.tcalc" for i in range(3)]
    choices = ['(("eq" (0 1)) ("lookup" (0)))', '(("eq" (0)) ("lookup" (0)) ("level" (0)))',
               '(("eq" (1 0)) ("lookup" (0)))']
    *compiled, hit, missing, escaped = evaluate("identity", base, *[
        f'(compile-at {obs} {json.dumps(str(dest))})' for obs, dest in zip(choices, target)],
        '(gslt:derive-transform-stages here (identity-point) (library) (rounds 0 0 35000))',
        f'(gslt:derive-transform-stages here (at (start) (level ("lean:zero") ("lean:succ" ("lean:zero")))) '
        '(library) (rounds 0 0 35000))',
        f'(gslt:derive-transform-stages here (at (start) (lookup {ID} {SORT})) (library) (rounds 0 0 35000))')
    assert compiled == ["(compiled 17 0)"] * len(target), compiled
    assert hit.startswith("(found ") and "(derivation " in hit and "(observing " not in hit, hit
    programs = [p.read_text() for p in target]
    expected = "(5 Lam (3 SortEq (11 LevelZero)) (0 Var (assumption 1)))"
    [receipt] = forms(hit)
    tree = receipt[-1]
    assert identity_tree(programs[0], display(tree)) == expected, hit
    assert missing == escaped == "(not-yet 1)", (missing, escaped)
    # The domain and body can finish in either order. The root must
    # cite them in declaration order regardless of their node numbers.
    parents, domain_id, body_id = tree[-1][4]
    changed = hit.replace(display(tree[-1][4]), display((parents, body_id, domain_id)))
    assert changed != hit
    ok, wrong, low = evaluate("identity-replay", base, *[
        f'(gslt:check-transform-derivation here (identity-point) {receipt} (library) {budget})'
        for receipt, budget in [(hit, 35000), (changed, 35000), (hit, 1)]])
    assert ok.startswith("(Ok (eq "), ok
    assert wrong.startswith("(gslt:refused "), wrong
    assert low.startswith("(TransportPending "), low

    # Each projection exposes a different finite assignment supply. The
    # proof tree records the source rule and its ordered children only.
    # One level deeper either side of Lam may be turned around or composed with
    # itself, and the body may also be converted. Turning around or composing
    # the whole proof uses the extra level at the root.
    domain, variable = "(3 SortEq (11 LevelZero))", "(0 Var (assumption 1))"
    lambdas = {f"(5 Lam {d} {v})"
               for d in (domain, f"(1 Symm {domain})", f"(2 Trans {domain} {domain})")
               for v in (variable, f"(1 Symm {variable})", f"(2 Trans {variable} {variable})",
                         f"(7 Conv {domain} {variable})")}
    assert expected in lambdas
    named = CLAIM.replace("(lam ^0)", "(a. a)", 1).replace("(lam ^0)", "(b. b)")
    symmetric = f"(1 Symm {expected})"
    transitive = f"(2 Trans {expected} {expected})"
    expanded = []
    for i, program in enumerate(programs):
        def observe(tag, options, count, rank=None):
            trace = native(f"proof-{i}-{tag}", program + f"\n(derive {named}{options})")
            assert trace[-1] == "(queried eq answered)", trace
            if rank is not None:
                assert f"(proofs eq pending (rank {rank}) (count {count}))" in trace, trace
            replies = [line for line in trace if line.startswith("(derivation ")]
            trees = {identity_tree(program, proof) for proof in replies}
            assert len(trees) == len(replies) == count, (tag, trees)
            for k, proof in enumerate(replies):
                for j, destination in enumerate(programs):
                    replay = f"(read-judgment {proof} (conclusion {CLAIM}))"
                    result = native(f"replay-{i}-{tag}-{k}-{j}", destination + "\n" + replay)
                    assert result[0].startswith("(judgment-proof checked (eq "), result
                wrong = f"(read-judgment {proof} (conclusion (eq {ID} {ID} {SORT})))"
                result = native(f"wrong-{i}-{tag}-{k}", program + "\n" + wrong)
                assert result == ["(judgment-proof invalid)"], result
            return trees

        roots = observe("roots", "", 2)
        assert roots == {expected, transitive if i == 1 else symmetric}, roots
        assert observe("three", " (proofs 3)", 1, 3) == {expected}
        default = observe("four", " (proofs 4)", 7, 4)
        suggested = observe("offered", f" (suggest {SORT}) (proofs 4)", 13, 4)
        assert roots <= default < suggested
        expanded.append(suggested)
    assert expanded[0] == expanded[2]
    assert expanded[0] - expanded[1] == {symmetric}
    assert expanded[1] - expanded[0] == {transitive}
    assert expanded[0] == lambdas | {symmetric}, expanded[0] ^ lambdas
    print("Identity trees at depth 3 and 4 agree across all readbacks. "
          "Each depth-4 prefix has 7 trees, 13 with Sort 0, and 14 across the three projections.")
    bad_order = programs[2].replace("mode eq (in 1 0)", "mode eq (in 0 0)")
    assert bad_order != programs[2] and "zero-based port" in native("repeated-port", bad_order, True)
    opened = native("open", programs[0] + f"\n(derive (eq $e {ID} {TYPE}))")
    assert any(f"(instance ($e {ID}))" in row for row in opened if row.startswith("(answer eq ")), opened
    [proof] = [row for row in opened if row.startswith("(derivation ") and identity_tree(programs[0], row) == expected]
    assert native("open-replay", programs[0] + f"\n(read-judgment {proof} (conclusion {CLAIM}))")[
        0].startswith("(judgment-proof checked ")
    # Unequal inputs make a swapped projection visible at the conclusion.
    ordered = '''(mode relates (in 1 0) (out 2) (sorts B A C))
(result-sort a A)
(result-sort b B)
(result-sort c C)
(infer Relate --- (relates (b) (a) (c)))
'''
    ordered_trace = native("permuted", ordered + "(derive (relates (a) (b) (c)))")
    [receipt] = [line for line in ordered_trace if line.startswith("(derivation ")]
    assert "(sequent 0 (arguments a b c) (context))" in receipt, receipt
    written = ordered.replace("(in 1 0)", "(in 0 1)").replace("B A C", "A B C").replace("(b) (a)", "(a) (b)")
    for changed, verdict in [("(a) (b)", "checked"), ("(b) (a)", "invalid")]:
        pinned = f"(read-judgment {receipt} (conclusion (relates {changed} (c))))"
        assert native(f"permuted-{verdict}", written + pinned)[0].startswith(f"(judgment-proof {verdict}"), pinned
    check_growth(evaluate)
    check_discovery(evaluate, native, work)
    check_candidates(evaluate, native, work)
    check_collections(evaluate, native)
    check_assumptions(evaluate, native, work)
    check_parameters(native)
    print("Typed identity, scoped assignments, local assumptions, indexed growth and interpretation replayed.")


def check_growth(evaluate):
    setup = f'''
(= (data) (stage {json.dumps(str(HERE / "judgment_telescopes.module"))} "Data"))
(= (copy) (at (data) (copied ("Zero") ("Tag" ("Zero")) ("Cert" ("Zero") ("Tag" ("Zero"))))))
(= (wrong) (at (data) (copied ("Zero") ("OtherTag" ("Zero")) ("Cert" ("Zero") ("Tag" ("Zero"))))))
(= (expand $n $stage) (grow "Relocate"))
(= (later 0) (gslt:stage-probes-at (gslt:sequence-visits expand (copy) LNil) 1))
(= (start) (stage {json.dumps(str(HERE / "theory_maps.module"))} "UnderBinder"))
(= (target) (stage {json.dumps(str(HERE / "theory_maps.module"))} "UnderTargetBinder"))
(= (image) (interpret (sorts ("Even" "Nat") ("Body" "Scope"))
       (operators ("Zero" "\\"Nil\\"()") ("Twice" "\\"Step\\"(\\"Step\\"(x))") ("Pack" "\\"Bind\\"(^x.?f[x])"))
       (judgments ("even" "nat") ("packed" "scoped") ("copied" "copyScoped"))))
(= (point) (at (start) (copied ("Pack" (lam ("Twice" ("Zero")))))))
(= (arrows 0) (some (arrow (start) (to (target) (image)))))
(= (there 0) (gslt:stage-probes-at (gslt:diagram-visits arrows (point) LNil) 1))
(= (small) (stage {json.dumps(str(HERE / "theory_maps.module"))} "EmptyStep"))
(= (large) (stage {json.dumps(str(HERE / "theory_maps.module"))} "Steps"))
(= (ask-next) (at (small) (nat ("Step" ("Nil")))))
(= (advance 0 $s) (to (large) (interpret (sorts) (operators) (judgments))))
(= (advance 1 $s) stay)
(= (successive) (gslt:sequence-visits advance (ask-next) LNil))
'''
    early, late = evaluate("later", setup,
        '(gslt:derive-transform-stages (successive) (ask-next) LNil (rounds 0 0 5000))',
        '(gslt:derive-transform-stages (successive) (ask-next) LNil (rounds 1 1 5000))')
    assert early == "(not-yet 1)" and late.startswith("(found (probe-at 1 "), (early, late)
    [checked] = evaluate("later-read", setup,
        f'(gslt:check-transform-derivation (successive) (ask-next) {late} LNil 10000)')
    assert checked.startswith('(Ok (nat (arguments ("Step" ("Nil")))'), checked
    index, wrong, binder = evaluate("growth", setup,
        '(gslt:derive-transform-stages later (copy) LNil (rounds 0 0 15000))',
        '(gslt:derive-transform-stages later (wrong) LNil (rounds 0 0 15000))',
        '(gslt:derive-transform-stages there (point) LNil (rounds 0 0 15000))')
    assert index.startswith("(found ") and '(arguments ("Origin")' in index and "(parents 1 1)" in index, index
    assert wrong == "(not-yet 1)", wrong
    assert binder.startswith("(found ") and '("Bind" (lam ("Step" ("Step" ("Nil")))))' in binder, binder
    assert re.search(r"\(parents (\d+) \1\)", binder), binder
    first, second, unrelated = evaluate("growth-replay", setup,
        f'(gslt:check-transform-derivation later (copy) {index} LNil 15000)',
        f'(gslt:check-transform-derivation there (point) {binder} LNil 15000)',
        f'(gslt:check-transform-derivation there (copy) {index} LNil 15000)')
    assert first.startswith("(Ok (copied ") and second.startswith("(Ok (copyScoped "), (first, second)
    assert unrelated.startswith("(gslt:refused "), unrelated


def check_discovery(evaluate, native, work):
    """The solver can use a different direction. The receiver uses its own declarations."""
    location = json.dumps(str(HERE / "judgment_search.module"))
    base = f'''
(= (source) {location})
(= (here $stage 0) (some (visit $stage (via))))
(= (visit-at $stage) (with-argument here $stage))
(= (discover $theory $goal)
   (let $s (stage (source) $theory)
     (gslt:derive-transform-stages (visit-at $s) (at $s $goal) LNil (rounds 0 0 12000))))
(= (directions $theory)
   (let (MapTheory $lang $named) (gslt:map-theory (source) $theory LNil)
     (gslt:flow-choices $lang $named)))
'''
    questions = [
        ("Links", '(path ("Start") ("Finish"))'),
        ("Links", '(twice ("Start"))'),
        ("Backwards", '(prefixOf ("Start") ("Right"))'),
        ("Functions", '(wraps ("Finish"))'),
        ("ScopedLinks", "(scoped)"),
    ]
    outputs = {key: work / f"declared-{key}.tcalc" for key, _ in questions}
    compiled = evaluate("directions", base,
        *(f'(directions "{name}")' for name in outputs),
        *(f'''(case (gslt:compile-transform (source) "{name}" LNil)
              (((Compiled $rules $frames $text)
                (let $saved (fs:write {json.dumps(str(dest))} $text) (compiled $rules $frames)))
               ($bad $bad)))''' for name, dest in outputs.items()))
    assert compiled[:4] == ['(("path" (0)))',
                            '(("path" (0)) ("startOf" (1)) ("prefixOf" (1)))',
                            '(("path" (0)) ("operation" ()))', '(("path" (0)))'], compiled
    for (name, dest), count, emitted in zip(outputs.items(), (6, 10, 8, 7), compiled[4:], strict=True):
        assert emitted == f"(compiled {count} 0)" and dest.read_text().count("(infer ") == count, (name, emitted)
    *found, unreachable = evaluate("discover", base,
        *(f'(discover "{key}" {request})' for key, request in questions),
        '(discover "Links" (path ("Start") ("Isolated")))')
    assert unreachable == "(not-yet 1)" and len(found) == len(questions), (unreachable, found)
    for result in found:
        assert result.startswith("(found ") and "(observing " not in result, result
    assert '(arguments ("Start") ("Right"))' in found[0] and '("Left")' not in found[0], found[0]
    assert re.search(r"\(parents (\d+) \1\) \(reads\) \(members\)\)\)\)$", found[1]), found[1]
    assert '(arguments ("Left") ("Right"))' in found[2], found[2]
    assert '(arguments (lam ^0))' in found[3], found[3]
    assert "(assumption " in found[4] and '(binding @0 "Point")' in found[4], found[4]
    for index, ((name, request), result) in enumerate(zip(questions, found, strict=True)):
        proof = result[result.index("(derivation "):-1]
        program = outputs[name].read_text()
        if name == "Functions":
            assert identity_tree(program, proof) == "(7 Wrap (6 Identity) (3 Trans (1 First) (2 Last)))", proof
        trace = native(f"direct-{index}", program + f"\n(read-judgment {proof} (conclusion {request}))")
        assert trace[0].startswith("(judgment-proof checked "), (name, trace)
    plain = outputs["Links"].read_text()
    without = native("without-middle", plain + f"\n(derive {questions[0][1]})")
    assert without[-1] == "(queried path answered)", without
    [direct] = [s for s in without if s.startswith("(derivation ")]
    assert '(arguments ("Start") ("Right"))' in direct, direct
    assert identity_tree(plain, direct) == "(3 Trans (1 First) (2 Last))", direct
    assert native("check-middle", plain + f"\n(read-judgment {direct} (conclusion {questions[0][1]}))")[
        0].startswith("(judgment-proof checked ")
    changed = direct.replace('("y" ("Right"))', '("y" ("Left"))')
    assert changed != direct
    assert native("check-wrong-middle", plain + f"\n(read-judgment {changed})") == ["(judgment-proof invalid)"]
    # Change First into the other valid fact. Its conclusion no longer fits Last.
    first = found[0]
    assert first.endswith(direct + ")")
    different = first.replace('(arguments ("Start") ("Right")) arguments (context)) 1 ',
                              '(arguments ("Start") ("Left")) arguments (context)) 0 ')
    assert first != different
    ok, wrong = evaluate("check-discovery", base, *(f'''(gslt:check-transform-derivation
        (visit-at (stage (source) "Links")) (at (stage (source) "Links") {questions[0][1]})
        {r} LNil 12000)''' for r in (first, different)))
    assert ok.startswith("(Ok (path ") and wrong.startswith("(gslt:refused "), (ok, wrong)
    # A variable exposed only at an intermediate call must respect its declared sort.
    ill = '''(mode p (in $x) (sorts A))
(mode ok (in) (sorts))
(result-sort bad B)
(infer Bad --- (p (bad)))
(infer Use (p (bad)) --- (ok))
(derive (ok))'''
    refused = native("unformed-child", ill)
    assert refused[-1] == "(queried ok refused)" and not any(x.startswith("(answer ") for x in refused), refused


def check_candidates(evaluate, native, work):
    """A suggested value can guide a premise, never certify its answer."""
    location = json.dumps(str(HERE / "judgment_search.module"))
    setup = f'''
(= (source) {location})
(= (both) (stage (source) "BothDirections"))
(= (ops) (stage (source) "FunctionsInScope"))
(= (visit-both 0) (some (visit (both) (via))))
(= (visit-ops 0) (some (visit (ops) (via))))
(= (late-ops 1) (some (visit (ops) (via))))
(= (link) (at (both) (connected ("Left") ("Right"))))
(= (question) (at (ops) (ready)))
'''
    value = work / "both-directions.tcalc"
    funcs = work / "functions-in-scope.tcalc"
    for theory, dest in [("BothDirections", value), ("FunctionsInScope", funcs)]:
        [status] = evaluate(theory, setup,
            f'''(case (gslt:compile-transform (source) "{theory}" LNil)
              (((Compiled $rules $frames $text)
                (let $saved (fs:write {json.dumps(str(dest))} $text) (compiled $rules $frames)))
               ($bad $bad)))''')
        assert status == "(compiled 9 0)", status
    hints = '''
(= (constant $s $q $rank) (lam ("Left")))
(= (choose-fn $s $q $rank) (lam ("Left")))
(= (choose-fn $s $q $rank) (if (== $rank 1) (lam ^0) (lam ("Right"))))
'''
    linked, missing, wrong, low, complete, automatic, late, retried = evaluate("suggest", setup + hints,
        '(gslt:derive-transform-stages visit-both (link) LNil (rounds 0 0 2500))',
        '(gslt:derive-transform-stages visit-ops (question) LNil (rounds 0 0 2500))',
        '(gslt:derive-transform-stages visit-ops (question) constant LNil (rounds 0 0 2500))',
        '(gslt:derive-transform-stages visit-ops (question) choose-fn LNil (rounds 0 0 2500))',
        '(gslt:derive-transform-stages visit-ops (question) choose-fn LNil (rounds 2 2 2500))',
        '(gslt:derive-transform-stages visit-ops (question) LNil (rounds 2 2 2500))',
        '(gslt:derive-transform-stages late-ops (question) LNil (rounds 4 4 2500))',
        '(gslt:derive-transform-stages visit-ops (question) choose-fn LNil (rounds 3 3 2500))')
    assert linked.startswith("(found "), linked
    tree = identity_tree(value.read_text(), linked[linked.index("(derivation "):-1])
    assert tree == "(8 Connect (6 Identity) (6 Identity) (7 Cross))", linked
    # The grammar supplies the identity even when the first hint is a constant.
    # An increased allowance or a later visit changes only the probe address.
    assert missing.startswith("(found (probe-at 0 2500)") and "(arguments (lam ^0) (lam ^0))" in missing, missing
    assert missing == wrong == low, (missing, wrong, low)
    probe = "(probe-at 0 2500)"
    assert complete == automatic == missing.replace(probe, "(probe-at 0 7500)"), (complete, automatic)
    assert late == missing.replace(probe, "(probe-at 1 10000)"), late
    assert retried == missing.replace(probe, "(probe-at 0 10000)"), retried
    assert "suggest" not in complete and "choose-fn" not in complete and "observing" not in complete
    false = complete.replace("(lam ^0)", '(lam ("Left"))')
    checks = evaluate("replay-suggest", setup,
        f'(gslt:check-transform-derivation visit-both (link) {linked} LNil 10000)',
        f'(gslt:check-transform-derivation visit-ops (question) {complete} LNil 10000)',
        f'(gslt:check-transform-derivation visit-ops (question) {false} LNil 10000)',
        f'(gslt:check-transform-derivation late-ops (question) {late} LNil 10000)',
        f'(gslt:check-transform-derivation visit-ops (question) {late} LNil 10000)')
    assert checks[0].startswith("(Ok (connected ") and checks[1].startswith("(Ok (ready "), checks
    assert checks[2].startswith("(gslt:refused "), checks
    assert checks[3].startswith("(Ok (ready ") and checks[4].startswith("(gslt:refused "), checks
    program = funcs.read_text()
    for name, proposal in [("no-hint", ""), ("only-constant", ' (suggest (lam ("Left")))')]:
        result = native(name, program + f'\n(derive (ready){proposal})')
        assert result[-1] == "(queried ready answered)", result
        [certificate] = [x for x in result if x.startswith("(derivation ")]
        assert '("f" (lam ^0))' in certificate and "suggest" not in certificate
        replay = native(f"check-{name}", program + f'\n(read-judgment {certificate})')
        assert replay[0].startswith("(judgment-proof checked "), replay
    for i, bad in enumerate(["$candidate", "^0", "@0"]):
        native(f"bad-proposal-{i}", program + f'\n(derive (ready) (suggest {bad}))', True)
    quoted = native("quoted-at", program + '\n(derive (ready) (suggest "@0" (x. x)))')
    assert quoted[-1] == "(queried ready answered)", quoted
    native("hint-at-query", program + '\n(query (ready) (suggest (lam ^0)))', True)


def check_collections(evaluate, native):
    location = json.dumps(str(HERE / "judgment_collections.module"))
    setup = f'''
(= (baskets) (stage {location} "Collections"))
(= (at-baskets 0) (some (visit (baskets) (via))))
(= (wanted) (at (baskets) (ready)))
'''
    pending, early, found = evaluate("collection-values", setup,
        '(gslt:derive-transform-stages at-baskets (wanted) LNil (rounds 0 0 1))',
        '(gslt:derive-transform-stages at-baskets (wanted) LNil (rounds 2 2 5000))',
        '(gslt:derive-transform-stages at-baskets (wanted) LNil (rounds 5 5 5000))')
    assert pending == "(not-yet 1)" and '(arguments ("Bag") ("Bag"))' in found, (pending, found)
    assert early == found.replace("(probe-at 0 30000)", "(probe-at 0 15000)"), (early, found)
    change = found.replace('("Bag")', '("Members")')
    correct, wrong = evaluate("collection-replay", setup, *[
        f'(gslt:check-transform-derivation at-baskets (wanted) {proof} LNil 5000)' for proof in (found, change)])
    assert correct.startswith("(Ok (ready ") and wrong.startswith("(gslt:refused "), (correct, wrong)
    # The same rule can test for an empty family and call the judgment named empty.
    code = '''(mode empty (in $v))
(mode test (in $v))
(family F empty)
(infer base --- (empty Yes))
(infer both (empty (F)) ("empty" $v) --- (test $v))
(derive (test Yes))
(derive (test No))'''
    trace = native("quoted-judgment", code)
    assert [s for s in trace if s.startswith("(queried ")] == [
        "(queried test answered)", "(queried test refused)"], trace
    unknown = code.replace('("empty" $v)', '("unknown" $v)')
    assert "premise names no declared judgment" in native("unknown-judgment", unknown, True)


def check_assumptions(evaluate, native, work):
    """An assumption can be the only occurrence determining a formal."""
    location = json.dumps(str(HERE / "judgment_assumptions.module"))
    dest = work / "outer-parameters.tcalc"
    setup = f'''
(= (facts) {location})
(= (at-once $s 0) (some (visit $s (via))))
(= (ask-at $name $claim $r)
   (let $s (stage (facts) $name)
     (gslt:derive-transform-stages (with-argument at-once $s) (at $s $claim) LNil (rounds $r $r 12000))))
(= (route) (gslt:compile-transform-route (facts) "Functions" "Relocate" LNil))
'''
    status, one, both, leak, uniform, capture = evaluate("assumptions", setup,
        f'''(case (gslt:compile-transform (facts) "Functions" LNil)
             (((Compiled $rules $frames $text)
               (let $saved (fs:write {json.dumps(str(dest))} $text) (compiled $rules $frames)))
               ($bad $bad)))''',
        '(ask-at "Points" (single) 0)', '(ask-at "Points" (together) 0)', '(ask-at "Points" (escape) 0)',
        '(ask-at "Functions" (uniform) 2)', '(ask-at "Functions" (captured) 2)')
    assert status == "(compiled 9 0)" and leak == "(not-yet 1)" and capture == "(not-yet 3)", (status, leak, capture)
    assert all(x.startswith("(found ") for x in (one, both, uniform)), (one, both, uniform)
    single, pair, function = [x[x.index("(derivation "):-1] for x in (one, both, uniform)]
    assert '(instance 3 ("x" ("Right")))' in single
    args = '(instance 4 ("x" ("Right")) ("y" ("Left")))'
    assert args in pair and "(parents 3 4)" in pair
    identity = '(instance 7 ("f" (lam ^0)))'
    assert identity in function
    source = dest.read_text()
    assert '(infer Captured (($x "Point")) (fresh' in source

    def replay(name, proof, verdict, program=source):
        trace = native(name, program + f'\n(read-judgment {proof})')
        assert trace[0].startswith(f"(judgment-proof {verdict}"), (name, trace)

    replay("context-determines-value", single.replace('(instance 3 ("x" ("Right")))', "3"), "checked")
    replay("context-determines-function", function.replace(identity, "7"), "checked")
    replay("context-ambiguous", pair.replace(args, "4"), "undecided")
    replay("context-swapped", pair.replace(args, '(instance 4 ("x" ("Left")) ("y" ("Right")))'), "invalid")
    replay("context-discarded", pair.replace('(parents 3 4)', '(parents 3)'), "invalid")
    replay("context-constant", function.replace(identity, '(instance 7 ("f" (lam ("Left"))))'), "invalid")
    replay("context-loose", function.replace(identity, '(instance 7 ("f" @0))'), "invalid")
    replay("context-duplicate", function.replace(identity, '(instance 7 ("f" (lam ^0)) ("f" (lam ^0)))'), "invalid")
    escaped = function.replace("sequent 9 arguments", "sequent 10 arguments").replace(identity, "8")
    replay("outside-fresh", escaped, "invalid")
    # Moving the formal inside fresh changes the theorem. A genuinely
    # local unknown may depend on the name in whose scope it appears.
    replay("inside-fresh", escaped, "checked", source.replace('Captured (($x "Point"))', "Captured"))
    moves = evaluate("move-instances", setup, *[
        f'(gslt:transport-transform-proof (route) {proof} "")' for proof in (single, pair, function)])
    assert all(x.startswith("(Transported ") for x in moves), moves
    assert '(instance 4 ("x" ("End")))' in moves[0]
    assert '(instance 5 ("x" ("End")) ("y" ("Left")))' in moves[1]
    assert '(instance 8 ("f" (lam ^0)))' in moves[2] and '(binding @0 "Position")' in moves[2]

    incoming = setup + '''
(= (first-of-two $stage $claim $rank) (lam (lam ^1)))
(= (second-of-two $stage $claim $rank) (lam (lam ^0)))
(= (pairing $p)
   (let $s (stage (facts) "Inherited")
     (gslt:derive-transform-stages (with-argument at-once $s) (at $s (twoNames)) $p LNil (rounds 0 0 12000))))
(= (read-inherited $goal $proof)
   (let $s (stage (facts) "Inherited")
     (gslt:check-transform-derivation (with-argument at-once $s) (at $s $goal) $proof LNil 15000)))
'''
    nested, outside, siblings, first, second = evaluate("incoming", incoming,
        '(ask-at "Inherited" (nested) 2)', '(ask-at "Inherited" (wrongScope) 2)',
        '(ask-at "Inherited" (siblings) 2)', '(pairing first-of-two)', '(pairing second-of-two)')
    assert '(instance 7 ("w" @0))' in nested and outside == "(not-yet 3)", (nested, outside)
    assert '(instance 7 ("w" @1))' in siblings, siblings
    assert '(instance 7 ("w" @0))' in first and second == first, (first, second)
    changed = second.replace('("w" @0)', '("w" @1)')
    original_pair, bad = evaluate("wrong-parameter", incoming,
        f'(read-inherited (twoNames) {first})', f'(read-inherited (twoNames) {changed})')
    assert original_pair.startswith("(Ok (twoNames ") and bad.startswith("(gslt:refused "), (original_pair, bad)
    gap = siblings.replace('("w" @1)', '("w" @0)')
    root = siblings[siblings.index("(derivation "):-1]
    original, stale, moved = evaluate("incoming-replay", incoming,
        f'(read-inherited (siblings) {siblings})', f'(read-inherited (siblings) {gap})',
        f'(gslt:transport-transform-proof (gslt:compile-transform-route (facts) "Inherited" "Extend" LNil) {root} "")')
    assert original.startswith("(Ok (siblings ") and stale.startswith("(gslt:refused "), (original, stale)
    assert moved.startswith("(Transported ") and '(instance 8 ("w" @1))' in moved, moved


def check_parameters(native):
    # A bad first answer has the same result as the good second one.
    # The formal's type matters even when equations infer every field.
    first = '''(telescope A (result Point))
(mode through (in))
(mode root (in))
(infer Wrong (($x Bool)) (= $x A) --- (through))
(infer Right (($x Point)) (= $x A) --- (through))
(infer Use (through) --- (root))
(derive (root))
(derive (root) (suggest A))'''
    validated = native("share-typed-answers", first)
    assert validated.count("(queried root answered)") == 2, validated
    assert all(" Wrong " not in s for s in validated), validated
    assert len([s for s in validated if " Right " in s]) >= 2, validated
    merely_wrong = first.split("(derive")[0].replace("(infer Right (($x Point)) (= $x A) --- (through))", "")
    command = "\n(admit Record (read (submit)) (root) --- Recorded)\n(fire submit)"
    assert "(fired submit refused)" in native("refused-parameter-write", merely_wrong + command)
    assert "(fired submit published)" in native("checked-parameter-write", first.split("(derive")[0] + command)
    typed = '''(native-binder lam)
(telescope A (result Point))
(telescope True (result Bool))
(telescope Tag (Pi Point (x. (result (Tagged x)))))
(telescope B (result Point))
(mode good (in))
(mode bad (in))
(mode left (in))
(mode right (in))
(infer Good (($f (Arrow Point Point))) (check (= ($f A) A)) --- (good))
(infer Bad (($f (Arrow Point Bool))) (check (= ($f A) A)) --- (bad))
(infer Match (($x Point) ($y (Tagged $x))) (check (= $x A) (= $y (Tag A))) --- (left))
(infer Mismatch (($x Point) ($y (Tagged $x))) (check (= $x B) (= $y (Tag A))) --- (right))
(derive (good) (suggest (x. x)))
(derive (bad) (suggest (x. x)))
(derive (left) (suggest A (Tag A)))
(derive (right) (suggest B (Tag A)))'''
    attempts = native("typed-substitutions", typed)
    # Both equalities determine their variables. Tag A cannot inhabit
    # Tagged B, whereas finding a function involves an unbounded search.
    expected = ["(queried good answered)", "(queried bad incomplete)",
                "(queried left answered)", "(queried right refused)"]
    assert [s for s in attempts if s.startswith("(queried ")] == expected, attempts
    automatic = native("generated-substitutions", typed.split("(derive ")[0] +
                       "\n".join(f"(derive ({j}))" for j in ("good", "bad", "left", "right")))
    assert [s for s in automatic if s.startswith("(queried ")] == expected, automatic
    assert [s for s in automatic if s.startswith("(derivation ")] == [
        s for s in attempts if s.startswith("(derivation ")]
    good, left = [s for s in attempts if s.startswith("(derivation ")]
    rules = typed.split("(derive ")[0]
    # The guard is true for the identity. Only its parameter sort differs.
    bad = good.replace("sequent 0", "sequent 1").replace("instance 0", "instance 1")
    assert native("wrong-function-type", rules + f"(read-judgment {bad})") == ["(judgment-proof invalid)"]
    assert native("dependent-parameters", rules + f"(read-judgment {left})")[0].startswith("(judgment-proof checked ")
    for i, bad in enumerate(["($x $x)", "(($x Point) ($x Point))", "(($x (Tagged $y)) ($y Point))"]):
        native(f"bad-parameters-{i}", f"(mode q (in))\n(infer Bad {bad} --- (q))", True)
    applied = '''(native-binder lam)
(mode chosen (in $v))
(mode make (in $v))
(mode guard (in))
(mode field (in) (out $x))
(mode abs (in))
(infer Chosen --- (chosen (x. B)))
(infer Compose ($f) (chosen $f) --- (make ($f A)))
(infer Guard ($x) (check (= $x B)) --- (guard))
(infer Result ($x) --- (field $x))
(infer Negative ($y) (absent (chosen $y)) --- (abs))
(derive (make B) (suggest (x. B)))
(derive (guard) (suggest A B))
(derive (field B) (suggest A B))
(derive (abs) (suggest A B))'''
    results = native("head-application", applied)
    assert [s for s in results if s.startswith("(queried ")] == [
        "(queried make answered)", "(queried guard answered)",
        "(queried field answered)", "(queried abs undecided)"], results
    before = results[1]
    assert '(instance 1 ("f" (lam B)))' in before, before
    for name, value, verdict in [("constant", "(lam B)", "checked"), ("identity", "(lam ^0)", "invalid")]:
        claim = before.replace("(lam B)", value)
        check = native(f"head-{name}", applied.split("(derive ")[0] + f"(read-judgment {claim})")
        assert check[0].startswith(f"(judgment-proof {verdict}"), check


if __name__ == "__main__":
    main()
