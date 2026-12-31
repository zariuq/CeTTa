#!/usr/bin/env python3
"""Check signed one-step observations on the actual compiled Transform stages."""

import argparse
from dataclasses import dataclass, replace
import json
from pathlib import Path

from check_contextual_gslt import refuses_calls, run
from guest_derivations import compile_source, display, execute, forms


@dataclass(frozen=True)
class Query:
    point: str
    formula: str
    frames: str = "declared"
    work: int = 1000

    def ask(self):
        return f"!(gslt:observe-transform-modal {self.frames} {self.point} {self.formula} LNil {self.work})"

    def replay(self, proof, work=2000):
        return (f"!(gslt:check-transform-modal {self.frames} {self.point} {self.formula} "
                f"{display(proof)} LNil {work})")


def partial_frontier(binary, search, work):
    """Choose a real unfinished prefix without pinning the cost of a firing."""
    program = compile_source(binary, search, work)
    goal = '(outgoing "Goal" ("Start"))'
    first, second, end = forms("\n".join(execute(binary, program, goal, 1000)))
    assert end[:2] == ("outgoing", "complete"), end
    assert {edge[1][4] for edge in (first, second)} == {('"Answer"',), ('"Spin"',)}
    derivations = '(derivations "Goal" ("Start"))'
    claims = execute(binary, program, derivations, 1000)
    assert len(claims) == 4 and claims[-1].startswith("(derivations complete "), claims
    assert sum('~> ("Answer")' in claim for claim in claims) == 2, claims
    def prefix(request, tag, status, expected):
        for budget in range(1, int(status[2][1]) + 1):
            output = execute(binary, program, request, budget)
            if len(output) == 2 and output[-1].startswith(f"({tag} unfinished "):
                assert forms(output[0]) == [expected], output
                return budget
        raise AssertionError(f"no one-edge prefix for {tag}")

    prefix(goal, "outgoing", end, first)
    weighted = prefix(derivations, "derivations", forms(claims[-1])[0], forms(claims[0])[0])

    # A recorded Transform step and a numbered derivation have different
    # work units. Obtain the actual one-edge cut for each reader.
    driver = work / "one-edge.metta"
    library = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_modal.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(library))})
(= (one-edge $program $i $end)
   (if (> $i $end) none
       (let $result (gslt:run-stage-goal $program {goal} (gslt:stage-profile $i presentation))
         (case $result
           ((((edge $proof) (outgoing unfinished (work $w))) (prefix $i $proof))
            ($_ (one-edge $program (+ 1 $i) $end)))))))
!(let* (((Ok (StageProgram $_ $_1 $program))
           (gslt:compile-probe-stage (stage {json.dumps(str(search))} "Search") LNil))
        (((edge $_2) (edge $_3) (outgoing complete (work $limit)))
           (gslt:run-stage-goal $program {goal} "budget=1000,internal=presentation")))
   (one-edge $program 1 $limit))
''')
    ok, (tag, budget, proof) = forms(run(binary, driver))
    assert (ok, tag, proof[:5]) == ("true", "prefix", first[1][:5]), proof
    return int(budget), weighted


def stuck_states(work, batch):
    """Only formed states can establish the absence of a successor."""
    for conditional in (False, True):
        extra = 'Check . n:Nat | ok(n) |- "Succ"("Succ"(n)) ~> "Zero"();' if conditional else ""
        module = work / f"Stuck{int(conditional)}.module"
        module.write_text('''Module Stuck {
  Theory Test() {
    Inductives {
      Nat parameters () indices () : Type { Zero () : Nat; Succ (n : Nat) : Nat; }
      Vect parameters () indices (n : Nat) : Type { Nil () : Vect Zero; }
    }
    Judgments { ok(Nat); }
    Inferences { Fact . |- ok("Zero"()); }
    Rewrites { Down . n:Nat |- "Succ"(n) ~> n; ''' + extra + ''' }
  }
  theory Test()
}
''')
        stage = f'(stage {json.dumps(str(module))} "Test")'
        points = ('("Zero")', '("Succ" ("Zero"))', '("Succ" ("Nil"))', '("Succ")', '("Unknown")')
        qs = [Query(f'(at {stage} "Nat" {term})', '(box bot)', work=15000) for term in points]
        rows = batch(module.stem, [q.ask() for q in qs])
        assert [row[:2] for row in rows[:2]] == [("modal", "yes"), ("modal", "no")], rows
        assert all(r[0] == "gslt:invalid" for r in rows[2:]), rows


def generated_successors(work, batch):
    """A specified endpoint can supply an argument even when the frontier is infinite."""
    module = work / "Words.module"
    module.write_text("""Module Words {
  Theory Words() {
    Types { T; }
    Terms {
      token Word letter+ ;
      Start . |- "start" : T;
      Write . w:Word |- "write" w : T;
    }
    Judgments { val(Word); }
    Inferences { Val . w:Word |- val(w); }
    Rewrites { Go . w:Word | val(w) |- "Start"() ~> "Write"(w); }
  }
  theory Words()
}
""")
    start = f'(at (stage {json.dumps(str(module))} "Words") "T" ("Start"))'
    hit = '(is (point "T" ("Write" "longword")))'
    miss = '(is (point "T" ("Start")))'
    for mode in ("declared", "compatible"):
        questions = [Query(start, formula, mode, 12000) for formula in (
            f"(dia {hit})", f"(box (not {hit}))", f"(dia {miss})", f"(box (not {miss}))", "(box top)")]
        answers = batch(f"words-{mode}", [q.ask() for q in questions])
        assert [a[:2] for a in answers] == [
            ("modal", sign) for sign in ("yes", "no", "pending", "pending", "pending")], answers
        claims = [q.replay(a, 30000) for q, a in zip(questions, answers[:2])]
        assert batch(f"words-replay-{mode}", claims) == [("modal-checked", "yes"), ("modal-checked", "no")]


def weighted(batch, partial, submit):
    answer = '(is (point "Goal" ("Answer")))'
    costs = '(weights ("AnswerOnce" 2) ("AnswerAgain" 3))'
    queries = {
        "count": (f"declared (start) 2 unit {answer}", "yes"),
        "two": (f"declared (start) 3 unit {answer}", "no"),
        "enough": (f"declared (start) 5 {costs} {answer}", "yes"),
        "short": (f"declared (start) 6 {costs} {answer}", "no"),
        "none": ("declared (other) 1 unit top", "no"),
        "zero": ("declared (other) 0 unit bot", "yes"),
        "changed-sort": ('declared (toss) 1 unit (is (point "Side" ("T")))', "yes"),
        "nested": ("compatible (nested) 1 unit top", "yes"),
        "continuation": ("declared (start) 2 unit (box bot)", "yes"),
    }

    def observe(name, work=1000):
        return f"!(gslt:observe-transform-weight {queries[name][0]} LNil {work})"

    def replay(name, proof, work=2000):
        return f"!(gslt:check-transform-weight {queries[name][0]} {display(proof)} LNil {work})"

    answers = dict(zip(queries, batch("weighted", [observe(q) for q in queries]), strict=True))
    for q, (_, sign) in queries.items():
        assert answers[q][:2] == ("modal", sign), (q, answers[q])
    submit("weighted-call", replay("enough", "$record"), display(answers["enough"]), '("Start")')
    checked = batch("weighted-replay", [replay(q, a) for q, a in answers.items()])
    assert checked == [("modal-checked", sign) for _, sign in queries.values()], checked

    positive, negative = answers["enough"], answers["short"]
    _, first, (_, second, end) = positive[3][1]
    assert end == "LNil" and first != second, positive
    reordered = positive[:3] + (("selection", ("LCons", second, ("LCons", first, "LNil"))),)
    # Duplicating the heavier proof could meet the threshold by itself.
    heavy = next(p for p in (first, second) if '"AnswerAgain"' in display(p))
    doubled = positive[:3] + (("selection", ("LCons", heavy, ("LCons", heavy, "LNil"))),)
    omitted = negative[:3] + (("selection", ("LCons", first, "LNil")),)
    accepted, *rejected = batch("weighted-changes", [
        replay("enough", reordered), replay("enough", doubled), replay("short", omitted),
        replay("short", positive), replay("enough", negative),
        '!(gslt:observe-transform-weight declared (start) -1 unit top LNil 1000)',
        '!(gslt:observe-transform-weight declared (start) 1 (weights ("Wait" 3) ("Wait" 2)) top LNil 1000)',
        '!(gslt:observe-transform-weight declared (start) 1 (weights ("Wait" -2)) top LNil 1000)',
    ])
    assert accepted == ("modal-checked", "yes"), accepted
    assert all(proof[0] == "gslt:invalid" for proof in rejected), rejected
    # One published proof already suffices for the first question.
    witnessed, waiting, retry = batch("weighted-open", [
        f"!(gslt:observe-transform-weight declared (start) 1 unit top LNil {partial})",
        f"!(gslt:observe-transform-weight declared (start) 2 unit top LNil {partial})",
        replay("short", negative, partial),
    ])
    assert witnessed[:2] == ("modal", "yes"), witnessed
    assert waiting[:2] == retry[:2] == ("modal", "pending"), (waiting, retry)
    print(f"Checked {len(queries)} weighted questions with replay, altered selections and an open frontier.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("modules", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    modules = args.modules.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    here = Path(__file__).resolve().parent
    search = here / "modules/must/Search.module"
    partial, one_proof = partial_frontier(binary, search, work)

    def path(p):
        return json.dumps(str(p.resolve(strict=True)))

    setup = f'''!(import! &self {path(here.parents[1] / "lib/tcalc_gslt_modal.metta")})
(= (search) (stage {path(search)} "Search"))
(= (start) (at (search) "Goal" ("Start")))
(= (other) (at (search) "Goal" ("Other")))
(= (coins) (stage {path(modules / "Coins.module")} "Coins"))
(= (toss) (at (coins) "Coin" ("Toss")))
(= (fixed) (at (coins) "Coin" ("Show" ("H"))))
(= (alias) (at (stage {path(modules / "Aliased.module")} "AliasedAsWritten") "Term" ("A")))
(= (nested) (at (stage {path(here / "stage_search.module")} "Left")
  "Term" ("Next" ("Box" (lam ("Start" ^0))))))
(= (probe-call) (let $_ (println! "a formula was executed") top))
'''

    def batch(name, commands):
        driver = work / (name + ".metta")
        driver.write_text(setup + "\n".join(commands) + "\n")
        rows = run(binary, driver).splitlines()
        assert rows[0] == "true" and len(rows) == len(commands) + 1, (name, rows)
        answers = []
        for line in rows[1:]:
            [answer] = forms(line)
            answers.append(answer)
        return answers

    def submit(name, request, record, part):
        refuses_calls(binary, work / (name + ".metta"), setup, request[1:], record, part)

    weighted(batch, one_proof, submit)
    stuck_states(work, batch)
    generated_successors(work, batch)
    tail = '(dia (is (point "Side" ("T"))))'
    only_heads = '(box (is (point "Side" ("H"))))'
    continuing = '(box (or (is (point "Goal" ("Answer"))) (dia (is (point "Goal" ("Spin"))))))'
    beneath = '(dia (is (point "Term" ("Next" ("Box" (lam ("Ready" ^0)))))))'
    cases = {
        "witness": (Query("(start)", "(dia top)", work=partial), "yes"),
        "counter": (Query("(start)", "(box bot)", work=partial), "no"),
        "waiting": (Query("(start)", "(dia bot)", work=partial), "pending"),
        "unsealed": (Query("(start)", "(box top)", work=partial), "pending"),
        "short": (Query("(start)", "(dia top)", work=1), "pending"),
        "rescue": (Query("(start)", "(or (dia bot) (dia top))", work=partial), "yes"),
        "cover": (Query("(start)", "(box top)"), "yes"),
        "none": (Query("(start)", "(dia bot)"), "no"),
        "nested": (Query("(start)", continuing), "yes"),
        "terminal": (Query("(other)", "(and (box bot) (not (dia top)))"), "yes"),
        "coin": (Query("(toss)", tail), "yes"),
        "fixed": (Query("(fixed)", tail), "no"),
        "both": (Query("(toss)", only_heads), "no"),
        "one": (Query("(fixed)", only_heads), "yes"),
        "equation": (Query("(alias)", '(is (point "Term" ("B")))'), "yes"),
        "different": (Query("(toss)", '(is (point "Side" ("H")))'), "no"),
        "declared": (Query("(nested)", "(dia top)"), "no"),
        "compatible": (Query("(nested)", beneath, "compatible"), "yes"),
        "malformed": (Query("(start)", "(and bot (not top bot))"), "refused"),
        "inert": (Query("(start)", "(or top (probe-call))"), "refused"),
        "unknown": (Query("(start)", "(before top)"), "refused"),
        "open": (Query("(start)", "(not $x)"), "refused"),
        "bad-atom": (Query("(toss)", '(or top (is (point "Side" ("Toss"))))'), "refused"),
        "identity": (Query('(at (coins) "Coin" (@apply (x. x) ("Toss")))', tail), "yes"),
        "discarded": (Query('(at (coins) "Coin" (@apply (x. ("Toss")) ("Missing")))', "top"), "refused"),
        "bad-root": (Query('(at (coins) "Side" ("Toss"))', "top"), "refused"),
        "frames": (Query("(start)", "top", "unrestricted"), "refused"),
        "bad-work": (Query("(start)", "top", work=-1), "refused"),
    }
    answers = dict(zip(cases, batch("questions", [q.ask() for q, _ in cases.values()])))
    for name, (_, expected) in cases.items():
        result = answers[name]
        if expected == "refused":
            assert result[0] == "gslt:invalid", (name, result)
        else:
            assert result[:2] == ("modal", expected), (name, result)
    assert answers["witness"][3][0] == "witness"
    assert answers["counter"][3][0] == "counterexample"
    assert answers["coin"][3][1][1] == ("sorts", '"Coin"', '"Side"')
    assert answers["equation"][3][0] == "conversion"
    assert answers["different"][3] == "different-sort"
    descent = r'(1 "compatible.in.\"Next\".0") (0 "compatible.root") (0 "Beneath") (0 "Prepare")'
    assert descent in display(answers["compatible"]), answers["compatible"]
    assert answers["rescue"][3][0] == "from-right"

    coin = cases["coin"][0]
    submit("formula-call", replace(coin, formula="$record").ask(), tail, '("T")')
    [point] = batch("coin-point", ["!" + coin.point])
    submit("point-call", replace(coin, point="(parse $record)").replay(answers["coin"]), display(point), '("Toss")')
    submit("receipt-call", coin.replay("$record"), display(answers["coin"]), '("Toss")')

    # Replay every decisive answer in a fresh process, with a different allowance.
    settled = [k for k, (_, sign) in cases.items() if sign in ("yes", "no")]
    checked = batch("replay", [cases[k][0].replay(answers[k]) for k in settled])
    for name, result in zip(settled, checked):
        assert result == ("modal-checked", cases[name][1]), (name, result)

    cover = answers["cover"]
    _, (_, first, (_, second, end)) = cover[3]
    assert end == "LNil" and first != second
    omitted = cover[:3] + (("coverage", ("LCons", first, "LNil")),)
    repeated = cover[:3] + (("coverage", ("LCons", first, ("LCons", first, "LNil"))),)

    def changed(name, old, new):
        original = display(answers[name])
        assert old in original, original
        return forms(original.replace(old, new, 1))[0]

    # The second rule gives genuinely different valid evidence for the
    # same typed target. A checker that compares the producer's selected
    # witness verbatim would incorrectly reject this receipt.
    chosen = '"AnswerOnce"' if '"AnswerOnce"' in display(cover) else '"AnswerAgain"'
    other = '"AnswerAgain"' if chosen == '"AnswerOnce"' else '"AnswerOnce"'
    alternate = changed("cover", chosen, other)
    forged = [
        cases["cover"][0].replay(omitted),
        cases["cover"][0].replay(repeated),
        cases["coin"][0].replay(changed("coin", '"TossT"', '"TossH"')),
        cases["coin"][0].replay(changed("coin", '(sorts "Coin" "Side")', '"Coin"')),
        cases["equation"][0].replay(changed("equation", '"reading.equality.forward.0.Alias"', '"Missing"')),
        cases["compatible"][0].replay(changed("compatible", descent, '(0 "compatible.root") (0 "Prepare")')),
        replace(cases["compatible"][0], frames="declared").replay(
            changed("compatible", "question compatible", "question declared")),
        cases["witness"][0].replay(changed("witness", "modal yes", "modal no")),
        cases["witness"][0].replay(answers["witness"], "(work 2000 (internal equational))"),
        cases["fixed"][0].replay(answers["coin"]),
        cases["both"][0].replay(answers["coin"]),
        cases["cover"][0].replay(answers["unsealed"]),
    ]
    for row in batch("changed", forged):
        assert row[0] == "gslt:invalid", row
    cover_query = cases["cover"][0]
    retry, alternative = batch("coverage", [
        cover_query.replay(cover, partial), cover_query.replay(alternate)
    ])
    assert retry[:3] == ("modal", "pending", "coverage"), retry
    assert alternative == ("modal-checked", "yes"), alternative
    print(f"Checked {len(cases)} modal observations and {len(settled)} replays. "
          f"Refused {len(forged)} altered receipts, accepted an alternate proof and retained pending coverage.")


if __name__ == "__main__":
    main()
