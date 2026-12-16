#!/usr/bin/env python3
"""Check signed one-step observations on the actual compiled Transform stages."""

import argparse
from dataclasses import dataclass, replace
import json
from pathlib import Path

from check_contextual_gslt import run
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
    claims = execute(binary, program, '(derivations "Goal" ("Start"))', 1000)
    assert len(claims) == 4 and claims[-1].startswith("(derivations complete "), claims
    assert sum('~> ("Answer")' in claim for claim in claims) == 2, claims
    for budget in range(1, int(end[2][1]) + 1):
        output = execute(binary, program, goal, budget)
        if len(output) == 2 and output[-1].startswith("(outgoing unfinished "):
            assert forms(output[0]) == [first], output
            return budget
    raise AssertionError("no one-edge prefix of the two-target frontier")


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
        assert all(r[0] == "gslt:refused" for r in rows[2:]), rows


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
    partial = partial_frontier(binary, search, work)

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

    stuck_states(work, batch)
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
            assert result[0] == "gslt:refused", (name, result)
        else:
            assert result[:2] == ("modal", expected), (name, result)
    assert answers["witness"][3][0] == "witness"
    assert answers["counter"][3][0] == "counterexample"
    assert answers["coin"][3][1][1] == ("sorts", '"Coin"', '"Side"')
    assert answers["equation"][3][0] == "conversion"
    assert answers["different"][3] == "different-sort"
    assert "(at 0 0 0)" in display(answers["compatible"])
    assert answers["rescue"][3][0] == "from-right"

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
        cases["equation"][0].replay(changed("equation", '"Alias"', '"Missing"')),
        cases["compatible"][0].replay(changed("compatible", "(at 0 0 0)", "(at 0)")),
        replace(cases["compatible"][0], frames="declared").replay(
            changed("compatible", "question compatible", "question declared")),
        cases["witness"][0].replay(changed("witness", "modal yes", "modal no")),
        cases["witness"][0].replay(answers["witness"], "(work 2000 (internal equational))"),
        cases["fixed"][0].replay(answers["coin"]),
        cases["both"][0].replay(answers["coin"]),
        cases["cover"][0].replay(answers["unsealed"]),
    ]
    for row in batch("changed", forged):
        assert row[0] == "gslt:refused", row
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
