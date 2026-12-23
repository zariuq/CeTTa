#!/usr/bin/env python3
"""Read the same proof forward in the chainer and as a compiled GSLT judgment."""
import argparse
from pathlib import Path
import json
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from check_authored_judgments import query
from guest_derivations import compile_source, forms
from check_contextual_gslt import run

# P2 targets from ngeiswei/chaining, experimental/backward-via-forward.
GOALS = {
    "simplification": (3, "(imp (imp p q) (imp p p))"),
    "identity": (5, "(imp p p)"),
    "pm2.43": (7, "(imp (imp p (imp p q)) (imp p q))"),
    "imim2": (7, "(imp (imp p q) (imp (imp r p) (imp r q)))"),
    "jarr": (13, "(imp (imp (imp p q) r) (imp q r))"),
    "pm2.27": (13, "(imp p (imp (imp p q) q))"),
    "imim1": (15, "(imp (imp p q) (imp (imp q r) (imp p r)))"),
}


TRANSFER = {
    "pm2.83": (25, "(imp (imp p (imp q r)) (imp (imp p (imp r s)) (imp p (imp q s))))"),
    "loolin": (26, "(imp (imp (imp p q) (imp q p)) (imp q p))"),
}

ATOMS = {}


def formula(term):
    if isinstance(term, str):
        # A proof of a ground goal may leave a schematic cut formula.
        # Instantiate every remaining propositional variable consistently.
        if term.startswith("$"):
            term = "p"
        n = ATOMS.setdefault(term, len(ATOMS))
        index = '("S" ' * n + '("Z")' + ')' * n
        return f'("Prop" {index})'
    if len(term) == 2 and term[0] == "notp":
        return f'("Not" {formula(term[1])})'
    if len(term) == 3 and term[0] == "imp":
        return f'("Imp" {formula(term[1])} {formula(term[2])})'
    raise ValueError(term)


def proof(item):
    node, name, children = item
    assert node == "Node"
    if not children:
        return {"ax1": '("AxOne")', "ax2": '("AxTwo")', "ax3": '("AxThree")'}[name]
    assert name == "mp"
    (a, f, _), (b, x, middle) = children
    assert a == b == "Claim"
    return f'("MP" {formula(middle)} {proof(f)} {proof(x)})'


def main(binary, long_run):
    base = ROOT / "examples/atp"
    with tempfile.TemporaryDirectory(prefix="atp-p2-") as directory:
        work = Path(directory)
        theory = compile_source(binary, base/"Hilbert.module", work)
        driver = work/"p2.metta"
        lines = [f'!(import! &self {json.dumps(str(base/"nil_chainer.metta"))})']
        lines.extend(["!(bind! &plans (new-space))", "!(bind! &lemmas (new-space set))",
                      "!(let $p (nc:prepare) (add-atom &plans (plan $p)))"])
        for size, goal in GOALS.values():
            lines.append(f'''!(match &plans (plan $p)
                (let* (($rb (nc:p2))
                       ($cold (nc:controller $p $rb (new-space set) {size} () 0 100000))
                       ($warm (nc:controller $p $rb &lemmas {size} () 0 100000))
                       ($first (once (nc:prove $rb {size} {goal})))
                       ($from-scratch (nc:forward $rb $cold {goal}))
                       ($transfer (nc:forward $rb $warm {goal}))
                       ($_learned (nc:learn &lemmas $from-scratch)))
                   (Proofs $first $from-scratch $transfer)))''')
        extra = TRANSFER if long_run else {}
        for size, goal in extra.values():
            lines.append(f'''!(match &plans (plan $p)
                (let* (($rb (nc:p2))
                       ($warm (nc:controller $p $rb &lemmas {size} () 0 500000)))
                  (nc:forward $rb $warm {goal})))''')
        lines.extend([
            '!(let $rb (nc:p2) (collapse (nc:prove $rb 4 (imp p p))))',
            '!(let $rb (nc:p2) (collapse (nc:check $rb (imp p q) (Trace (ax1 ax1 ax2 mp mp)))))',
            '!(let $rb (nc:p2) (collapse (nc:check $rb (imp p p) (Trace (ax1 ax1 ax2 mp)))))',
            '!(let $rb (nc:p2) (collapse (nc:check $rb (imp p (imp q p)) (Trace ($name)))))',
            '''!(let* (($rb (nc:p2)) ($p (once (nc:search $rb 5 (imp p p))))
                ($_drop (remove-atom $rb (rule ax2 $x $y))))
                (collapse (nc:check $rb (imp p p) $p)))''',
            """!(let* (($input (new-space))
                        ($_1 (add-atom $input (: rain wet)))
                        ($_2 (add-atom $input (: seed planted)))
                        ($_3 (add-atom $input (: grow (-> wet planted alive))))
                        ($rb (nc:project $input)) ($plan (nc:prepare))
                        ($control (nc:controller $plan $rb (new-space set) 3 ((grow 2)) 2 10000)))
                    (let (Solved $_t $result $_layers) (nc:forward $rb $control alive) $result))""",
            """!(let* (($input (new-space)) ($_1 (add-atom $input (: broken (->)))))
                    (nc:project $input))""",
            """!(let* (($rb (nc:p2)) ($p (nc:prepare)))
                   (case (nc:controller $p $rb (new-space set) 5 () 0 0)
                     (((ControlIncomplete (LangPendingV1 $x)) paused) ($other invalid))))""",
            '''!(let* (($rb (nc:p2)) ($p (nc:prepare)) ($book (new-space set))
        ($c (nc:controller $p $rb $book 5 ((mp 1)) 2 100000))
        ($solution (nc:forward $rb $c (imp p p)))
        ($learned (nc:learn $book $solution))
        ($_rule (add-atom $rb (rule both paired ((imp p p) (imp (notp z) (notp z))))))
        ($one (nc:controller $p $rb $book 11 ((mp 1)) 4 100000))
        ($too-few (nc:controller $p $rb $book 10 ((mp 1)) 4 100000))
        ($cheap (nc:controller $p $rb $book 11 ((mp 1)) 3 100000))
        ((Solved (Trace $trace) $_ok $rounds) (nc:forward $rb $one paired))
        ($short (nc:forward $rb $too-few paired))
        ($limited (nc:forward $rb $cheap paired))
        ($_mut (remove-atom $rb (rule ax2 $x $y)))
        ($stale (nc:forward $rb $one paired))
        ($fresh (nc:controller $p $rb $book 5 () 0 100000))
        ($absent (nc:forward $rb $fresh (imp p p))))
    (Transfer (> $learned 0) $rounds (size-atom $trace) (nc:cost ((mp 1)) $trace)
              $short $limited $stale $absent))''',
            """!(let* (($rb (nc:p2)) ($plan (nc:prepare)))
                (nc:controller $plan $rb (new-space set) 5 ((mp 1) (mp 2)) 2 10000))""",
            """!(let* (($input (new-space)) ($_a (add-atom $input (: dup a)))
                        ($_b (add-atom $input (: dup b))))
                    (nc:project $input))""",
        ])
        driver.write_text("\n".join(lines)+"\n")
        results = run(binary, "--lang", "petta", "--profile", "extended", driver).splitlines()
        expected = ["()"] * 5 + [
            "(Checked (Node grow ((Claim (Node rain ()) wet) (Claim (Node seed ()) planted))))",
            "(MalformedRules (broken))", "paused",
            "(Transfer true 3 11 4 (NoProofWithin 10 4) (NoProofWithin 11 3) StaleControl (NoProofWithin 5 0))",
            "InvalidPolicy", "(MalformedRules InvalidRuleNames)"]
        if results[:2] != ["true"] * 2 or results[-len(expected):] != expected:
            raise AssertionError([s[:130] for s in results])
        queries = []
        data = results[2:-len(expected)]
        for record, (size, goal) in zip(data[:len(GOALS)], GOALS.values(), strict=True):
            [(name, direct, cold, warm)] = forms(record)
            if name != "Proofs":
                raise ValueError(name)
            [target] = forms(goal)
            for tag, (trace, steps), _, rounds in (cold, warm):
                if tag != "Solved" or trace != "Trace" or len(steps) > size or int(rounds) > len(steps):
                    raise ValueError(record[:160])
            for verdict, tree in (direct, cold[2], warm[2]):
                if verdict != "Checked":
                    raise ValueError(verdict)
                evidence = proof(tree)
                queries.extend([f'(query proves {evidence} {formula(target)})',
                                f'(query proves {evidence} ("Prop" ("Z")))'])
        for record, (name, (size, goal)) in zip(data[len(GOALS):], extra.items(), strict=True):
            [(tag, (trace, steps), (status, tree), rounds)] = forms(record)
            if (tag != "Solved" or trace != "Trace" or status != "Checked"
                    or len(steps) > size or int(rounds) >= len(steps)):
                raise AssertionError(record[:120])
            [target] = forms(goal)
            evidence = proof(tree)
            queries.extend([f'(query proves {evidence} {formula(target)})',
                            f'(query proves {evidence} ("Prop" ("Z")))'])
            print(name, len(steps), "unfolded nodes in", rounds, "forward steps")
        observed, _ = query(binary, work, "replay", theory, *queries)
        if observed != ["(queried proves answered)", "(queried proves refused)"] * (3 * len(GOALS) + len(extra)):
            raise AssertionError(observed)
        print(f"PASS: {len(GOALS)} P2 goals by enumeration and cold/warm forward tables, "
              f"{len(extra)} additional targets by lemma transfer, "
              f"{len(queries)} GSLT replays, resource charges, scope and stale-rule checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--long", action="store_true", help="include loowoz, pm2.83 and loolin")
    args = parser.parse_args()
    if args.long:
        GOALS["loowoz"] = (19, "(imp (imp (imp p q) (imp p r)) (imp (imp q p) (imp q r)))")
    main(args.binary.resolve(), args.long)
