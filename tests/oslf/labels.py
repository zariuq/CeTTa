"""Labels on occurrences, empty remainders and projected presentations."""
import argparse
import json
from pathlib import Path
import tempfile

from readings import BASE, EXT, PUBLIC, config, get, new, send
from spatial import bag, batch
from structural import read_theories, run

PLAIN = '''Module Occurrences {
  Theory Actions() {
    Types { State; }
    Terms {
      "A" . |- : State;
      "B" . |- : State;
      "C" . |- : State;
      "D" . |- : State;
      "Wrap" . p:State |- : State;
      "Together" . xs:HashBag(State) |- : State;
    }
    Rewrites {
      Fire : "B" ~> "C";
      Again : "B" ~> "C";
      Other : "D" ~> "C";
      "Erase" . p:State |- "Wrap"(p) ~> "A";
      Lift : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory Actions()
}'''


def occurrences(cmd, folder):
    source = folder / "Actions.module"
    source.write_text(PLAIN)
    rows = []
    for offset in range(8):
        prefix = ["A"]*offset
        start, end = bag(*prefix, "B"), bag(*prefix, "C")
        rows += [
            (f"(dia (under Lift (rule Fire)) (is {end}))", start, True),
            ("(dia (under Lift (rule Again)) top)", start, True),
            ("(dia (under Lift (rule Other)) top)", start, False),
            ("(dia (rule Lift) top)", start, True),
            ("(dia (rule Fire) top)", start, False),
            ("(atLeast 2 (rule Lift) top)", start, False),
            ("(dia (under Lift (under Lift (rule Fire))) top)", bag("A", start), True),
        ]
    rows += [
        ("(dia:Lift top:State)", "B", False),
        ("(before:Fire built:B)", "C", True),
        ("(before:Fire built:D)", "C", False),
        ("(before:Erase top:State)", "C", False),
        ("(before (rule Erase) (is (Wrap B)))", "A", True),
        ("(before (rule Erase) (is D))", "A", False),
        ("(alwaysBefore (rule Erase) (isNot D))", "A", True),
    ]
    reports = batch(cmd, source, rows, "threads=4")
    assert any("(at 7)" in e for r in reports for o in r["observations"] for e in o["edges"])
    assert not any("unit_lifts" in r for r in reports)
    print(f"{len(rows)} occurrence, duplicate-target and partial inverse questions passed")


def premises(cmd, folder):
    """Follow the actual premise witnesses, including duplicate derivations."""
    source = folder / "Nested.module"
    source.write_text(PLAIN.replace("Types { State; }", "Types { State; Coin; Side; }")
                      .replace("Terms {", """Terms {
      "Toss" . |- : Coin; "Heads" . |- : Side; "Tails" . |- : Side;
      "First" . |- : State; "Second" . |- : State; "Third" . |- : State;""")
                      .replace("Rewrites {", """Rewrites {
      HeadsUp : "Toss" ~> "Heads";
      TailsUp : "Toss" ~> "Tails";
      FirstRule : if "B" ~> "C" then "First" ~> "A";
      SecondRule : if "First" ~> "A", "Toss" ~> "Heads" then "Second" ~> "D";
      ThirdRule : if {"A","B"} ~> {"A","C"} then "Third" ~> "D";"""))
    questions = []
    for rule in ("Fire", "Again", "Other"):
        positive = rule != "Other"
        nested = f"(under SecondRule (under FirstRule (rule {rule})))"
        deep = f"(under ThirdRule (under Lift (rule {rule})))"
        for op, body, expected in [("dia", "top", positive), ("box", "bot", not positive)]:
            questions.append((f"({op} {nested} {body})", "Second", expected))
            questions.append((f"({op} {deep} {body})", "Third", expected))
    questions += [
        ("(dia (under SecondRule (rule HeadsUp)) top)", "Second", True),
        ("(dia (under SecondRule (rule TailsUp)) top)", "Second", False),
        ("(dia (under SecondRule (rule Fire)) top)", "Second", False),
        ("(atLeast 2 (under SecondRule (rule FirstRule)) top)", "Second", False),
    ]
    outputs = batch(cmd, source, questions, "threads=2")
    assert len(outputs[0]["observations"][0]["edges"]) == 2

    regex = "tests/tcalc/modules/oslf/RegexCore.module#RegexDerivatives"
    subject = "(rx:nullable (rx:union (rx:concat rx:epsilon rx:zero) rx:epsilon))"
    rows = [
        ("(under NULL-UNION (rule NULL-EPSILON))", True),
        ("(under NULL-UNION (rule NULL-ZERO))", False),
        ("(under NULL-UNION (under NULL-CONCAT (rule NULL-ZERO)))", True),
        ("(under NULL-UNION (under NULL-CONCAT (rule AND-TF)))", True),
        ("(under NULL-UNION (under NULL-CONCAT (rule AND-FT)))", False),
        ("(under NULL-UNION (rule OR-FT))", True),
    ]
    batch(cmd, regex, [(f"(dia {label} (is rx:true))", subject, yes) for label, yes in rows])
    print(f"{len(questions)+len(rows)} paths through nested, repeated and cross-sort premises passed")


def homogeneous(cmd):
    step = bag(get(PUBLIC), send(PUBLIC))
    rows = [
        ("(dia:ParCong top:Proc)", step, True),
        ("(box:ParCong nonEmpty:PPar)", step, False),
        ("(dia (under ParCong (rule Comm)) top)", step, True),
        ("(dia (under ParCong (under ParCong (rule Comm))) top)", step, True),
        ("(atLeast 2 (rule ParCong) top)", step, False),
        ("(dia:ParCong top:Proc)", send(PUBLIC), False),
        ("(dia:Comm top:Proc)", step, True),
        ("(dia (under Comm any) top)", step, False),
        ("(dia (under ParCong (under Comm any)) top)", step, False),
        ("(box (under ParCong (under Comm any)) bot)", step, True),
        (f"(before (rule Comm) (is {step}))", "PZero", True),
        ("(before (rule Comm) (is PZero))", "PZero", False),
    ]
    results = batch(cmd, BASE, rows)
    for result in results[:4]:
        assert result["unit_lifts"] == [{"context": "ParCong", "operator": "PPar", "unit": "PZero"}]
    assert "unit_lifts" not in results[6]
    assert all(not answer["observations"] for answer in results[7:10])
    rules = {r["name"]: r["step_premise"] for r in json.loads(run(cmd, "--ntt", BASE))["rules"]
             if r["kind"] != "equation"}
    assert rules == {"Comm": False, "ParCong": True}
    print("A parallel unit supplies the empty remainder for direct and nested labels")


def projected(cmd, folder):
    theories = dict(read_theories())
    module = folder / "Processes.module"
    module.write_text(theories["PiCalc"])
    send = "(PiOut (fvar a) (fvar b))"
    pair = bag(send, "(PiInp (fvar a) (lam PiNil))")
    under = "(PiNu (lam (bag (PiInp (bvar 0) (lam PiNil)) (PiOut (bvar 0) (bvar 0)))))"
    rows = [
        ("(built:PiNu (lam k top:Proc))", send, True),
        ("(everyBuilt:PiNu (lam k bot:Proc))", send, False),
        ("(built:PiRep built:PiNil)", "PiNil", True),
        ("(dia:Comm empty:PiPar)", pair, True),
        ("(dia:ParCong empty:PiPar)", pair, True),
        ("(dia (under ResCong (rule Comm)) top)", under, True),
        ("(box:Comm bot:Proc)", send, True),
        ("(atLeast 2 (rule ResCong) top)", pair, False),
        ("(built:PiNu (lam k bot:Proc))", send, None),
    ]
    results = batch(cmd, module, rows)
    assert "PiNu" in results[0]["presentations"][0]["representative"]
    assert results[-1]["limits"] == ["constructor-presentations"]
    module.write_text(theories["MobileAmbientsComm"])
    amb = "(AAmb (fvar a) (ANu (lam (AOutName (bvar 0)))))"
    batch(cmd, module, [
        ("(built:ACap built:CapEps built:AZero)", "AZero", True),
        ("(built:ACap (built:CapIn top:Name) built:AZero)", "(AIn (fvar a) AZero)", True),
        ("(built:AAmb top:Name top:Proc)", "AZero", False),
        ("(built:AAmb top:Name nonEmpty:APar)", amb, True),
    ])
    print("Scope, replication, capability and boundary representatives checked")


def limits(cmd):
    coins = Path("tests/tcalc/modules/oslf/Coins.module")
    for args, cause in [
        (["(dia top)", "Toss", "0"], "rounds"),
        (["(dia top)", "Toss", "1", "work=5"], "step-listing"),
        (["(and top top)", "Toss", "2", "work=1"], "work"),
    ]:
        r = json.loads(run(cmd, coins, *args))
        assert r["answer"] == "suspended" and cause in r["limits"], (cause, r)
    [r, _] = batch(cmd, BASE, [("(atLeast 999 backward (rule Comm) top)", "PZero", None),
                               ("(before:Comm bot:Proc)", "PZero", False)])
    assert r["limits"] == ["predecessor-coverage"]


def concrete_incoming(info, rule):
    outgoing = {o["term"]: o for o in info["observations"] if o["direction"] == "forward"}
    for witness in info["predecessor_witnesses"]:
        source = outgoing[witness["predecessor"]]
        index = witness["forward_edge"]
        assert source["targets"][index] == witness["target"]
        if f'(rewrite "{rule}"' in source["edges"][index]:
            return source
    raise AssertionError((rule, info))


def attached_issuer(cmd, folder):
    """Only the selected question block can supply a typed allocation relation."""
    state = config(new("PZero"))
    checked = [("(dia:Allocate top:Configuration)", state, True),
               ("(before:Allocate top:Configuration)", config("PZero"), False)]
    original = batch(cmd, EXT, checked)
    assert original == batch(cmd, f"{EXT}#Allocation(rho.RhoCalc())", checked)
    assert original[0]["allocation"]["relation"] == "FreshAtom"
    assert '"new:0"' in original[0]["observations"][0]["provider"]
    base = json.loads(run(cmd, "--ntt", f"{EXT}#rho.RhoCalc"))
    assert base["theory"] == "rho.RhoCalc" and "allocation" not in base

    (folder / BASE.name).write_text(BASE.read_text())
    module = folder / "Named.module"
    header = "Strategy Supply for Allocation { Given { FreshAtom(world, _); } issue: FreshAtom; }"
    text = EXT.read_text()
    assert header in text
    quoted = text.replace('"FreshAtom"', '"next-atom"').replace(header, '''
  Strategy Visit for rho.RhoCalc { Value { PZero; } Eval {} }
  Strategy «Provide-one» for «Allocation» { Given { «next-atom»(w, _); } issue: «next-atom»; }''')
    module.write_text(quoted)
    given = batch(cmd, module, checked)
    assert given[0]["allocation"]["relation"] == "next-atom"
    assert '"next-atom"' in given[0]["observations"][0]["provider"]
    assert "conflicting allocation" in run(cmd, "--ntt", module, "allocate=FreshAtom", ok=False)
    facts = folder / "inputs.table"
    facts.write_text("(next-atom World0 (fvar forged))\n")
    assert "competing providers" in run(cmd, "--ntt", module, f"tables={facts}", ok=False)

    # A qualified target is resolved in the calling file. An extension
    # importing the same declarations does not inherit the issuer.
    (folder / EXT.name).write_text(text)
    module.write_text('''import "RhoWithNew.module" as ops
import "Rho.module" as base
Module Selected {
  Theory Outside { ops.Allocation(base.RhoCalc) }
  Strategy Here for ops.«Allocation» { Given { FreshAtom(w, _); } issue: FreshAtom; }
  theory ops.Allocation(base.RhoCalc)
}''')
    batch(cmd, f"{module}#ops.Allocation(base.RhoCalc)", checked)
    batch(cmd, f"{module}#Outside", [("(dia top)", state, None)])

    for bad in ["FreshAtom(_, n)", "FreshAtom(_, _)", "FreshAtom(w, n)", "FreshAtom(w)",
                "FreshAtom", "Other(w, _)", "FreshAtom(w, _); FreshAtom(n, _)"]:
        module.write_text(text.replace("FreshAtom(world, _)", bad))
        assert "issue" in run(cmd, "--ntt", module, ok=False)
    for bad in ["FreshAtom@X", "1", "FreshAtom, Other", ""]:
        module.write_text(text.replace("issue: FreshAtom", f"issue: {bad}"))
        assert "plain" in run(cmd, "--ntt", module, ok=False)
    module.write_text(text.replace('"FreshAtom"(w,n)', '"FreshAtom"(n,w)'))
    assert "allocation needs a supply and a separate unused output" in run(cmd, "--ntt", module, ok=False)
    print("Selected, qualified and renamed issuers preserve private names and reject malformed supplies")


def incoming(cmd, folder):
    root = Path("tests/tcalc/modules/oslf")
    for language, sort, rule, goal in [
        ("Crashing", "State", "Crash", "Halted"),
        ("Lambda", "Term", "Beta", "(Lam (lam (bvar 0)))"),
        ("TinyML", "Expr", "IfTrue", "(Inject BoolF)"),
        ("TinyML", "Expr", "SndPair", "(Inject BoolT)"),
    ]:
        module = root / (language + ".module")
        pair = [(f"(before:{rule} top:{sort})", goal, True),
                (f"(alwaysBefore:{rule} bot:{sort})", goal, False)]
        for report in batch(cmd, module, pair):
            concrete_incoming(report, rule)
    # A name-issuing step always extends the world. No interpretation
    # of FreshAtom can make its target an empty world.
    batch(cmd, BASE.with_name("RhoWithNew.module"), [
        ("(before:Allocate top:Configuration)", "(Config World0 PZero)", False),
        ("(before:AllocatePar top:Configuration)", "(Config World0 PZero)", False),
    ])
    [comm, direct] = batch(cmd, BASE, [("(before:Comm top:Proc)", "PZero", True),
                                        ("(before top)", "PZero", True)])
    for report in (comm, direct):
        concrete_incoming(report, "Comm")

    # Supply exactly the interpretations left out of the default inputs.
    for module, option, data, rules, sort, target in [
        ("CCSRec.module", "definitions",
         "0 | (CTau CNil)\n1 | (CAct (bvar 0) CNil)\n1 | (CCoAct (bvar 0) CNil)\n",
         ["CallTau", "CallAct", "CallCoAct", "CallCall"], "Proc", "CNil"),
        ("RegexCore.module#RegexDerivatives", "tables", "(rx:scalar_ne a b)\n",
         ["DERIV-LITERAL-NE"], "Regex", "rx:zero"),
    ]:
        source = root / module
        settings = folder / option
        settings.write_text(data)
        questions = [(f"(before:{r} top:{sort})", f"(alwaysBefore:{r} bot:{sort})")
                     for r in rules]
        absent = batch(cmd, source, [(q, target, None) for pair in questions for q in pair])
        assert all("relation-interpretation" in r["limits"] for r in absent)
        rows = [(q, target, i == 0) for pair in questions for i, q in enumerate(pair)]
        results = batch(cmd, source, rows, f"{option}={settings}", "threads=2")
        for rule, yes, no in zip(rules, results[::2], results[1::2]):
            concrete_incoming(yes, rule)
            concrete_incoming(no, rule)
    print("Forward witnesses resolve erased variables, scoped substitution and five pairs with providers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    cmd = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        folder = Path(directory)
        occurrences(cmd, folder)
        premises(cmd, folder)
        homogeneous(cmd)
        projected(cmd, folder)
        incoming(cmd, folder)
        attached_issuer(cmd, folder)
        limits(cmd)


if __name__ == "__main__":
    main()
