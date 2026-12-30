"""Theory arguments, independent finite interpretations, and their evidence."""
import argparse
import json
from pathlib import Path
import tempfile

from laws import ask
from structural import run


KEYS = "tests/oslf/Interpretations.module"
PANELS = "tests/oslf/Selectors.module"


def interfaces(cmd):
    base = "tests/gslt/Interfaces.module#"
    for selected in ("Matched", "SameLaw", "Unaffected", "FullLaws", "SameFact"):
        image = json.loads(run(cmd, "--ntt", base + selected))
        assert image["arguments"][0]["admitted_by"] == "inclusion", (selected, image)
    for selected in ("WrongDomain", "MissingUnit", "Shadowed", "OtherFact"):
        assert "lacks required declarations" in run(cmd, "--ntt", base + selected, ok=False)
    for name, why in [("DifferentLaw", "Unique refuted at LawU"), ("GroundOnly", "Free refuted at GroundLaw")]:
        assert why in run(cmd, "--ntt", base + name, ok=False)
    # A constructor named x changes an implicit x. An explicit x:T
    # still binds the variable, even in the presence of that constructor.
    ask(cmd, base + "Unaffected", "(holds A (dia (rule Hold) (is A)))", "established")
    ask(cmd, base + "Unaffected", "(holds D (dia (rule Hold) (is D)))", "refuted")
    fact, = json.loads(run(cmd, "--ntt", base + "SameFact"))["inferences"]
    assert "formation" not in fact and 'mark ("A")' in fact["transform"] and "Mark" in fact["declaration"]
    ask(cmd, base + "SameFact", "(holds A (judges (mark ?)))", "established")
    ask(cmd, base + "SameFact", "(holds B (judges (mark ?)))", "refuted")
    print("Theory inclusion keeps variable sorts, algebra laws, local resolution and judgment bodies")


def admissions(cmd, folder):
    image = json.loads(run(cmd, "--ntt", KEYS))
    arg, = image["arguments"]
    assert arg["admitted_by"] == "checked-laws"
    law, = arg["checks"]
    assert law["law"] == "Total" and law["argument"]["theory"] == "Actual"
    for field, where in [("argument", KEYS+"#Actual"), ("extension", KEYS)]:
        proof = json.dumps(law[field])
        assert json.loads(run(cmd, "--replay", where, law["query"], "-", data=proof))["checked"] == "established"
        damaged = proof.replace("Hit1", "Miss")
        assert damaged != proof and run(cmd, "--replay", where, law["query"], "-", data=damaged, ok=False)
    ask(cmd, KEYS, "(holds (Request First) (dia (is Ok)))", "established")
    assert "refuted at Extended" in run(cmd, "--ntt", KEYS+"#Extended", ok=False)
    # A consuming definition must not supply a law that its argument lacked.
    changed = folder/"Changed.module"
    src = Path(KEYS).read_text().replace("Hit2: (Lookup Second) = Ok;", "")
    changed.write_text(src.replace("arg\n    Types", "arg Equations { Hit2: (Lookup Second) = Ok; }\n    Types"))
    assert "refuted at Actual" in run(cmd, "--ntt", changed, ok=False)
    print("Both argument and extension evidence replayed, stale inputs and circular admission refused")


def models(cmd):
    for stage, name, answer in [("Bits", "valid", "established"), ("Partial", "missing", "refuted"),
                                ("Alternative", "many", "refuted"), ("Constant", "wrong", "refuted")]:
        ask(cmd, KEYS+"#"+stage, f"(law Reading {name})", answer)
    mapping = "(models SelfInverse (sorts (X Digit)) (operators (Switch (graph turn))))"
    good = run(cmd, "--ask", KEYS+"#Bits", mapping)
    for stage in ("Alternative", "Partial", "Constant"):
        run(cmd, "--replay", KEYS+"#"+stage, mapping, "-", data=good, ok=False)
    for problem in [mapping.replace("X Digit", "X Digit) (X Digit"),
                    mapping.replace("(graph turn)", "Zero"),
                    mapping.replace("turn", "absent"),
                    mapping.replace("X Digit", "X Zero"),
                    "(models Missing)", "(models SelfInverse)"]:
        run(cmd, "--ask", KEYS+"#Bits", problem, ok=False)
    print("Finite operations must be total, single-valued, well-typed and satisfy the requested equations")


def guarded(cmd, folder):
    limited = KEYS+"#Limited"
    digits = KEYS+"#Digits"
    ask(cmd, limited, "(law Reading restricted)", "established")
    ask(cmd, digits, "(law Reading unrestricted)", "refuted")
    ask(cmd, limited, "(rel reason One Zero)", "established")
    ask(cmd, limited, "(rel:reason value:Zero value:One)", "refuted")
    ask(cmd, limited, "(forall:Digit (lam d (rel:choose d)))", "established")
    run(cmd, "--ask", limited, "(rel reason One ?)", ok=False)
    test = ("(models Guarded (sorts (X Digit)) (operators (Project (graph project))) "
            "(judgments (selected choose) (blocked reason)))")
    good = run(cmd, "--ask", limited, test)
    run(cmd, "--replay", digits, test, "-", data=good, ok=False)
    for bad in [test.replace("choose", "project"), test.replace("reason", "missing"),
                test.replace("selected choose", "selected choose) (selected choose")]:
        run(cmd, "--ask", limited, bad, ok=False)
    table = folder / "waivers.txt"
    for contents, want in [("", "suspended"), ("(Waiver One Zero)", "established"),
                           ("closed Waiver", "refuted"), ("closed Waiver\n(Waiver Zero Zero)", "refuted")]:
        table.write_text(contents+"\n")
        ask(cmd, KEYS+"#Filed", test.replace("reason", "Waiver"), want, f"tables={table}")
    path = "(models Directed (sorts (X Digit)) (operators (Project (graph project)) (Done One)))"
    ask(cmd, digits, path, "established")
    ask(cmd, digits, path.replace("Directed", "Along"), "refuted")
    ask(cmd, KEYS+"#Loop", path, "refuted")
    rename = "(models SamePlace (sorts (N Name) (Body Term)) (operators (F Scope) (G Scope)))"
    ask(cmd, KEYS+"#Abstractions", rename, "established")
    ask(cmd, KEYS+"#Abstractions", rename.replace("SamePlace", "OtherPlace"), "refuted")
    unused = "(models HasNoInput (sorts (X Digit) (Impossible Void)) (operators (L Zero) (R One)))"
    ask(cmd, digits, unused, "established")
    ask(cmd, digits, unused.replace("Void", "Digit"), "refuted")
    print("Premise images preserve scope and separate a step, a path and absence of every output")


def equations(cmd, folder):
    # An unused binding still requires an inhabitant. Merely declaring
    # its sort cannot identify the constants on opposite sides.
    original = Path(KEYS).read_text()
    empty = KEYS + "#HasNoInput"
    proof = ask(cmd, empty, "(equal L R)", "refuted")
    file = folder / "WithInput.module"
    file.write_text(original.replace('X ::= "L"', 'Witness . |- : Impossible; X ::= "L"'))
    populated = str(file) + "#HasNoInput"
    ask(cmd, populated, "(equal L R)", "established")
    run(cmd, "--replay", populated, "(equal L R)", "-", data=json.dumps(proof), ok=False)

    # The two extrusion operators have different binding behaviour.
    # Neither may be chosen as a canonical restriction for the other.
    image = json.loads(run(cmd, "--ntt", "tests/tcalc/modules/gslt/TwoRestrictions.module"))
    assert image["conversion"] == "representatives" and "structural" not in image
    assert all("structural_law" not in r for r in image["rules"])
    print("Empty and inhabited law domains and overlapping structural presentations distinguished")


def constant_operands(cmd, folder):
    module = Path("tests/oslf/EquationalDomains.module")
    for selected, pattern, universal in [
        ("One", "(F {})", False), ("All", "(F {})", True),
        ("OnePair", "(F (G {}))", False), ("Opposite", "(F (G {}))", False),
        ("AllPairs", "(F (G {}))", True), ("TwiceAtA", "(F (F {}))", False),
    ]:
        for value in ("A", "B"):
            query = f"(equal {pattern.format(value)} {value})"
            want = "established" if universal or value == "A" else "refuted"
            ask(cmd, f"{module}#{selected}", query, want, "work=500")

    # Keep both the theory name and law label unchanged. Moving a
    # name into the telescope changes the scope of its occurrences.
    dest = folder / "Words.module"
    prefix = 'Module M { Theory T { Types { X; } Terms { X ::= "A" | "B"; F . x:X |- : X; } '
    src = prefix + 'Equations { Law . %s |- "F"(A) = A; } } theory T }'
    query = "(equal (F B) B)"
    dest.write_text(src % "A:X")
    universal = ask(cmd, dest, query, "established")
    dest.write_text(src % "")
    local = ask(cmd, dest, query, "refuted")
    assert local["assuming"] == universal["assuming"]
    run(cmd, "--replay", dest, query, "-", data=json.dumps(universal), ok=False)
    dest.write_text(src % "A:X")
    run(cmd, "--replay", dest, query, "-", data=json.dumps(local), ok=False)
    print("A law at one constant cannot license a universal identity or a universal cancellation")


def involutions(cmd):
    root = "tests/oslf/EquationalDomains.module#"
    law = "(forall x X (equal (F (F (var x))) (var x)))"
    fixed = "(exists a X (equal (F (var a)) (var a)))"
    # Independent reference states are a seed and the parity of the
    # number of applications. This distinguishes S^2 = id from S = id.
    for selected in ("Forward", "Backward", "Short", "Mixed"):
        module = root+selected
        ask(cmd, module, law, "established")
        ask(cmd, module, fixed, "refuted")
        for n in (4, 5):
            ask(cmd, module, f"(countOf {n} x X top)", "established" if n == 4 else "refuted")
        for seed in ("A", "B"):
            term = seed
            for exponent in range(7):
                normal = seed if not exponent % 2 else f"(F {seed})"
                ask(cmd, module, f"(equal {term} {normal})", "established")
                ask(cmd, module, f"(equal {term} (F {normal}))", "refuted")
                term = f"(F {term})"
    ask(cmd, root+"Id", fixed, "established")
    ask(cmd, root+"Id", "(countOf 3 x X top)", "refuted")
    # A different recursive constructor still has an open domain.
    ask(cmd, root+"Infinite", "(countOf 4 x X top)", "established")
    ask(cmd, root+"Infinite", "(countOf 5 x X top)", "suspended")
    # A local instance and a guarded law can both fail away from A.
    for selected in ("Ground", "Guarded"):
        ask(cmd, root+selected, "(equal (F (F A)) A)", "established", "work=500")
        ask(cmd, root+selected, "(equal (F (F B)) B)", "refuted", "work=500")
        ask(cmd, root+selected, law, "refuted", "work=500")
    # An operational rule inspecting the constructor still needs both
    # spellings. The step under the equation is witnessed explicitly.
    image = json.loads(run(cmd, "--ntt", root+"Observe"))
    assert image["conversion"] == "representatives"
    ask(cmd, root+"Observe", "(holds (F (F (F A))) (dia (is B)))", "established", "work=500")
    print("Both orientations of involution, finite quotient coverage, guards and inspections passed")


def selectors(cmd, folder):
    # The pair condition is weaker than a designated total selector.
    somebody = ("(forall j Quorum (forall k Quorum (exists m Member "
                "(and (equal (Has (var j) (var m)) Yes) (equal (Has (var k) (var m)) Yes)))))")
    ask(cmd, PANELS+"#Facts", somebody, "established", "work=10000")
    assert "refuted at Facts" in run(cmd, "--ntt", PANELS+"#PartialUse", ok=False)
    image = json.loads(run(cmd, "--ntt", PANELS+"#ValidUse"))
    assert [r["law"] for r in image["arguments"][0]["checks"]] == ["LeftLaw", "RightLaw"]
    valid = ask(cmd, PANELS+"#ValidUse", "(holds (Ask Left Right) (dia (is (Agree Ben))))", "established")
    assert valid["assuming"] == image["assuming"]
    assert {row["law"] for row in valid["assuming"]} == {"LA", "LB", "RB", "RC", "LL", "LR", "RL", "RR"}
    ask(cmd, PANELS+"#ValidUse", "(holds (Ask Left Right) (atLeast 2 top))", "refuted")
    ask(cmd, PANELS, "(law Compliance valid)", "established")

    # Stating an equation is not independent evidence about a table.
    # In the presentation the equation forces Ben into Right. In the
    # closed table Dan has replaced him and the designated choice fails.
    edited = folder/"Changed.module"
    text = Path(PANELS).read_text().replace("RB: (Has Right Ben)", "RD: (Has Right Dan)")
    edited.write_text(text.replace("RB: member(Right,Ben)", "RD: member(Right,Dan)"))
    facts = ask(cmd, str(edited)+"#Facts", somebody, "refuted", "work=10000")
    assert facts["assuming"] == [dict(theory="Facts", law=name) for name in ("LA", "LB", "RD", "RC", "LR")]
    asserted = json.loads(run(cmd, "--ntt", str(edited)+"#Conditional"))
    assert asserted["arguments"][0]["admitted_by"] == "inclusion"
    assert "checks" not in asserted["arguments"][0]
    premises = facts["assuming"] + [dict(theory="Stated", law=law) for law in ("LeftLaw", "RightLaw")]
    assert asserted["assuming"] == premises
    for selected in ("Stated", "Conditional"):
        stage = str(edited)+"#"+selected
        claim = "(equal (Has Right Ben) Yes)"
        proof = ask(cmd, stage, claim, "established")
        assert proof["assuming"] == premises
        assert ask(cmd, stage, somebody, "established", "work=10000")["assuming"] == premises
        assert ask(cmd, stage, somebody, "suspended", "work=1")["assuming"] == premises
        # A true verdict with a lost, invented or misattributed premise
        # must fail even when the proof nodes themselves are intact.
        for change in (None, premises[:-1], premises + premises[-1:],
                       premises[:-1] + [dict(theory="Facts", law="RightLaw")]):
            forged = proof.copy()
            if change is None:
                del forged["assuming"]
            else:
                forged["assuming"] = change
            run(cmd, "--replay", stage, claim, "-", data=json.dumps(forged), ok=False)
    assert "assuming" not in ask(cmd, edited, "(law Compliance valid)", "refuted")
    assert "refused" in run(cmd, "--ask", str(edited)+"#Stated", "(models Group)", ok=False)
    print("A common member, a named selector, an assumed law and a checked model have distinct answers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    cmd = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    with tempfile.TemporaryDirectory(dir="runtime") as directory:
        interfaces(cmd)
        admissions(cmd, Path(directory))
        models(cmd)
        guarded(cmd, Path(directory))
        equations(cmd, Path(directory))
        constant_operands(cmd, Path(directory))
        involutions(cmd)
        selectors(cmd, Path(directory))


if __name__ == "__main__":
    main()
