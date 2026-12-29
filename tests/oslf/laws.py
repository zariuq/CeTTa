"""Conformance of the four judgments, typed bindings and equation classes."""
from argparse import ArgumentParser
import json
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from structural import run


ASSIGN = "tests/oslf/Registers.module"
GUARDS = "tests/tcalc/guarded_equations.module"
ALIAS = "tests/tcalc/modules/oslf/Aliased.module"


def ask(cmd, source, sentence, expected, *settings, rounds=4):
    answer = run(cmd, "--ask", source, sentence, str(rounds), *settings)
    data = json.loads(answer)
    assert data["answer"] == expected, (source, sentence, data)
    if expected != "suspended":
        check = run(cmd, "--replay", source, sentence, "-", *settings, data=answer)
        reply = {"checked": expected}
        if "assuming" in data:
            reply["assuming"] = data["assuming"]
        assert json.loads(check) == reply, (sentence, check)
    return data


def laws(cmd, directory):
    named = json.loads(run(cmd, "--ntt", ASSIGN))["laws"]
    assert named == [{"family": "Duties", "name": "owners", "parameters": ["n"]},
                     {"family": "Duties", "name": "returns", "parameters": []}]
    ask(cmd, ASSIGN, "(law Duties owners 1)", "established")
    ask(cmd, ASSIGN, "(law Duties owners 2)", "refuted")
    ask(cmd, ASSIGN, "(law Duties returns)", "established")
    ask(cmd, ASSIGN + "#WithNames", "(law Duties same)", "established")
    run(cmd, "--ask", ASSIGN, "(law Duties same)", ok=False)
    ask(cmd, "tests/oslf/Collections.module", "(countOf 4 s Registry top)", "established")
    ask(cmd, "tests/oslf/Collections.module", "(countOf 5 s Registry top)", "refuted")
    ask(cmd, "tests/oslf/Collections.module", "(countOf 4 s Stock top)", "suspended")
    must = "(forall h Handle (exists p Person (at (var h) (dia (is (var p))))))"
    unique = "(forall h Handle (not (atLeast 2 p Person (at (var h) (dia (is (var p)))))))"
    books = ("(forall h Handle (forall p (where Person (at (var h) (dia (is (var p))))) "
             "(at (var h) (judges (records ? (var p))))))")
    returns = ("(forall h Handle (forall p Person (at (Borrow (var h) (var p)) "
               "(mu X (or (is Returned) (and (dia top) (box X)))))))")
    for q in (must, unique, books, returns, "(inhabited Stage (is Returned))",
              "(implies Handle (dia (is Ada)) (not (dia (is Bea))))",
              "(holds Red (dia (is Ada)))", "(holds Blue (dia:Other built:Bea))",
              "(forall x Void bot)", "(forall x Person (exists x Handle (equal (var x) Red)))",
              "(forall x Person (exists y Person (not (equal (var x) (var y)))))",
              "(exists h Handle (atLeast 1 p Person (at (var h) (dia (is (var p))))))",
              "(countOf 0 x Void bot)", "(countOf 3 p Person top)"):
        ask(cmd, ASSIGN, q, "established")
    for q in (unique, books):
        ask(cmd, ASSIGN + "#Shared", q, "refuted")
    for q in ("(implies Handle (dia top) (dia (is Ada)))", "(inhabited Void top)",
              "(holds Red (atLeast 2 top))", "(countOf 4 p Person top)",
              "(exists x Handle (forall y Person (at (var x) (dia (is (var y))))))"):
        ask(cmd, ASSIGN, q, "refuted")
    ask(cmd, ASSIGN, must, "suspended", "work=1")
    ask(cmd, ASSIGN, returns, "suspended", rounds=0)
    # Adding a binder opens the domain to public atoms. A positive
    # witness remains valid. Exhaustion of the constants proves no bound.
    names = ASSIGN + "#WithNames"
    ask(cmd, names, "(exists x Person (equal (var x) Cal))", "established")
    count = "(countOf 4 p Person top)"
    row = ask(cmd, names, count, "suspended")
    assert row["input"] == {"formula": count, "subject": ""} and row["work"] > 0
    expected = dict(kind="sort-enumeration", operator="countOf", sort="Person", required=4, confirmed=3)
    assert row["obligations"] == [expected]
    query = "(forall x Person (rel Grant Red (var x)))"
    row = ask(cmd, names, query, "suspended")
    needs = [item for item in row["obligations"] if item.get("relation") == "Grant"]
    assert {item["arguments"] for item in needs} == {f'(("Red") ("{p}"))' for p in ("Ada", "Bea", "Cal")}
    assert {item["kind"] for item in row["obligations"]} == set(row["limits"])
    # A branch settled by its second alternative no longer needs the
    # first one's external relation. Keep the independent missing bound.
    prefix = "(or (rel Grant Red Ada) top)"
    assert "obligations" not in ask(cmd, names, prefix, "established")
    row = ask(cmd, names, f"(and {prefix} {count})", "suspended")
    assert row["obligations"] == [expected] and row["limits"] == ["sort-enumeration"]
    row = ask(cmd, names, "(holds (Request Red Ada) (dia (rule Permit) top))", "suspended")
    assert any(p.get("relation") == "Grant" and p["sort"] == "Stage" for p in row["obligations"])
    ask(cmd, names, "(forall x Person (equal (Seal (lam x (var x))) (Seal (lam x x))))", "refuted")
    ask(cmd, names, "(exists x Person (equal (Seal (lam x (var x))) (Seal (lam y Ada))))", "established")
    for bad in ("(forall x Unknown top)", "(forall x Handle (equal (var x) Ada))", "(at (var x) top)",
                "(exists x Handle (at (Borrow (var x) (var x)) top))", "(dia top)",
                "(forall x Void (at (var missing) top))", "(at Red (mu X (forall y (where Handle X) top)))",
                "(forall x Handle (rel Grant Ada (var x)))", "(countOf -1 x Void top)"):
        assert "refused" in run(cmd, "--ask", ASSIGN, bad, ok=False)
    answer = run(cmd, "--ask", ASSIGN, unique)
    assert run(cmd, "--replay", ASSIGN + "#Shared", unique, "-", data=answer, ok=False)
    table = directory / "access.table"
    opt = "tables=" + str(table)
    table.write_text("(Grant Red Ada)\n")
    ask(cmd, ASSIGN, "(rel Grant Red Ada)", "established", opt)
    ask(cmd, ASSIGN, "(not (rel Grant Blue Bea))", "suspended", opt)
    ask(cmd, ASSIGN, "(at (Request Blue Bea) (box bot))", "suspended", opt)
    ask(cmd, ASSIGN, "(at (Request Red Ada) (dia (is (Borrow Red Ada))))", "established", opt)
    authorized = ("(forall h Handle (forall p Person (or (not (at (Request (var h) (var p)) "
                  "(dia top))) (rel Grant (var h) (var p)))))")
    ask(cmd, ASSIGN, authorized, "suspended", opt)
    table.write_text("closed Grant\n(Grant Red Ada)\n")
    ask(cmd, ASSIGN, authorized, "established", opt)
    ask(cmd, ASSIGN, "(not (rel Grant Blue Bea))", "established", opt)
    print("Substitution, guarded domains, implication, inhabitation, ownership, authorization and edits passed")


def sorted_questions(cmd, directory):
    vocabulary = directory / "Language.module"
    vocabulary.write_text(run(cmd, "--ntt-module", ASSIGN))
    for q, expected in [
        ("(forall:Handle (lam h (exists:Person (lam p (at:Handle h "
         "(holds:Handle (lam current (judges:records current p))))))))", "established"),
        ("(exists:Handle (lam h (at:Handle h (dia:Assigned (is:Person value:Ada)))))", "established"),
        ("(countOf:Person 2 (lam p (at:Person p (isNot:Person value:Cal))))", "established"),
        ("(countOf:Person 3 (lam p (at:Person p (isNot:Person value:Cal))))", "refuted"),
        ("(implies:Handle (is:Handle value:Red) (dia:Assigned top:Person))", "established"),
        ("(inhabited:Handle (is:Handle value:Red))", "established"),
        ("(either:Law (equal:Handle value:Red value:Blue) "
         "(negate:Law (equal:Handle value:Red value:Red)))", "refuted"),
        ("(exists:Person (lam a (at:Person a (mu:Person (lam X (is:Person a))))))", "established"),
        ("(forall:Handle (lam h (at:Stage (value:Borrow h value:Ada) (dia:Release built:Returned))))",
         "established"),
        ("(rel:Grant value:Red value:Ada)", "suspended")]:
        proof = ask(cmd, ASSIGN, q, expected)
        assert proof["predicate_sort"] == "Sentence"
        assert json.loads(run(cmd, vocabulary, "(typed Sentence)", q))["answer"] == "established"
    for q in ["(exists:Handle (lam h (at:Person h top:Person)))",
              "(exists:Handle (lam h (at:Handle h (is:Person value:Cal))))",
              "(equal:Handle value:Red value:Ada)", "(countOf:Person -1 (lam p (equal:Person p p)))",
              "(inhabited:Handle top:Void)", "(rel:Grant value:Ada value:Red)"]:
        run(cmd, "--ask", ASSIGN, q, ok=False)
    print("Generated typed sentences round-trip and retain flexible field, modal, and judgment scopes")


def lexemes(cmd, directory):
    base = "tests/gslt/Lexemes.module"
    for theory, tests in [
        ("Finite", [
            ('(countOf 4 c Code top)', "established"),
            ('(countOf 5 c Code top)', "refuted"),
            ('(countOf 3 c Other top)', "established"),
            ('(countOf 4 c Other top)', "refuted"),
            ('(countOf 2 c Flag top)', "established"),
            ('(countOf 3 c Flag top)', "refuted"),
            ('(countOf 8 c Letter top)', "established"),
            ('(countOf 10 c Letter top)', "refuted"),
            ('(at (Mail "A0") (dia (is (as Code "A0"))))', "established"),
            ('(at (Mail "A0") (dia (is (as Other "A0"))))', "refuted"),
            ('(equal:Other "B0" "B0")', "established"),
            ('(equal:Sign "λ" "日")', "refuted"),
            ('(equal:Flag true false)', "refuted"),
            ('(forall:Code (lam c (at:Letter (value:Mail c) (dia:Open (is:Code c)))))', "established"),
        ]),
        ("Words", [
            ('(countOf 1 s Unique top)', "established"),
            ('(countOf 2 s Unique top)', "refuted"),
            ('(countOf 12 s Key top)', "established"),
            ('(forall s Key (at (var s) (dia top)))', "refuted"),
            ('(equal:Key "Àx5_" "Àx5_")', "established"),
        ]),
        ("Numbers", [
            ('(equal (Price 1.20) (Price 1.2))', "established"),
            ('(equal (Price -0.0) (Price 0.0))', "refuted"),
            ('(equal (Count -0002) (Count -2))', "established"),
            ('(equal:Double (valueAs:Double 1.20) (valueAs:Double 1.2))', "established"),
            ('(equal:Char "日" "日")', "established"),
        ]),
    ]:
        source = base + "#" + theory
        vocabulary = directory / (theory + ".module")
        vocabulary.write_text(run(cmd, "--ntt-module", source))
        for q, expected in tests:
            answer = ask(cmd, source, q, expected)
            if "predicate_sort" in answer:
                assert json.loads(run(cmd, vocabulary, "(typed Sentence)", q))["answer"] == "established"
    for q in ['(equal "A0" "A0")', '(equal:Other "B1" "B1")',
              '(equal (Checked "B1") (Checked "B1"))', '(equal:Sign "λa" "λa")',
              '(equal:Flag false unknown)', '(equal (Status "true") (Status "true"))']:
        run(cmd, "--ask", base, q, ok=False)
    for key in ["a.", "1a", "γ"]:
        run(cmd, "--ask", base + "#Words", f'(equal:Key "{key}" "{key}")', ok=False)
    run(cmd, "--ask", base + "#Numbers", "(equal (Price 2) (Price 2))", ok=False)
    many = base + "#Several"
    image = json.loads(run(cmd, "--ntt", many))
    assert [s["kind"] for s in image["literal_sorts"]] == ["String", "String", "Integer", "Integer", "Bool", "Bool"]
    row = '(Row "id" "sentence" 3 8 true false)'
    ask(cmd, many, f'(at {row} (dia (is (as Text "sentence"))))', "established")
    ask(cmd, many, f'(at {row} (dia (is (as Label "sentence"))))', "refuted")
    ask(cmd, many, '(equal:Text "abc" "abc")', "established")
    ask(cmd, many, '(equal:Seen true false)', "refuted")
    for q in ['(equal "id" "id")', '(equal true true)', '(equal 3 3)',
              '(equal (as Label "id") (as Text "id"))', '(equal (as Width 3) (as Position 3))']:
        run(cmd, "--ask", many, q, ok=False)
    print("Lexical languages, subtraction, overlap, literal types and native predicate round trips passed")


def equations(cmd, directory):
    guard = directory / "Unbox.module"
    guard.write_text('''Module M { Theory T { Terms { A . |- : X; Box . x:X |- : X; }
        Equations { Unbox . x:X | x ~> x |- "Box"(x) = x; } } }''')
    ask(cmd, guard, "(equal (Box A) A)", "refuted")
    for query, answer in [
        ("(equal (Ready A) (Selected A))", "established"),
        ("(equal (Ready B) (Selected B))", "refuted"),
        ("(holds (Ready A) (dia (rule Fire) (is Accepted)))", "established"),
        ("(holds (Ready B) (dia (rule Fire) (is Accepted)))", "refuted"),
        ("(equal (Left (lam x (Tagged x))) (Right (lam y (Tagged y))))", "established"),
        ("(equal (Left (lam x x)) (Right (lam y y)))", "refuted"),
        ("(equal (Ask A) (Reply A))", "suspended"),
        ("(holds (Ready A) (built Selected (is A)))", "established"),
        ("(holds (Ready A) (everyBuilt Selected (is B)))", "refuted")]:
        ask(cmd, GUARDS, query, answer, "work=12000")
    ask(cmd, ALIAS, "(countOf 2 t Term top)", "established")
    ask(cmd, ALIAS, "(countOf 3 t Term top)", "refuted")
    file = directory / "Presentation.module"
    file.write_text('''Module Models {
      Theory Tests {
        Types { T; K; } Terms { T ::= "A" | "B"; K ::= "Start" | "End"; F . x:T |- : K; }
        Equations {
          Left: (F A) = (F B);
          Right: (F B) = End;
        }
        Rewrites { Choose: Start ~> (F A); Same: Start ~> End; }
      } theory Tests
    }''')
    for query, answer in [
        ("(holds Start (atLeast 2 top))", "refuted"),
        ("(holds Start (and (dia (rule Choose) (is End)) (dia (rule Same) (is (F A)))))", "established"),
        ("(implies K (is End) (built F (is A)))", "established"),
        ("(countOf 3 x K top)", "refuted"),
        ("(countOf 2 x K top)", "established"),
        ("(holds End (everyBuilt F (is A)))", "refuted"),
        ("(equal (F A) End)", "established")]:
        ask(cmd, file, query, answer)
    q = "(equal (F A) End)"
    ask(cmd, file, q, "suspended", "work=1")
    evidence = run(cmd, "--ask", file, q)
    changed = evidence.replace(r'\"Left\"', r'\"Missing\"')
    assert evidence != changed and run(cmd, "--replay", file, q, "-", data=changed, ok=False)
    print("Scoped and conditional conversion, overlapping equations, covered classes and changed proofs passed")


def coupled(cmd):
    """Compare the proof rules to iteration on every monotone binary gate."""
    gates = {"bot": lambda x,y: 0, "top": lambda x,y: 1, "X": lambda x,y: x, "Y": lambda x,y: y,
             "(and X Y)": lambda x,y: x and y, "(or X Y)": lambda x,y: x or y}
    for fix, a, b in product(("mu", "nu"), gates, gates):
        x = y = int(fix == "nu")
        for _ in range(3):
            x, y = gates[a](x,y), gates[b](x,y)
        q = f"(holds Red (value (None Some All) ({fix} (X {a}) (Y {b}))))"
        result = ask(cmd, ASSIGN, q, "established" if x >= y else "refuted")
        if x >= y:
            assert result["value_index"] == x+y
            assert result["value"] == ("None", "Some", "All")[x+y]
        else:
            assert "value" not in result
    q = "(holds Red (value (A B C D E) (mu (X Y) (Y Z) (Z top) (W bot))))"
    assert ask(cmd, ASSIGN, q, "established")["value"] == "D"
    evidence = run(cmd, "--ask", ASSIGN, q)
    altered = evidence.replace('"value":"D"', '"value":"E"')
    assert evidence != altered and run(cmd, "--replay", ASSIGN, q, "-", data=altered, ok=False)
    for bad in ("(value (a a) top)", "(value (a b c) top)",
                "(holds Red (value (a b c) (mu (X (not Y)) (Y top))))",
                "(holds Red (value (a b c) (nu (X top) (X bot))))"):
        run(cmd, "--ask", ASSIGN, bad, ok=False)
    print("All 72 binary monotone systems agree with lattice iteration, including incoherent cut pairs")


def finite_orders(cmd):
    # M3 is not distributive. Its three atoms are incomparable. In
    # particular {Bottom,Red,Blue} is a lower set without a greatest
    # member and cannot denote the value of an observation.
    atoms = ["Red", "Green", "Blue"]
    levels = ["Bottom", *atoms, "Top"]
    edges = " ".join(f"(Bottom {a}) ({a} Top)" for a in atoms)
    ideals = {frozenset(["Bottom"]): "Bottom", frozenset(levels): "Top"}
    for a in atoms:
        ideals[frozenset(["Bottom", a])] = a
    for names in [levels, ["Blue", "Red", "Top", "Green", "Bottom"]]:
        order = f"(order ({' '.join(names)}) {edges} (Top Top) (Bottom Top))"
        for bits in product([False, True], repeat=5):
            high = frozenset(x for x, bit in zip(names, bits) if bit)
            cuts = " ".join("top" if bit else "bot" for bit in bits)
            q = f"(holds Red (value {order} {cuts}))"
            answer = ask(cmd, ASSIGN, q, "established" if high in ideals else "refuted")
            assert answer.get("value") == ideals.get(high)
            if high in ideals:
                assert answer["value_index"] == names.index(ideals[high])
    order = f"(order (Bottom Red Green Blue Top) {edges})"
    for fix, expected in [("mu", "Bottom"), ("nu", "Top")]:
        q = f"(holds Red (value {order} ({fix} (K top) (R G) (G R) (B G) (T B))))"
        assert ask(cmd, ASSIGN, q, "established")["value"] == expected
    incomparable = "(order (One Two))"
    assert ask(cmd, ASSIGN, f"(holds Red (value {incomparable} bot top))", "established")["value"] == "Two"
    ask(cmd, ASSIGN, f"(holds Red (value {incomparable} bot bot))", "refuted")
    ask(cmd, ASSIGN, f"(holds Red (value {incomparable} top (dia top)))", "suspended", rounds=0)
    for order in ["(order (A A))", "(order (A B) (A C))", "(order (A B) (A B) (B A))",
                  "(order (A B) (B))"]:
        run(cmd, "--ask", ASSIGN, f"(holds Red (value {order} bot top))", ok=False)
    print("All 64 cut assignments on two presentations of M3 and both coupled fixed points passed")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    cmd = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    coupled(cmd)
    finite_orders(cmd)
    with TemporaryDirectory(dir="runtime") as directory:
        lexemes(cmd, Path(directory))
        sorted_questions(cmd, Path(directory))
        laws(cmd, Path(directory))
        equations(cmd, Path(directory))


if __name__ == "__main__":
    main()
