#!/usr/bin/env python3
"""Exercise literal carriers at authored stages, in proofs and across maps."""

import argparse
import json
import os
import shutil
import subprocess
from pathlib import Path

from check_authored_judgments import compile_theory
from check_contextual_gslt import run
from guest_derivations import execute


def decimal_locales(binary, work, program):
    """The program's decimal syntax is independent of the process locale."""
    locales = ["C"]
    if shutil.which("locale"):
        available = subprocess.run(["locale", "-a"], capture_output=True, text=True)
        for name in available.stdout.splitlines():
            env = dict(os.environ, LC_ALL=name)
            point = subprocess.run(["locale", "decimal_point"], capture_output=True, text=True, env=env)
            if point.returncode == 0 and point.stdout.strip() == ",":
                locales.append(name)
                break
    file = work / "decimal.metta"
    claim = '(derive (same ("Real" 0.1) ("Real" 1.0e-1)))'
    source = json.dumps(program + "\n" + claim + "\n")
    file.write_text('!(import! &self tcalc)\n' + f'!(tcalc:outcomes {source} "budget=5000")\n')
    results = []
    for name in locales:
        env = dict(os.environ, LC_NUMERIC=name)
        env.pop("LC_ALL", None)
        response = subprocess.run([binary, "--lang", "petta", file], capture_output=True,
                                  env=env, text=True, check=True).stdout
        assert "(queried same answered)" in response, (name, response)
        results.append(response)
    assert results[0] == results[-1], results


def table_checks(binary):
    def examine(declarations):
        question = f'(step one)\n(object-signature {declarations})\n(prove "T" "a" = "a")\n'
        return subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"],
                              input=question, capture_output=True, text=True)

    result = examine('(Token "T" (dfa 0 (0 (97 98 1)) (1)))')
    assert result.returncode == 0 and "(proof proved " in result.stdout, result
    for table in ('(dfa 1 (0))', '(dfa 0 (2))', '(dfa 0 (0 (97 98 2)) (1))',
                  '(dfa 0 (0 (97 96 1)) (1))', '(dfa 0 (0 (97 101 1) (101 104 1)) (1))',
                  '(dfa 0 (0 (97 1114112 1)) (1))', '(dfa 0 (0 (97 98)) (1))'):
        result = examine(f'(Token "T" {table})')
        assert result.returncode == 2 and "invalid token automaton" in result.stderr, result
    result = examine('(String "T") (Integer "T")')
    assert result.returncode == 2 and "single literal carrier" in result.stderr, result


def literal_checks(binary, work):
    work.mkdir(parents=True, exist_ok=True)
    source = work / "LiteralValues.module"
    source.write_text("""Module LiteralValues {
  Theory Data() {
    Types { Text = String; Alias = String; Count = Int; Truth = Bool; Item; }
    Terms {
      Tag . |- "tag" : Text;
      Name . v:Text |- "name" v : Item;
      Number . n:Count |- "number" n : Item;
      Unit . |- "unit" : Item;
      Other . |- "other" : Item;
      Real . y:Double |- "real" y : Item;
      Args . f:Truth |- "args" f : Item;
      Bind . ^x.p:[Text -> Item] |- "bind" p : Item;
    }
    Judgments { same(Item,Item); apart(Item,Item); ok(Item); }
    Inferences {
      Same . x:Item |- same(x,x);
      Apart . x:Item, y:Item | [Item] x /= y |- apart(x,y);
      Hidden . x:Text, z:Count, v:Truth |- ok((Unit));
    }
    Rewrites {
      Keep . a:Text |- (Name a) ~> (Unit);
      Need . a:Alias |- (Unit) ~> (Other);
    }
  }
  Theory Plain() { Types { A; } }
  Theory Strings() { Types { A = String; } }
  Theory Renamed() { Types { B = String; } }
  Theory Counts() { Types { A = Int; } }
  Theory More() { Strings() Terms { Extra . |- "extra" : A; } }
  Theory Left(base:Strings) { base Terms { Wrap . x:A |- "wrap" x : A; } }
  Theory Right(base:Strings) { base Terms { Other . |- "other" : A; } }
  Theory Both(base:Strings) { (Left(base) \\/ Right(base)) }
  Theory Joined() { Both(Strings()) }
  Theory Unrelated() { (Strings() \\/ Counts()) }
  Theory Family() {
    Types { X = String; ListP(A); }
    Terms { Atom . x:X |- "atom" x : ListP(X); }
  }
  Theory Tokens() {
    Types { T; }
    Terms {
      token Name letter (letter | digit | '_')* ;
      token Pair 'x' 'y' ('0' | '2') ;
      token Longer 'x' 'y' ('0' | '2') (('r' 's')+)? ;
      A . |- "go" : T;
      B . |- "stop" : T;
      N . x:Name |- "name" x : T;
      I . x:Ident |- "ident" x : T;
      C . x:Char |- "char" x : T;
      P . x:Pair |- "pair" x : T;
      Q . x:Longer |- "long" x : T;
    }
    Judgments { third(T); same(T,T); }
    Inferences {
      Third . x:Longer, y:Longer, z:Longer | [Longer] x /= y, [Longer] x /= z, [Longer] y /= z |- third((A));
      Same . x:T |- same(x,x);
    }
    Rewrites { Start . z:Pair |- (A) ~> (B); }
  }
  Theory Small() { Terms { token T digit+ ; } }
  Theory Large() { Terms { token T (letter|digit)+ ; } }
  Theory Larger() { Terms { token U (digit|letter)+ ; } }
  Theory TwoTests() { (Small() \\/ Large()) }
  Theory Change() { Plain() Terms { token A digit+ ; } }
  theory Data()
}
""")
    lib = Path(__file__).resolve().parents[2] / "lib/tcalc_gslt_theory_maps.metta"
    module = json.dumps(str(source))
    code, family = work / "data.tcalc", work / "family.tcalc"
    driver = work / "values.metta"
    rows = [
        f'!(import! &self {json.dumps(str(lib))})',
        compile_theory(source, "Data", code), compile_theory(source, "Family", family),
        f'(= (stage-of $s) ({module} $s))',
        '(= (test $mode $a $b $types) (case (gslt:check-transform-map-in $mode (stage-of $a) (stage-of $b) LNil '
        '(interpret $types (operators) (judgments)) "budget=6000") '
        '(((TheoryMapWitnesses $_ $_ $_ $_) (approved)) ($bad $bad))))',
    ]
    joined = work / "joined.tcalc"
    rows.extend([compile_theory(source, "Joined", joined),
                 f'!(gslt:compile-transform {module} "Unrelated" LNil)'])
    for mode in ("steps", "paths"):
        rows.extend([f'!(test {mode} "Plain" "Strings" (sorts))',
                     f'!(test {mode} "Strings" "Renamed" (sorts ("A" "B")))',
                     f'!(test {mode} "Strings" "More" (sorts))',
                     f'!(test {mode} "Strings" "Plain" (sorts))',
                     f'!(test {mode} "Strings" "Counts" (sorts))'])
    driver.write_text("\n".join(rows) + "\n")
    lines = run(binary, driver).splitlines()
    assert lines[3] == '(compiled "Joined" 0 0)', lines
    assert lines[4].startswith('(gslt:refused "a join of declarations that collide" (collision (lbl sort "A")'), lines
    both = joined.read_text()
    assert both.count('(object-signature') == 1 and '(object-signature (String "A"))' in both
    for value in ('"Other"', '("Other")'):
        wrapped = f'("Wrap" {value})'
        result = execute(binary, both, f'(prove "A" {wrapped} = {wrapped})', 30000)
        assert result[-1].startswith("(proof proved "), result
    outcomes = ['(approved)'] * 3 + [
        '(gslt:refused "the target sort does not carry the source values" ("A" String "A"))'
    ] * 2
    assert lines[:3] == ['true', '(compiled "Data" 5 0)', '(compiled "Family" 0 0)'], lines
    assert lines[5:] == outcomes * 2, lines
    assert '(object-signature (String "X"))' in family.read_text()

    program = code.read_text()
    decimal_locales(binary, work, program)

    def judgment(claim, expected="answered", source=program):
        result = execute(binary, source, f"(derive ({claim}))", 30000)
        assert result[-1] == f"(queried {claim.split()[0]} {expected})", (claim, result)
        if expected != "answered":
            return
        [tree] = [row for row in result if row.startswith("(derivation ")]
        checked = execute(binary, source, f"(read-judgment {tree} (conclusion ({claim})))", 30000)
        assert checked[0].startswith("(judgment-proof checked "), (tree, checked)
        return tree

    def prove(claim, source=program):
        result = execute(binary, source, f"(prove {claim})", 30000)
        assert result[-1].startswith("(proof proved "), (claim, result)
        [witness] = [row for row in result if row.startswith("(witness")]
        checked = execute(binary, source, f"(prove {claim} {witness})", 30000)
        assert checked[-1].startswith("(proof checked "), (witness, checked)
        return witness

    # Identical spelling, three distinct terms of the same sort.
    operands = ['"Tag"', '("Tag")', '((Free "Text") "Tag")']
    for left in operands:
        for right in operands:
            args = f'("Name" {left}) ("Name" {right})'
            judgment("same " + args, "answered" if left == right else "refused")
            judgment("apart " + args, "refused" if left == right else "answered")
    for term in ('("Name" a)', '("Name" 5)', '("Name" ("Unknown"))',
                 '("Number" "5")', '("Number" (5))', '("Number" 5.0)', '("Args" 1)'):
        judgment(f"same {term} {term}", "refused")
    partial = "\n".join(line for line in program.splitlines() if not line.startswith("(object-signature"))
    judgment('same ("Name" ("Unknown")) ("Name" ("Unknown"))', "undecided", partial)
    for left, right in (("05", "5"), ("-0", "0"), ("0" + "9" * 50, "9" * 50)):
        judgment(f'same ("Number" {left}) ("Number" {right})')
    judgment('apart ("Name" "é") ("Name" "é")')
    judgment('same ("Args" true) ("Args" true)')
    judgment('apart ("Args" true) ("Args" false)')
    for left, right in (("1.50", "1.5"), ("0.10", "1e-1"), ("1.0", "10.0e-1"),
                        ("5e-324", "4.9406564584124654e-324")):
        judgment(f'same ("Real" {left}) ("Real" {right})')
        prove(f'"Item" ("Real" {left}) = ("Real" {right})')
    judgment('apart ("Real" -0.0) ("Real" 0.0)')
    judgment('apart ("Real" 1.0) ("Real" 1.0000000000000002)')
    prove('"Item" ("Name" "a") ~> ("Unit")')
    prove('"Item" ("Bind" (x. ("Name" x))) = ("Bind" (y. ("Name" y)))')
    result = execute(binary, program,
                     '(prove "Item" ("Bind" (x. ("Name" "x"))) = ("Bind" (x. ("Name" x))))', 30000)
    assert result[-1].startswith("(proof refused "), result

    # The expected type reaches the operand of the substitution even
    # when a bare text belongs to more than one declared sort.
    prove('"Item" ("Name" (@apply (z. z) "a")) ~> ("Unit")')
    for head, scalar in (("Real", "1.5"), ("Args", "true")):
        term = f'("{head}" {scalar})'
        bad = f'("{head}" ({scalar}))'
        tree = judgment(f"same {term} {term}")
        judgment(f"same {bad} {bad}", "refused")
        forged = tree.replace(term, bad)
        assert forged != tree
        result = execute(binary, program, f'(read-judgment {forged})', 30000)
        assert result == ["(judgment-proof invalid)"], result

    # No premise supplies these values and no declared operation produces
    # a Count or Truth. The supply must produce actual inhabitants.
    tree = judgment('ok ("Unit")')
    assert '("z" 0)' in tree and '("v" false)' in tree, tree
    witness = prove('"Item" ("Unit") ~> ("Other")')
    assert '(inhabitant "")' in witness, witness
    forged = witness.replace('(inhabitant "")', '(inhabitant ("Tag"))')
    result = execute(binary, program, f'(prove "Item" ("Unit") ~> ("Other") {forged})', 30000)
    assert result[-1].startswith("(proof invalid-witness "), result

    # The first token map is a proper inclusion. The reverse map
    # supplies a distinguishing character. The last map renames a sort
    # and permutes a union without changing its language.
    words = work / "words.tcalc"
    driver.write_text("\n".join([rows[0], *rows[3:5], compile_theory(source, "Tokens", words),
        f'!(gslt:compile-transform {module} "TwoTests" LNil)',
        f'!(gslt:compile-transform {module} "Change" LNil)',
        '!(test steps "Small" "Large" (sorts))',
        '!(test steps "Large" "Small" (sorts))',
        '!(test steps "Small" "Strings" (sorts ("T" "A")))',
        '!(test paths "Large" "Larger" (sorts ("T" "U")))',
    ]) + "\n")
    answers = run(binary, driver).splitlines()
    assert answers[:2] == ["true", '(compiled "Tokens" 3 0)'], answers
    assert answers[2:4] == ['(gslt:refused "conflicting token declarations" "T")',
                            '(gslt:refused "conflicting literal carriers" "A")'], answers
    assert answers[4:] == ['(approved)',
        '(gslt:refused "the target sort does not carry the source values" ("T" (counterexample 65) "T"))',
        '(approved)', '(approved)'], answers

    tokens = words.read_text()
    for head, yes, no in (
        ("N", ["ab_1", "é"], ["1ab", "", "a b"]),
        ("I", ["a_b", "z'"], ["1abc", "_abc"]),
        ("C", ["a", "😀"], ["", "ab"]),
        ("P", ["xy0", "xy2"], ["xy1", "xy0rs"]),
        ("Q", ["xy0", "xy2rsrs"], ["xy", "xy2rsr"]),
    ):
        for value in yes + no:
            term = f'("{head}" "{value}")'
            judgment(f"same {term} {term}", "answered" if value in yes else "refused", tokens)
    proof = judgment('third ("A")', source=tokens)
    assert all(f'"{s}"' in proof for s in ("xy0", "xy2", "xy0rs")), proof
    # A token machine advances a whole state row or emits a whole word.
    # An allowance too small for that operation is exhausted, even if a
    # few units remained before it. It cannot settle the proposition.
    for budget in (16, 32, 64, 128, 256):
        result = execute(binary, tokens, '(prove "T" ("A") ~> ("B"))', budget)
        if result[-1].startswith("(proof proved "):
            break
        assert result == [f"(proof unfinished (work {budget}))"], result
    record = prove('"T" ("A") ~> ("B")', tokens)
    assert '(inhabitant "xy0")' in record, record
    forged = record.replace('"xy0"', '"xy1"')
    result = execute(binary, tokens, f'(prove "T" ("A") ~> ("B") {forged})', 30000)
    assert result[-1].startswith("(proof invalid-witness "), result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    table_checks(args.binary.resolve())
    literal_checks(args.binary.resolve(), args.work.resolve())
    print("Checked literal values, constructors, free names, generated witnesses and theory maps.")
