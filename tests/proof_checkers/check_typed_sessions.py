#!/usr/bin/env python3
"""Replay typed articles through the generated Transform programs in live sessions."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tcalc"))
from transform_program import ROOT, trees


def run(binary, file, questions, *, budget=400000, again=0):
    code = f'''!(import! &self tcalc)
!(import! &self fs)
!(bind! &session (new-state none))
(= (s) (get-state &session))
!(let* (($text (fs:read-text {json.dumps(str(file))}))
        ($layout (fs:read-text {json.dumps(str(file) + ".signature")}))
        ($opened (tcalc:open (typed $text $layout) "budget={budget},again={again}")))
   (change-state! &session $opened))
'''
    for request, _ in questions:
        code += f"!(tcalc:{request})\n"
    proc = subprocess.run([binary, "--lang", "petta", "--profile", "extended", "-e", code],
                          cwd=ROOT, timeout=30, text=True, capture_output=True)
    assert not proc.returncode and not proc.stderr, proc
    output = trees(proc.stdout)
    assert output[:4] == ["true"] * 4, output[:4]
    assert len(output) == len(questions) + 4, output
    for (request, wanted), result in zip(questions, output[4:]):
        assert result == trees(wanted)[0], (request, wanted, result)
    return len(questions)


def hol(binary, file):
    # Proof references are ordinals of the signature, independent of the
    # order of the search and service transforms in the receiving program.
    signature = trees(file.with_suffix(".tcalc.signature").read_text())
    ids = {c[1]: i for i, c in enumerate(c for c in signature if c[0] == "clause")}
    typ, p, q = '("Bool")', '("P")', '("Q")'
    constants = [(f'extend (s) (telescope "{x}" (result {typ})) ()', f'(extended "{x}")') for x in "PQ"]

    def eq(a, b, rule, *, sort=typ, scope=0):
        return f'(inference (sequent 1 (arguments {sort} {a} {b}) {scope}) {rule})'

    def lemma(label, steps, result="checked"):
        return f'lemma (s) {label} (derivation {steps})', f'(lemma {label} {result})'

    refl = eq(p, p, ids["REFL"])
    identity = f'("Abs" {typ} {typ} (x. x))'
    applied = f'("Comb" {typ} {typ} {identity} {p})'
    lifted = (f'(contexts (context 0 (binding @0 {typ}))) ' +
              eq("@0", "@0", ids["REFL"], scope=1) + ' ' +
              eq(identity, identity, f'{ids["ABS"]} (fresh 0 1) (parents 1)', sort=f'("Fun" {typ} {typ})'))
    local = (f'(contexts (context 0 (hypothesis 0 0 (arguments {p})))) '
             f'(assumption (sequent 0 (arguments {p}) 1) 1) ')
    discharge = local + eq(p, p, f'{ids["DEDUCT_ANTISYM_RULE"]} (parents 1 1)')
    asks = constants + [
        lemma("R", refl),
        ("line (s) R", f'(line R (sequent (context) (equal {typ} {p} {p})))'),
        lemma("Bad", eq(p, q, ids["REFL"]), "invalid"),
        # Failed submissions reserve no name and publish no theorem.
        lemma("Bad", eq(p, p, "(line R)")),
        lemma("Changed", eq(q, q, "(line R)"), "invalid"),
        lemma("Reuse", refl + ' ' + eq(p, p, f'{ids["TRANS"]} (parents 1 1)')),
        lemma("Mixed", refl + ' ' + eq(q, p, f'{ids["TRANS"]} (parents 1 1)'), "invalid"),
        lemma("Lift", lifted),
        lemma("WrongScope", lifted.replace("fresh 0", "fresh 1"), "invalid"),
        lemma("Unbound", eq("@0", "@0", ids["REFL"]), "invalid"),
        lemma("Discharge", discharge),
        lemma("Escapes", discharge.replace(f"(arguments {p})", f"(arguments {q})", 1), "invalid"),
        lemma("Beta", eq(applied, p, ids["BETA"])),
        lemma("WrongBeta", eq(applied, q, ids["BETA"]), "invalid"),
        (f'prove (s) (equal {typ} {p} {p}) (derivation {refl})', "(proof checked)"),
        (f'prove (s) (equal {typ} {p} {q}) (derivation {refl})', "(proof invalid)"),
    ]
    tested = run(binary, file, asks)
    tested += run(binary, file, constants + [lemma("Wait", refl, "incomplete")], budget=1)
    # Alter the executable checker alone. The interface must carry no rule
    # that could establish the old answer independently of this program.
    with tempfile.TemporaryDirectory(dir=file.parent) as folder:
        altered = Path(folder) / file.name
        text = file.read_text()
        assert '"proof:REFL"' in text
        altered.write_text(text.replace('"proof:REFL"', '"proof:Other"'))
        altered.with_suffix(".tcalc.signature").write_bytes(file.with_suffix(".tcalc.signature").read_bytes())
        tested += run(binary, altered, constants + [lemma("ChangedRule", refl, "invalid")])
    return tested


def dependent(binary, file):
    return run(binary, file, [
        ('terms (s) t 1 ("Type" (app "@tuple" 1) "Sort" (app "@tuple" 3 2))', '(terms t 5)'),
        ('ask (s) t (sorted (of t 4))', '(asked answered (terms t 5 "Kind" (app "@tuple" 5)) (4 6))'),
        ('extend (s) (result-sort "first.A" "Expr") '
         '((declared ("first.A") ("Sort" ("Type"))) (injective ("first.A")))', '(extended "first.A")'),
        ('ask (s) t (declared ("first.A"))', '(asked answered (terms t 7) (4))'),
        ('ask (s) t (sorted ("first.A"))', '(asked answered (terms t 7 "first.A" (app "@tuple" 7)) (8 2))'),
        ('ask (s) t (injective ("first.A"))', '(asked answered (terms t 9))'),
        ('line (s) (said "first.A" 1)', '(line (said "first.A" 1) (sequent (context) '
                                       '(declared ("first.A") ("Sort" ("Type")))))'),
    ])


def negatives(binary, directory):
    # A strategy which discards alternatives cannot justify a negative on
    # its own. Only confirmation can establish empty or a different answer.
    signature = ('(confirmation) (native-binder lam) (object-signature) '
                 '(result-sort "None" "T") (result-sort "Lost" "T") (result-sort "Wait" "T") '
                 '(result-sort "Mixed" "T") (result-sort "Loop" "T") '
                 '(ports ask (in 0) (out) (sorts "T"))')
    program = ('(step one) (native-binder lam) '
               '(transform "skip" (take (goal $p $k)) (make (failed))) '
               '(transform "empty-case" (take (confirm (ask ("None")) $k)) (make (empty))) '
               '(transform "recover" (take (confirm (ask ("Lost")) $k)) (make (* $k))) '
               '(transform "one-empty" (take (confirm (ask ("Mixed")) $k)) (make (empty))) '
               '(transform "unresolved" (take (confirm (ask ("Mixed")) $k)) (make (deferred))) '
               '(transform "none-yet" (take (confirm (ask ("Loop")) $k)) (make (empty))) '
               '(transform "cycle" (take (confirm (ask ("Loop")) $k)) (make (confirm (ask ("Loop")) $k)))')
    with tempfile.TemporaryDirectory(dir=directory) as folder:
        path = Path(folder) / "confirm.tcalc"
        path.write_text(program)
        path.with_suffix(".tcalc.signature").write_text(signature)
        queries = [('ask (s) t (ask ("None"))', '(asked empty (terms t 1))'),
                   ('ask (s) t (ask ("Lost"))', '(asked answered (terms t 1))'),
                   ('ask (s) t (ask ("Wait"))', '(asked undecided (terms t 1))'),
                   ('ask (s) t (ask ("Mixed"))', '(asked undecided (terms t 1))'),
                   ('ask (s) t (ask ("Loop"))', '(asked undecided (terms t 1))')]
        total = run(binary, path, queries, again=1000)
        for limit in (0, 1):
            total += run(binary, path, [(q, '(asked undecided (terms t 1))') for q, _ in queries], again=limit)
        total += run(binary, path, [(queries[1][0], '(asked incomplete (terms t 1))')], budget=1, again=10)
        return total


def quoted_judgment(binary, directory):
    # The source judgment "absent" is a quoted head in the program.
    # Use it as a conclusion, a premise, a stored line and a local assumption.
    with tempfile.TemporaryDirectory(dir=directory) as work:
        source = Path(work) / "Example.module"
        program = source.with_suffix(".tcalc")
        source.write_text("""Module Example {
  Theory Demo {
    Types { Item; }
    Terms { Item ::= "A" | "B"; }
    Judgments { absent(Item); consequence(Item); local(Item); }
    Inferences {
      Here . |- absent((A));
      Next . x:Item | absent(x) |- consequence(x);
      Local . x:Item | with absent(x) in { absent((B)) } |- local(x);
    }
  }
  theory Demo
}
""")
        subprocess.run([binary, "--no-results", "--lang", "petta", "tools/compile_module.metta",
                        "--signature", program.with_suffix(".tcalc.signature"), program, source, "Demo"],
                       cwd=ROOT, check=True)
        leaf = '(inference (sequent 0 (arguments ("A")) 0) 0)'
        step = '(inference (sequent 1 (arguments ("A")) 0) 1 (parents 1))'
        stored = '(inference (sequent 0 (arguments ("A")) 0) (line fact))'
        local = ('(contexts (context 0 (given ("absent" ("B"))))) '
                 '(assumption (sequent 0 (arguments ("B")) 1) 1) '
                 '(inference (sequent 2 (arguments ("B")) 0) 2 (parents 1))')
        return run(binary, program, [
            (f'lemma (s) fact (derivation {leaf})', '(lemma fact checked)'),
            (f'prove (s) (consequence ("A")) (derivation {leaf} {step})', '(proof checked)'),
            (f'prove (s) ("absent" ("A")) (derivation {stored})', '(proof checked)'),
            (f'prove (s) ("absent" ("B")) (derivation {stored})', '(proof invalid)'),
            (f'prove (s) (local ("B")) (derivation {local})', '(proof checked)'),
            (f'prove (s) (local ("A")) (derivation {local})', '(proof invalid)'),
        ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    binary, directory = args.binary.resolve(), args.directory.resolve()
    count = hol(binary, directory / "hol_light.tcalc") + dependent(binary, directory / "dedukti.tcalc")
    count += negatives(binary, directory)
    count += quoted_judgment(binary, directory)
    print(f"{count} typed Transform session observations passed")


if __name__ == "__main__":
    main()
