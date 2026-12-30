"""One source and two proof profiles across three independent CeTTa sessions."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_theories import ROOT
from gslt2parse_schema_v1 import Symbol, parse_sexprs, render


EXAMPLE = ROOT / "examples/relay/observations/across_dialects.metta"
MODES = ("relay", "he", "petta")
TYPE = "(Pi (Sort 0) (Pi (idx 0) (Id (idx 1) (idx 0) (idx 0))))"
TERM = "(Lam (Sort 0) (Lam (idx 0) (Refl (idx 0))))"
EXPLICIT = f"(Ann {TYPE} (Lam (Lam (Refl (idx 0)))))"
SHORT = '(Pending (Scope has 0 "Proof" search))'


def run(binary, lang, program, *, extended=True, cwd=ROOT, inputs=()):
    command = [binary, "--quiet", "--lang", lang]
    if extended and lang != "relay":
        command.extend(["--profile", "extended"])
    args = [program] if isinstance(program, Path) else ["-e", program]
    process = subprocess.run(command + args + list(inputs), cwd=cwd,
                             text=True, capture_output=True, timeout=100)
    if process.returncode or process.stderr:
        raise AssertionError((lang, process.returncode, process.stderr[:500]))
    rows = process.stdout.splitlines()
    if lang == "petta":
        # Each PeTTa import has its own success occurrence.
        count = (program.read_text() if isinstance(program, Path) else program).count("!(import!")
        expect(lang, rows[:count], ["true"] * count)
        return rows[count:]
    if any(not (s.startswith("[") and s.endswith("]")) for s in rows):
        raise AssertionError((lang, rows))
    return [s[1:-1] for s in rows]


def expect(label, got, wanted):
    if got != wanted:
        raise AssertionError((label, got, wanted))


def send(binary, lang):
    rows = run(binary, lang, """!(import! &self (library article))
!(import! &self (library checker))
!(article:derive Dependent (fn A (Sort 0) (fn x A (Refl x))) 3 60000)
!(article:derive ExplicitPaths
    (Ann (Pi A (Sort 0) (Pi x A (Id A x x))) (fn A (fn x (Refl x)))) 3 100000)
!(article:certify Dependent (has zero Bool) 5000)
!(article:derive Dependent zero 0 5000)
!(article:derive Dependent (unknown-input 21) 3 5000)
!(let $t zero (article:derive Dependent $t 3 5000))
!(let (Certified $page (has $p $t $ty))
      (article:derive Dependent (App (fn x Nat (succ x)) zero) 3 60000)
   (Has $t $ty))
!(let (Certified $page (has $p $t $ty))
      (article:receive Dependent (Certify (has (App (fn x Nat (succ x)) zero) Nat) 60000))
   (let $result (checker:receive $page (For (has $p (App (fn y Nat (succ y)) zero) $ty) 250000))
      (Claim $t $result)))""")
    expect(lang, rows[2:], ["(NotDerived Dependent)", "(Pending expansion)",
                           "(Residual unknown (type:elaborate (unknown-input 21)))",
                           "(Certified DependentProofs (has (proof:AtHome (proof:Initial Here)) zero Nat))",
                           "(Has (App (Lam Nat (succ (idx 0))) zero) Nat)",
                           "(Claim (App (Lam Nat (succ (idx 0))) zero) (Checked DependentProofs))"])
    proofs = []
    for row, name, term in zip(rows[:2], ("DependentProofs", "ExplicitPathsProofs"),
                               (TERM, EXPLICIT), strict=True):
        [(status, page, (has, proof, body, ty))] = parse_sexprs(row)
        expect(lang, (status, page, has, render(body), render(ty)),
               (Symbol("Certified"), Symbol(name), Symbol("has"), term, TYPE))
        proofs.append(render(proof))
    return proofs


def receive(binary, lang, proofs):
    # The only data from the author are the two proof atoms.
    p, q = proofs
    rows = run(binary, lang, f"""!(import! &self (library checker))
!(checker:infer DependentProofs (has {p}) 250000)
!(checker:check DependentProofs
    (has {p} (fn B (Sort 0) (fn y B (Refl y))) (Pi B (Sort 0) (Pi y B (Id B y y)))) 250000)
!(checker:check DependentProofs
    (has {p} (fn A (Sort 0) (fn x A (Refl A))) {TYPE}) 250000)
!(checker:check DependentProofs
    (has {p} (fn A (Sort 0) (fn x Nat (Refl x))) (Pi A (Sort 0) (Pi x Nat (Id Nat x x)))) 250000)
!(checker:infer ExplicitPathsProofs (has {q}) 250000)
!(checker:check ExplicitPathsProofs (has {q} {EXPLICIT} {TYPE}) 250000)
!(checker:check ExplicitPathsProofs (has {q} {EXPLICIT} Nat) 250000)
!(checker:infer ExplicitPathsProofs (has {q}) 10)
!(checker:infer DependentProofs (has {p}) 0)
!(checker:infer DependentProofs (has (proof:AtHome)) 5000)
!(checker:infer UnknownProofs (has {p}) 250000)
!(+ 40 2)""")
    expect(lang, rows, [f"(Inferred DependentProofs (has {p} {TERM} {TYPE}))",
                        "(Checked DependentProofs)", "(NotDerived DependentProofs)",
                        "(NotDerived DependentProofs)",
                        f"(Inferred ExplicitPathsProofs (has {q} {EXPLICIT} {TYPE}))",
                        "(Checked ExplicitPathsProofs)", "(NotDerived ExplicitPathsProofs)",
                        SHORT, "(Pending budget)", '(Rejected (Scope has 0 "Proof"))',
                        "(Outside theory)", "42"])


def isolation(binary, lang):
    request = "(For (has (proof:AtHome (proof:Initial Here)) zero Nat) 5000)"
    direct = f"(__cetta_lib_receive checker DependentProofs {request})"
    expect(lang, run(binary, lang, "!" + direct, extended=False), [direct])
    rows = run(binary, lang, f"""!(import! &self (library checker))
(= (proof:AtHome $x) forged)
(= (has $x) forged)
(= (For $x $y) forged)
(= (Checked $page) forged)
!(checker:receive DependentProofs (Search {request}))
!(checker:receive DependentProofs {request})
!(checker:infer DependentProofs (has $x) 5000)
!(__cetta_lib_receive lists DependentProofs {request})
!(checker:receive DependentProofs (add-atom &self (mark 50)))
!(match &self (mark $x) $x)
!(has 42)
!(+ 40 2)""")
    # A live reader stays in Relay. A subsequent closed request still works.
    # HE resolves &self to a space handle. PeTTa leaves the symbol in the message.
    expect(lang, rows, ["(Outside response)", "(Checked DependentProofs)", "(Outside data)", "(Outside receiver)",
                        "(Outside data)" if lang == "he" else "(Outside request)", "forged", "42"])


def association(binary):
    example = ROOT / "examples/relay/observations/let_association.metta"
    events = [f"(seen ({side} {colour}))" for colour in ("red", "red", "blue")
              for side in ("left", "right")]
    for lang in MODES:
        # These alternatives are scheduled in the opposite order in Relay.
        # Compare ordered sequences within a dialect, including duplicates.
        order = list(reversed(events)) if lang == "relay" else events
        rows = order if lang == "petta" else [", ".join(order)]
        expect(lang, run(binary, lang, example),
               rows * 2 + ["(Association Checked (Refused conclusion))"])
        # A caller that ignores the binding still observes how many times
        # its body is reached, including zero.
        unused = run(binary, lang, """(choice red)
(choice blue)
!(let $unused (match &self (choice $value) $value) twice)
!(let $unused (match &self (missing $value) $value) never)
!(let $unused one once-only)""")
        expect(lang, unused, (["twice", "twice"] if lang == "petta" else ["twice, twice"])
               + ["once-only"])

    left = '(LetValue (LetValue (Source "items") (fn x (ApplyValue "expand" x))) (fn y (ApplyValue "tag" y)))'
    right = '(LetValue (Source "items") (fn a (LetValue (ApplyValue "expand" a) (fn b (ApplyValue "tag" b)))))'
    other = right.replace('"tag" b', '"tag" a')
    start = "!(import! &self (library let-laws))\n"
    [proof] = run(binary, "petta", start + f"!(let-laws:prove {left})")
    [(tag, root, rows)] = parse_sexprs(proof)
    expect("step", (tag, root, [r[2][0] for r in rows]),
           (Symbol("Proof"), 3, list(map(Symbol, ("BETA", "INST", "ABS")))))
    missing = render((tag, root, rows[1:]))
    assume = '(Proof 1 ((HolNode 1 (ASSUME (v "P" (T "bool"))) ())))'
    for lang in ("relay", "he"):
        answers = run(binary, lang, start + f"""
!(let-laws:check {left} {right} {proof})
!(let-laws:check {left} {other} {proof})
!(let-laws:check {left} {right} {missing})
!(let-laws:check {left} {right} {assume})
!(let-laws:prove {right})
!(let-laws:prove (LetValue (Source "items") (fn x (ApplyValue "f" stray))))""")
        expect(lang, answers, ["Checked", "(Refused conclusion)",
                               '(Refused "REFUSED" "proof parent not checked earlier")',
                               "(Refused hypotheses)", "Normal", "(Outside program)"])

    # Congruence on both sides of application. Parents of MK_COMB
    # occur in opposite orders in the two proofs.
    actual = run(binary, "relay", """!(import-as! &self hol-beta step)
!(let* (($id (L (v "x" (V "A")) (v "x" (V "A"))))
        ($f (v "f" (T "fun" (V "A") (V "A"))))
        ($x (v "y" (V "A")))
        ($z (v "z" (T "fun" (V "A") (V "A"))))
        ($lhs (A (A (L $z $z) $f) $x))
        ($rhs (A $f (A $id $x))))
   (Both (step:check (V "A") $lhs (A $f $x) (step:step $lhs))
         (step:check (V "A") $rhs (A $f $x) (step:step $rhs))))""")
    expect("application", actual, ["(Both Checked Checked)"])


def code_index(binary):
    tool = ROOT / "tools/code_index.metta"
    theorem = dict(id="m#1", kind="theorem", name="(f x)", via=["value"])
    data = dict(id="m#2", kind="def", name="g", via=["type"])
    links = json.dumps(dict(id="m#0", relation="uses", items=[theorem, data, theorem],
                            outside_index=[dict(name="absent")]))
    answer = '(Entry "m#1" "theorem" "(f x)" (JsonArray ("value")))'
    outside = '(JsonArray ((JsonObject ((JsonPair "name" "absent")))))'
    for lang in MODES:
        def page(text, *args):
            return run(binary, lang, tool, inputs=(text, *args))

        expect(lang, page(links, "theorem"), [f'(Links "m#0" "uses" ({answer} {answer}) {outside})'])
        expect(lang, page(links, "module"), [f'(Links "m#0" "uses" () {outside})'])
        expect(lang, page('{"query":"x","more":true,"items":[]}'),
               ['(Search "x" () true)' if lang == "petta" else '(Search "x" () True)'])
        expect(lang, page('{"id":"a","items":[],"items":[]}'), ["(Outside items)"])
        expect(lang, page('{"items":[]}'), ["(Outside page)"])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, required=True)
    binary = parser.parse_args().binary.resolve()
    association(binary)
    code_index(binary)
    proofs = {lang: send(binary, lang) for lang in MODES}
    for lang, sender in zip(MODES, MODES[1:] + MODES[:1]):
        expect(lang, proofs[lang], proofs[sender])
        receive(binary, lang, proofs[sender])
        truth = "true" if lang == "petta" else "True"
        expect(lang, run(binary, lang, EXAMPLE), [
            "(Checked DependentProofs)",
            f"(Rejected type-mismatch (type:elaborate (App (Lam Nat (succ (idx 0))) {truth})))",
            f"(Result (Has {TERM} {TYPE}) (Checked DependentProofs) (NotDerived DependentProofs) {SHORT})"])
    for lang in ("petta", "he"):
        isolation(binary, lang)
    expect("stored claim", run(binary, "relay", """!(import! &self (library article))
!(bind! &claim (quote (has zero Nat)))
!(article:certify Dependent &claim 5000)"""),
           ["(Certified DependentProofs (has (proof:AtHome (proof:Initial Here)) zero Nat))"])
    for term in ("((Lam (idx 1)) (fn x x))", "(fn x (Lam (idx 1)))",
                 "((Lam (fn x x)) (fn x x))", "((Lam (idx 0)) (fn x (idx 0)))"):
        expect(term, run(binary, "relay", f"!(quote {term})"), [f"(Error (quote {term}) IllScopedTerm)"])
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, "modules.metta").write_text("(module checker local)\n")
        Path(folder, "local.metta").write_text("(= (checker:receive $p $q) forged)\n")
        call = "!(checker:receive DependentProofs (BadRequest))"
        for spec, answer in (("checker", "forged"), ("(library checker)", "(Outside request)")):
            expect(spec, run(binary, "relay", f"!(import! &self {spec})\n{call}", cwd=folder), [answer])
    print("Ordinary Relay, HE extended, PeTTa extended: shared source, two profiles, "
          "three fresh proof transfers, HOL let association, index queries and isolation passed")


if __name__ == "__main__":
    main()
