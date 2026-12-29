"""Check dependent calls at fuel boundaries and after proof transfer."""
from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess

from check_theories import ROOT, run
from gslt2parse_schema_v1 import Symbol, parse_sexprs, render

# Work for the original one-argument-at-a-time reader. The expected
# verdicts are independent of the observations recorded at a cut.
CASES = (
    # A missing domain on a bare lambda is a completed probe. Its two
    # arguments are still checked, and each use consumes the original work.
    ("probe-domain", 256, "Checked", """(type:check (fn h (fn f (App (App h (App f 0)) (App f 1))))
      (Pi h (Pi x Nat (Pi y Nat Nat)) (Pi f (Pi x Nat Nat) Nat)))"""),
    ("probe-changed", 258, "Rejected type-mismatch", """(type:check (fn h (fn f (App (App h (App f zero)) (App f zero))))
      (Pi h (Pi x Nat (Pi y Nat Nat)) (Pi f (Pi x Nat Nat) Bool)))"""),
    ("probe-unspecified", 510, "Checked", """(type:check (fn h (fn f (App (App h (App (fn k k) 0)) (App (fn k k) 1))))
      (Pi h (Pi x Nat (Pi y Nat Nat)) (Pi f (Pi x Nat Nat) Nat)))"""),
    ("probe-mismatch", 344, "Rejected type-mismatch", """(type:check (fn h (fn f (App (App h (App (fn k k) zero)) (App (fn k k) True))))
      (Pi h (Pi x Nat (Pi y Nat Nat)) (Pi f (Pi x Nat Nat) Nat)))"""),
    ("probe-nested", 463, "Checked", """(type:check (fn h (fn f (App (App h (App f (App (fn k k) zero))) (App f (App (fn k k) 1)))))
      (Pi h (Pi x Nat (Pi y Nat Nat)) (Pi f (Pi x Nat Nat) Nat)))"""),
    ("domain", 243, "Equal", """(type:equal (Pi f (Pi A (Sort 0) (Pi a A (Pi p (Id A a a) A))) Nat)
      (fn f (App (App (App f Nat) zero) (Refl zero)))
      (fn f (App (App (App f (Ann (Sort 0) Nat)) zero) (Refl zero))))"""),
    ("inconsistent", 552, "Rejected not-convertible", """(type:equal (Pi f (Pi A (Sort 0) (Pi a A (Pi p (Id A a a) A))) Nat)
      (fn f (App (App (App f Nat) zero) (Refl zero)))
      (fn f (App (App (App f (Ann (Sort 0) Nat)) (succ zero)) (Refl (succ zero)))))"""),
    ("bad-proof", 382, "Rejected endpoints", """(type:equal (Pi f (Pi A (Sort 0) (Pi a A (Pi p (Id A a a) A))) Nat)
      (fn f (App (App (App f Nat) zero) (Refl zero)))
      (fn f (App (App (App f Nat) (succ zero)) (Refl zero))))"""),
    ("pi-result", 200, "Equal", """(type:equal (Pi f (Pi A (Sort 0) A) Nat)
      (fn f (App (App (App f (Pi x Nat (Pi y Nat Nat))) zero) zero))
      (fn f (App (App (App f (Pi x Nat (Pi y Nat Nat))) (Ann Nat zero)) zero)))"""),
    ("eta", 227, "Equal", """(type:equal (Pi f (Pi g (Pi x Nat Nat) (Pi y Nat Nat)) (Pi h (Pi x Nat Nat) Nat))
      (fn f (fn h (App (App f h) zero)))
      (fn f (fn h (App (App f (fn x (App h x))) zero))))"""),
    ("outside", 124, "Equal", """(type:equal (Pi a Number (Pi b Number Number))
      (fn a (fn b (App (App (fn x Number (fn y Number a)) b) a)))
      (fn a (fn b a)))"""),
    ("lower", 157, "Equal", """(type:equal (Pi a Number (Pi b Number (Pi c Number Number)))
      (fn a (fn b (App (App (fn x Number (fn y Number (fn c Number x))) b) a)))
      (fn a (fn b (fn c b))))"""),
    ("capture", 368, "Rejected not-convertible", """(type:equal (Pi a Number (Pi b Number (Pi c Number Number)))
      (fn a (fn b (App (App (fn x Number (fn y Number (fn c Number x))) b) a)))
      (fn a (fn b (fn c c))))"""),
    ("stage", 358, "Rejected stage-capture", """(type:equal (Code Number) (App (App (fn x Number (fn y Number (quote x))) 4) 5) (quote 4))"""),
    ("reorder", 221, "Equal", """(type:equal (Pi f (Pi a Number (Pi b Number Number)) (Pi x Number (Pi y Number Number)))
   (fn f (fn x (fn y (App (App (fn a Number (fn b Number (App (App f b) a))) x) y))))
   (fn f (fn x (fn y (App (App f y) x)))))"""),
    ("discard", 80, "Normal Number 1", """(type:normal (App (App (fn x Number (fn y Number x)) 1) (App (fn x Number (+ x x)) 5)))"""),
    ("source-call", 67, "Equal", """(type:equal Number (((fn x Number (fn y Number y)) 3) 2) 2)"""),
    ("neutral-other", 383, "Rejected not-convertible", """(type:equal (Pi f (Pi a Number (Pi b Number Number)) (Pi g (Pi a Number (Pi b Number Number)) Number))
     (fn f (fn g (App (App f 2) 3))) (fn f (fn g (App (App g 2) 3))))"""),
)

PROBE = """!(bind! &trial (module:install (quote (Source))))
(= (mark $q $b)
   (let* (($h (module:search &trial $q))
          ($x (take $h 1 $b))
          ($y (work:view $h))
          ($z (take $h 1)))
     (Cost $x $y $z (work:view $h))))
"""


def chain(n, first, final=None):
    domain = "(Pi a Number " * n + "Number" + ")" * n

    def call(changed):
        expr = "f"
        for j in range(n):
            value = f"(Ann Number {j})" if changed and j == first else str(j)
            if changed and j == final:
                value = str(n + 1)
            expr = f"(App {expr} {value})"
        return f"(fn f {expr})"

    return f"(type:equal (Pi f {domain} Number) {call(False)} {call(True)})"


def blocked_calls():
    # A previously exposed discriminant can take several visits to
    # reach again. Keep the charges of the individual application rules.
    fn = "(Pi a Number (Pi b Number Number))"
    package = f"(Sigma A (Sort 0) {fn})"
    cases = (f"(IndG Nat (Params) (fn n {fn}) "
             "(Cases (Case zero (fn a (fn b a))) (Case succ (fn n (fn ih ih)))) (Indices) k)")
    path = (f"(J Nat zero (fn n Nat (fn p (Id Nat zero n) {fn})) "
            "(fn a (fn b a)) zero k)")
    for name, domain, head, costs in (
            ("first", f"(Sigma f {fn} Nat)", "(Fst k)", (187, 171, 393)),
            ("second", package, "(Snd k)", (189, 173, 394)),
            ("nested", f"(Sigma A (Sort 0) {package})", "(Snd (Snd k))", (225, 202, 468)),
            ("cases", "Nat", cases, (322, 308, 1050, 1052)),
            ("path", "(Id Nat zero zero)", path, (321, 305, 1066, 1074)),
            ("stage", f"(Code {fn})", "(Unquote k)", (181, 165, 395))):
        variants = [("first", head, "(Ann Number 0)", "1", "Equal"),
                    ("last", head, "0", "(Ann Number 1)", "Equal"),
                    ("changed", head, "(Ann Number 0)", "2", "Rejected not-convertible")]
        if name in ("cases", "path"):
            method = head.replace("(fn b a)", "(fn b b)")
            variants.append(("method", method, "(Ann Number 0)", "1", "Rejected not-convertible"))
        for cost, (where, other, a, b, verdict) in zip(costs, variants, strict=True):
            query = (f"(type:equal (Pi k {domain} Number) "
                     f"(fn k (App (App {head} 0) 1)) (fn k (App (App {other} {a}) {b})))")
            yield f"{name}-{where}", cost, verdict, query
    dep = """(type:equal (Pi k (Sigma A (Sort 0) (Pi x A (Pi p (Id A x x) A))) (Pi x (Fst k) (Fst k)))
      (fn k (fn x (App (App (Snd k) x) (Refl x))))
      (fn k (fn x (App (App (Snd k) (Ann (Fst k) x)) (Refl x)))))"""
    yield "dependent-projection", 289, "Equal", dep
    yield "wrong-carrier", 487, "Rejected type-mismatch", dep.replace("(Ann (Fst k) x)", "(Ann Nat zero)")


def observed(binary, q, lo, hi):
    program = PROBE + f"!(map-atom (range-atom {lo} {hi}) $b (mark (quote {q}) $b))"
    proc = subprocess.run([binary, "--quiet", "--lang", "relay", "-e", program], cwd=ROOT,
                          text=True, capture_output=True, timeout=60, check=True)
    s = proc.stdout
    if proc.stderr or not s.startswith("[((Cost ") or not s.endswith("))]\n"):
        raise AssertionError((q, proc.stderr[:200], s[:200]))
    rows = s[2:-3].split(") (Cost ")
    rows[0] = rows[0].removeprefix("(Cost ")
    rows[-1] = rows[-1].removesuffix(")")
    if len(rows) != hi - lo:
        raise AssertionError((lo, hi, len(rows)))
    return rows


def check(binary, name, cost, tag, q):
    [full] = observed(binary, q, cost, cost + 1)
    view = f"(Frontier 1 0 0 fifo {cost})"
    tail = f" {view} (Page () complete) {view}"
    if not full.startswith(f"(Page (({tag} ") and not full.startswith(f"(Page (({tag}))"):
        raise AssertionError((name, full[:260]))
    if not full.endswith(tail):
        raise AssertionError((name, cost, full[-160:]))
    answer = full.removesuffix(tail)
    for lo in range(0, cost+2, 72):
        for i, got in enumerate(observed(binary, q, lo, min(lo+72, cost+2)), lo):
            want = full
            if i < cost:
                # The outer dispatch is retained. A cut inside checking
                # repeats that check. At cost-1 only delivery is pending.
                spent = cost if i <= 1 or i == cost-1 else i + cost - 1
                want = (f"(Page () paused) (Frontier 0 1 0 fifo {i}) "
                        f"{answer} (Frontier 1 0 0 fifo {spent})")
            if got != want:
                raise AssertionError((name, i, got[-160:], want[-160:]))
    return cost + 2


def check_article(binary):
    root = ROOT / "examples/relay/observations"
    source = (root / "compared_calls.metta").read_text()
    indented = (root / "compared_calls.indent.metta").read_text()
    expected = [
        "[(Calls (Original Equal) (Changed Checked Rejected) (WrongEvidence Rejected))]",
        "[(Recovered (SameProof True) (SameType True) (OriginalCalls True True) "
        "(SameText False) (Reflexive Equal) (OldProof (NotDerived DependentProofs)))]",
        "[(Reverse True Checked)]",
    ]

    def atoms(syntax, text):
        return subprocess.check_output([binary, "--lang", "relay", "--syntax", syntax,
                                        "--print-syntax", "atoms", "-e", text], cwd=ROOT, timeout=30)

    shape = atoms("sexpr", source)
    if not shape or shape != atoms("indent", indented):
        raise AssertionError("different scopes for the two readings of compared_calls")
    plain = run(binary, source + "\n!(Printed &proof &T &a &b)")
    second = subprocess.run([binary, "--lang", "relay", "--quiet", "--syntax", "indent", "-e", indented],
                            cwd=ROOT, capture_output=True, text=True, timeout=120, check=True)
    if plain[:-1] != expected or second.stdout.splitlines() != expected or second.stderr:
        raise AssertionError((plain[0][:180], second.stdout[:180], second.stderr[:180]))
    [(tag, proof, typ, left, right)] = parse_sexprs(plain[-1][1:-1])
    written = render(proof)
    if tag != Symbol("Printed") or left == right or written.count("(proof:SameInput ") < 2:
        raise AssertionError("missing argument comparison")
    # This process receives only the comparison proof, with no supplied operands.
    [line] = run(binary, "!(import! &self checker)\n"
                 f"!(checker:infer DependentProofs (quote (agrees {written})) 2000000)")
    [answer] = parse_sexprs(line[1:-1])
    if answer != (Symbol("Inferred"), Symbol("DependentProofs"), (Symbol("agrees"), proof, typ, left, right)):
        raise AssertionError(line[:160])
    print("PASS: dependent call agreement, two syntaxes and fresh proof-only reconstruction")


def check_siblings(binary):
    program = ROOT / "tests/relay/sibling_calls.metta"
    actual = run(binary, program.read_text())
    expected = [
        "[(Checked (Sigma (Pi Nat Nat) (Pi Bool Bool)))]",
        "[(Checked (Sigma (Pi Nat Nat) (Pi Bool Bool)))]",
        "[(ElaboratedId (Sigma (Pi Nat Nat) (Pi Bool Bool)) Checked (Ann (Sigma (Pi Nat "
        "Nat) (Pi Bool Bool)) (Pair (Lam Nat (App (App (Ann (Pi (Sort 0) (Pi (idx 0) "
        "(idx 1))) (Lam (Lam (idx 0)))) Nat) (idx 0))) (Lam Bool (App (App (Ann (Pi "
        "(Sort 0) (Pi (idx 0) (idx 1))) (Lam (Lam (idx 0)))) Bool) (idx 0))))))]",
        "[(Typed (Sigma Nat Bool))]",
        "[(Normal (Sigma Nat Bool) (Pair (succ zero) True))]",
        "[(Checked (Sigma (Pi Nat (Pi Nat Nat)) (Pi Bool (Pi Nat Bool))))]",
        "[(Checked (Sigma (Pi Nat (Pi Nat Nat)) (Pi Bool (Pi Nat Bool))))]",
        "[(ElaboratedTag (Sigma Nat Bool) Checked)]",
        "[(Normal (Sigma Nat Bool) (Pair (succ zero) True))]",
        "[(Typed (Pi (Pi Bool (Pi Nat Bool)) (Sigma Nat Bool)))]",
        "[(Checked (Sigma (Pi (Pi Nat Nat) (Pi Nat Nat)) (Pi (Pi Bool Bool) (Pi Bool Bool))))]",
        "[(WrongIdCodomain (Rejected type-mismatch))]",
        "[(WrongTagCodomain (Rejected type-mismatch))]",
        "[(WrongExplicitArg (Rejected type-mismatch))]",
        "[(WrongLocalSubcall (Rejected type-mismatch))]",
    ]
    if actual != expected:
        raise AssertionError(actual)
    print("PASS: 15 sibling binder checks with identical calls in different domains")


def check_transfer(binary):
    source = (ROOT / "examples/relay/observations/owned_memory.metta").read_text()
    before = source[:source.index("!(by-term &self (quote (run-right-sound\n")]
    program = ROOT / "benchmarks/relay/ownership_proofs.metta"

    def receive(text, expected):
        proc = subprocess.run([binary, "--lang", "relay", "--quiet", "/dev/stdin"],
                              input=before + text, cwd=ROOT, timeout=90, check=True,
                              text=True, capture_output=True)
        if proc.stderr or proc.stdout.splitlines() != expected:
            raise AssertionError((proc.stderr[:160], proc.stdout[:160], expected))

    # This receiver has neither theorem. The expanded proof includes
    # the lemma. The smaller proof still needs its checked declaration.
    sizes = {}
    for form in ("full", "named"):
        flags = [] if form == "full" else [form]
        out = subprocess.run([binary, "--lang", "relay", "--quiet", program, "emit", *flags],
                             text=True, capture_output=True, timeout=90, cwd=ROOT, check=True)
        if out.stderr:
            raise AssertionError(out.stderr[:200])
        [payload] = json.loads(out.stdout)
        pair, lemma = json.loads(payload)
        sizes[form] = []
        for row, name in ((pair, "separate-commute"), (lemma, "run-right-sound")):
            if row[0] != name or row[1][2] == row[2][2]:
                raise AssertionError((form, name))
            for entry, label, want in zip(row[1:], ("check", "changed"),
                                          ("Checked", "Rejected"), strict=True):
                tag, size, text, result = entry
                if (tag, size, result) != (label, len(text.encode()), want):
                    raise AssertionError((form, name, label, size, result))
                sizes[form].append(size)
        law = pair[1][2] + pair[2][2]
        verdicts = ["[Checked]", "[Rejected]"]
        receive(lemma[1][2] + lemma[2][2], verdicts)
        if form == "full":
            receive(law, verdicts)
            continue
        receive(law, ["[Residual]", "[Residual]"])
        for entry, ok in zip(lemma[1:], (True, False), strict=True):
            bang, (car, (check, proof, typ)) = parse_sexprs(entry[2])
            if (bang, car, check) != (Symbol("!"), Symbol("car-atom"), Symbol("type:check")):
                raise AssertionError("expected a direct type check")
            for kind in ("Definition", "Opaque"):
                declaration = f"(: run-right-sound ({kind} {render(typ)} {render(proof)}))\n"
                receive(declaration + law, verdicts if ok else ["[InvalidSignature]"] * 2)
    if not all(a < b for a, b in zip(sizes["named"], sizes["full"], strict=True)):
        raise AssertionError(sizes)
    print("PASS: two proofs in a fresh signature, missing, opaque and altered lemma")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    cases = [*CASES, *blocked_calls(), ("middle", 715, "Equal", chain(10, 5)),
             ("last", 530, "Equal", chain(12, 11)),
             ("broad", 2200, "Equal", chain(17, 0)),
             ("later-conflict", 3937, "Rejected not-convertible", chain(14, 1, 11))]
    count = sum(check(binary, *case) for case in cases)
    print(f"PASS: {len(cases)} conversions across {count} fuel cuts and resumptions")
    check_article(binary)
    check_siblings(binary)
    check_transfer(binary)


if __name__ == "__main__":
    main()
