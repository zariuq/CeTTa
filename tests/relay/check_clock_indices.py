"""Function-valued and proof-dependent indices of a generated operation."""
import argparse
import collections
from pathlib import Path

from check_principles import exact
from transport_support import ROOT, S, check, measure_cmd, parse_row, run


CLOCK = ROOT / "examples/relay/clock_indices.metta"
BASE = CLOCK.read_text().split("; A change to pace", 1)[0]
EXPECTED = "(App (Lam (App (idx 0) zero)) (Ref pace))"

def claims(binary):
    exact(binary, CLOCK,
          f"(ClockStep {EXPECTED} True Layer (Answers ((Normal Nat (succ zero)))) "
          "(Answers ((Normal Nat (succ (succ zero))))))",
          "(Bodies Pending Pending Layer SourceRefused)", "(Law Translation True)")
    exact(binary, BASE + """
!(let* (((Layer $sig $t $T $out $reason) &proof)
        ($q (read-clock (quote (Ref pace))))
        ((IndG $name $params $motive $cases $indices $subject) $t)
        ($r (quote (IndG $name $params $motive
              (Cases (Case start (fn f (App (fn x Nat (App f x)) zero))))
              $indices $subject)))
        ($e (read-clock (quote (fn i Nat (succ zero))))))
  (Control (interface:replay-layer &today $q (Layer $sig $q $T $out $reason) 2000000)
           (interface:replay-layer &today $r (Layer $sig $r $T $out $reason) 2000000)
           (interface:replay-layer &today $t (Layer $sig $t $T (quote (succ zero)) $reason) 2000000)
           (interface:replay-layer &today $t &proof 0)
           (car-atom (interface:layer &today $e 2000000))))
""", "(Control (Rejected article) (Rejected article) (Rejected article) (Pending budget) SourceRefused)")


def products(binary):
    template = """
!(import! &self interface)
!(import-as! &self mathematics math)
(: Probe (Inductive 0 (Pi p DOMAIN (Sort 0))
   (Constructors (at-probe (Pi p DOMAIN (Probe p))))))
(: pace (Definition DOMAIN BODY))
!(bind! &m (math:freeze))
!(bind! &call (quote (IndG Probe (Params) (fn p (fn sample Nat))
   (Cases (Case at-probe (fn cell zero)))
   (Indices INDEX)
   (at-probe (Ref pace)))))
!(let $r (interface:layer &m &call (Using ()) 2000000) (case $r (((Layer $id $call $T $out $proof) (Ok $T $out (== $r (interface:replay-layer &m &call $r 2000000)))) ($b (car-atom $b)))))
"""
    # The method ignores the argument entirely. Agreement of computed
    # numbers cannot justify either the indices or their annotations.
    cases = [
        ("(Sigma x Nat (Id Nat x x))",
         "(Pair zero (Refl zero))",
         "(Pair (Fst (Ref pace)) (Snd (Ref pace)))"),
        ("(Pi x Nat (Sigma i Nat (Id Nat i i)))",
         "(fn x (Pair x (Refl x)))",
         "(fn x Nat (Pair (Fst (App (Ref pace) x)) (Snd (App (Ref pace) x))))"),
        ("(Sigma f (Pi i Nat Nat) (Id (Pi n Nat Nat) f f))",
         "(Pair (fn i (succ i)) (Refl (fn i Nat (succ i))))",
         "(Pair (fn i Nat (App (Fst (Ref pace)) i)) (Snd (Ref pace)))"),
        ("(Pi x Nat (Pi y Nat Nat))",
         "(fn x (fn y x))",
         "(fn i (fn j (App (App (Ref pace) i) j)))"),
        ("(Pi x Nat (Id Nat x x))",
         "(fn x (Refl x))",
         "(fn i (App (Ref pace) i))"),
    ]
    for domain, body, index in cases:
        query = template.replace("DOMAIN", domain).replace("BODY", body)
        exact(binary, query.replace("INDEX", index), "(Ok Nat (App (Lam zero) (Ref pace)) True)")
        exact(binary, query.replace("INDEX", "zero"), "SourceRefused")
    for x in ("(fn i (Sort 0) (App (Ref pace) i))", "(fn i Nat zero)", "(Ref twin)"):
        # A distinct name can be equal, but hiding both bodies leaves it open.
        call = "(fn i Nat (App (Ref pace) i))"
        query = BASE.replace(call, x) + "!(car-atom &proof)"
        exact(binary, query, "Pending" if x == "(Ref twin)" else "SourceRefused")

def wide(width):
    names = [f"i{k}" for k in range(width)]
    def bind(result, form):
        for name in reversed(names):
            result = f"({form.format(name)} {result})"
        return result

    family = bind("(Sort 0)", "Pi {} (Pi k Nat Nat)")
    motive = bind("(fn c Nat)", "fn {}")
    declared = " ".join(["f"] * width)
    supplied = " ".join(["(fn n Nat (App (Ref pace) n))"] * width)
    return f"""
!(import! &self interface)
!(import-as! &self mathematics math)
(: Chain (Inductive 0 {family}
  (Constructors (create (Pi f (Pi k Nat Nat) (Chain {declared}))))))
(: pace (Definition (Pi k Nat Nat) (fn k (succ k))))
!(bind! &m (math:freeze))
!(bind! &call (quote (IndG Chain (Params) {motive}
  (Cases (Case create (fn z (App z zero))))
  (Indices {supplied}) (create (Ref pace)))))
"""


PROFILE = """
!(import! &self article)
!(let* (($path (interface:layer &m &call (Using ()) 4000000)))
   (case $path
     (((Layer $sig $t $T $out (Using $names $rows $proof))
       (Profile $T $out (article:size $proof) (str:byte-length (index-atom $proof 1))
          (== $path (interface:replay-layer &m &call $path 4000000))))
      ($bad $bad))))
"""


def profile(binary, bench):
    raw, = run(binary, "!(import! &self theory)\n!(theory:proof-layout ScopedEquations)")
    _, _, layout = parse_row(raw)
    sites = {op: (len(data), len(children)) for op, data, children in layout}

    def walk(term):
        if isinstance(term, S):
            yield "assumption"
            return
        op, *fields = term
        if isinstance(op, S):
            check(len(fields) == 1 and op.text.endswith("."), op)
            yield from walk(fields[0])
            return
        skip, count = sites[op]
        check(skip + count == len(fields), op)
        for child in fields[skip:]:
            yield from walk(child)
        yield op.text.removeprefix("proof:")

    if bench:
        print("indices inferences+assumptions wire_bytes instructions peak_KiB seconds")
    for n in ((1, 6, 12, 24) if bench else (1, 3, 8)):
        setup = wide(n)
        row, = run(binary, setup + PROFILE)
        tag, ty, step, count, cells, ok = parse_row(row)
        check(tag == S("Profile") and ty == S("Nat") and step == parse_row(f"[{EXPECTED}]")
              and ok == S("True"), row)
        raw, = run(binary, setup + """
!(import! &self theory)
!(let (Layer $k $call $T $out (Using $names $rows $proof)) (interface:layer &m &call (Using ()) 4000000)
    (Inspect (index-atom $proof 1) (theory:open-proof $proof)))
""")
        _, wire, (_, owner, (_, proof), _) = parse_row(raw)
        uses = collections.Counter(walk(proof))
        check(count == sum(uses.values()) and cells == len(wire.text)
              and owner == S("ScopedEquationsProofs"), (n, count, cells, uses))
        check(uses["IndexHead"] == 1 and uses["IndexNext"] == n and uses["TypedIndex"] == 1,
              (n, uses))
        check(uses["TargetSpine"] and not uses["ComputeOperator"], (n, uses))
        if bench:
            cost = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", setup + PROFILE], 3, [row])
            print(n, count, cells, *cost, flush=True)


def motive_scope(binary):
    # The reference to b sits under an extra binder. In the second
    # program a new b shadows that subject. Only green remains live.
    source = """
!(import! &self interface)
!(import-as! &self mathematics math)
(: Flag (Inductive 0 (Sort 0) (Constructors (green Flag) (blue Flag))))
(: tag (Definition (Pi f Flag Nat) (fn f
  (IndG Flag (Params) (fn b Nat)
    (Cases (Case green zero) (Case blue zero)) (Indices) f))))
!(bind! &m (math:freeze))
!(bind! &q (quote (Has
  (fn f Flag (IndG Flag (Params) (fn b (Pi x Nat (Id Nat (Ref tag b) zero)))
      (Cases (Case green (fn x (Refl zero))) (Case blue (fn x (Refl zero)))) (Indices) f))
  (Pi f Flag (Pi x Nat (Id Nat (Ref tag f) zero))))))
!(let (Abstract $key $ss (Under $book $v $t)) (interface:abstract &m &q) $book)
!(let* (($path (interface:translate-one &m &q 900000))
        ((Translation $k $ss $s $t (Focused $proof)) $path))
   (Proved (interface:visible $ss) (== $s $t) (== $path (interface:replay &m &q $path 900000))))
"""
    shadow = source.replace("(Pi x Nat (Id Nat (Ref tag b) zero))",
                            "(Pi b Nat (Id Nat (Ref tag green) zero))").replace(
                            "(Pi x Nat (Id Nat (Ref tag f) zero))",
                            "(Pi b Nat (Id Nat (Ref tag green) zero))")
    for code, needed in ((source, 2), (shadow, 1)):
        book, result = run(binary, code)
        check(book.count("(Operation ") == 1 and book.count("(Row ") == needed, book)
        check(result == "[(Proved (tag) True True)]", result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    claims(binary)
    motive_scope(binary)
    products(binary)
    profile(binary, args.bench)
    print("PASS: higher-order indices, dependent evidence, disclosed bodies and altered articles")


if __name__ == "__main__":
    main()
