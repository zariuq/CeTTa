"""Program discovery against independent integer trajectories and finite set queries."""
from argparse import ArgumentParser
from pathlib import Path
from itertools import product

from conformance import Relay


def batch(r, source, expected):
    r.check("!(import! &self orbit)\n!(import! &self relation)\n" + source, *expected, args=("--quiet",))


def controls(r):
    batch(r, """!(bind! &f (fn x (if (== x 5) 0 (+ x 2))))
!(bind! &h (fn x (if (== x 6) 0 (+ x 2))))
!(orbit:find &f 0 1)
!(orbit:find &h 0 16)
!(orbit:check &h 0 (Orbit () 0 2 1))
!(orbit:check &f 0 (quote (Orbit () 0 $d 1)))
!(orbit:find (fn x (if (< x 3) (+ x 2) (+ (- x 1) 3))) 0 2)
!(orbit:check (fn x (if (< x 3) (+ x 2) (+ (- x 1) 3))) 0 (Orbit (0 1) 4 2 1))
!(orbit:find (fn x (+ (* 2 x) 1)) 0 1)
!(orbit:find (fn x (if (< x 1000) (+ x 1) 0)) 0 64)
!(orbit:find (fn x (if (< x 2) (+ x 1) (amb 0 1))) 0 5)
!(orbit:find (fn x (* x x)) 1 4)
!(orbit:find (fn x 0) 10 5)
!(orbit:find (fn x (amb x x)) 1 4)
!(orbit:check &f 0 (Orbit () 0 0 1))
!(orbit:check &f 0 (Orbit () 0 2 0))
!(orbit:check &f 0 (Orbit () 0 2 2))
!(orbit:check &f 0 (Orbit () 0 1 1))
!(orbit:check &f 1 (Orbit () 0 2 1))
!(orbit:find (fn x (+ (* x x) 1)) 0 4)
!(orbit:find (fn x (add-atom &self seen)) 0 3)
!(count (reify (match &self seen True)))
!(orbit:contains (Orbit () 0 1 2) Visited 2 0)
!(orbit:contains (Orbit () 0 1 2) Visited 2 1)
!(orbit:contains (Orbit () 0 1 2) Carrier 2 0)
""", ["(Orbit () 0 2 1)", "(Pending 0)", "Unresolved", "InvalidInput",
       "(Pending 4)", "Rejected", "(Orbit () 0 1 2)", "(Pending 64)",
       "(Outside expression)", "(Stationary 1)", "(Stationary 0)", "(Outside expression)",
       "InvalidInput", "InvalidInput", "Rejected", "Unresolved", "Rejected",
       "(Pending 26)", "(Outside expression)", "0", "(Pending 2)", "False", "True"])
    # Keep finite enumeration separate from symbolic search. Some instrumented
    # builds take longer than the small-episode timeout for all 90 tables.
    finite = r.execute("""
!(import! &self clauses (eq))
!(import-as! &self finite-model fm)
!(bind! &s (quote (Signature ((s 1) (z 0)) ())))
!(bind! &p (quote (((Neg (eq (s $x) (s $y))) (Pos (eq $x $y))) ((Neg (eq (s $x) z))))))
!(fm:decide &s &p 500)
!(count (reify (fm:search &s &p 1)))
!(count (reify (fm:search &s &p 2)))
!(count (reify (fm:search &s &p 3)))
""", "--quiet", timeout=None)
    if finite.returncode or finite.stdout.splitlines() != ["[OutsideFragment]", "[0]", "[0]", "[0]"]:
        raise AssertionError((finite.stdout, finite.stderr))
    r.count += 4


def choices(seq):
    return "(" + " ".join(map(str, seq)) + ")"


def affine_cases(r):
    # The reference visits concrete states until past every queried value.
    # It does not derive or invert a symbolic recurrence.
    for rate, shift in product(range(1, 5), (1, 2, 5)):
        for start in (0, 3):
            values = [start]
            while values[-1] < 128 or len(values) < 6:
                values.append(rate*values[-1]+shift)
            step = values[1] - start
            model = f"(Orbit () {start} {step} {rate})"
            src = f"""
!(bind! &f (fn x (+ (* x {rate}) {shift})))
!(bind! &p (method:prepare &f))
!(bind! &w (orbit:find &f {start} 1))
!(orbit:review &p {start} &w)
!(map-atom (range-atom 0 42) $x (orbit:contains &w Visited $x 42))
!(map-atom (range-atom 0 42) $x (orbit:contains &w Carrier $x 0))
!(map-atom {choices(values[:5])} $i (App &p $i))
!(orbit:check &f {start} (Orbit () {start} {step} {rate+1}))
"""
            batch(r, src, [f"(Infinite {model})",
                           choices(i in values for i in range(42)),
                           choices(i >= start and (i-start) % step == 0 for i in range(42)),
                           choices(values[1:6]), "Rejected"])

def sample(r):
    program = Path(__file__).resolve().parents[2] / "examples/relay/infinite_programs.metta"
    r.check(program.read_text(), "(Pending 4)", "(Infinite (Orbit (0 2) 4 1 1))",
            "False", "True", "Rejected", "Unavailable", "(Infinite (Orbit () 0 1 2))",
            "True", "False", "(Pending 3)", "True", "True", "(Unobserved 4)", "15",
            str(2**64-1), "Unavailable", "(Pending 64)", "Unresolved", "NotCurrent",
            args=("--quiet",))


def guards(r):
    # The orbit from 0 advances by 2. Equality with an odd number cannot
    # occur. No finite prefix before an even reset justifies infinity.
    for cutoff, step in product(range(1, 9), (2, 3)):
        expr = f"(fn x (if (== x {cutoff}) 0 (+ x {step})))"
        expect = f"(Orbit () 0 {step} 1)" if cutoff % step else f"(Pending {step})"
        batch(r, f"!(orbit:find {expr} 0 1)", [expect])
    for rel, limit in [("<", 5), ("<=", 4), (">=", 5), (">", 4)]:
        lo, hi = ("1", "3") if rel.startswith("<") else ("3", "1")
        batch(r, f"""
!(bind! &p (method:prepare (fn x (if ({rel} x {limit}) (+ x {lo}) (+ x {hi})))))
!(bind! &w (orbit:find (method:source &p) 0 6))
!(orbit:review &p 0 &w)
!(let $s (orbit:sample &p 0 &w 7 200) (relation:at $s 6 8))
!(let $s (orbit:sample &p 0 &w 7 200) (relation:at $s 7 11))
!(orbit:contains &w Visited 6 5)
!(orbit:contains &w Visited 1 5)
""", ["(Infinite (Orbit (0 1 2 3 4) 5 3 1))", "True", "(Unobserved 7)", "False", "True"])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    r = Relay(parser.parse_args().binary)
    controls(r)
    affine_cases(r)
    guards(r)
    sample(r)
    print(f"PASS: {r.count} program-model observations including 24 orbit and carrier grids")


if __name__ == "__main__":
    main()
