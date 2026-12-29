"""Independent occurrence and scope checks for declaration-driven induction."""
import argparse
import sys
from pathlib import Path

from check_sealed_code import cases, closed, write
from check_together import check, run


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from gslt2parse_schema_v1 import Symbol, parse_sexprs


EXAMPLE = ROOT / "examples/relay/syntax_induction.metta"
IMPORT = """!(import! &self syntax)
(= (nodes $tag $kids) (foldl-atom $kids 1 $i $k (+ $i $k)))
"""
CONTROLS = IMPORT + """!(bind! &id-term (quote (Abs (fn x x))))
!(bind! &bound (quote (Abs (fn x (Call x (Sym Start))))))
!(bind! &own (quote (AskFor zero (fn x (Return x)))))
!(bind! &outer (quote (AskFor zero (fn x (AskFor x (fn y (Return x)))))))
!(bind! &ask-cut (quote (("AskFor" 1))))
!(syntax:fold Sealed (quote (("Call" 0))) "Term" &bound nodes 60000)
!(syntax:fold Sealed (quote (("Call" 1))) "Term" &bound nodes 60000)
!(syntax:fold Sealed (quote (("Call" 2))) "Term" &bound nodes 60000)
!(syntax:fold Sealed (quote (("Call" 0) ("Call" 0))) "Term" &bound nodes 60000)
!(syntax:fold Sealed (quote (("Start" 0))) "Term" &bound nodes 60000)
!(syntax:fold Sealed () "Label" &id-term nodes 60000)
!(syntax:fold Sealed () "Term" (quote (Abs (fn x $open))) nodes 60000)
!(syntax:fold Sealed () "Term" (quote (Call Start)) nodes 60000)
!(syntax:fold Sealed () "Term" (quote (Call (Sym Start))) nodes 60000)
!(syntax:fold Sealed () "Nada" &bound nodes 60000)
!(syntax:fold Sealed () "Term" &bound nodes 0)
!(syntax:fold Sealed () "Term" &bound nodes 1)
!(syntax:fold Sealed () "Term" &bound nodes -1)
!(syntax:fold Dependent () "Term" (quote (Sort 800)) nodes 100)
!(syntax:fold Dependent () "Term" (quote (Sort -1)) nodes 100)
!(syntax:fold RequestReplay &ask-cut "Program" &own nodes 60000)
!(syntax:fold RequestReplay &ask-cut "Program" &outer nodes 60000)
!(syntax:fold RequestReplay () "Program" &outer nodes 60000)
!(syntax:fold RequestReplay () "Program" (quote (AskFor zero (fn x x))) nodes 60000)
!(syntax:fold Sealed () "Term" (quote (Abs (fn x (Call x (Abs (fn x x)))))) nodes 60000)
!(let (Admitted $a) (syntax:prove Sealed () "Term" &id-term 60000)
    (Results
      (syntax:replay Sealed () "Term" (quote (Abs (fn y y))) $a 60000)
      (syntax:replay Sealed () "Term" &bound $a 60000)
      (syntax:replay Sealed () "Term" &id-term (Admitted $a) 60000)
      (let (Traversal $sort $subject $steps) $a
        (syntax:replay Sealed () "Term" &id-term
           (Traversal $sort $subject (cons-atom steps (cdr-atom (cdr-atom $steps)))) 60000))))
!(syntax:fold Sealed () "Term" (quote (add-atom &self Unexpected)) nodes 60000)
!(size-atom (collapse (match &self Unexpected leaked)))
!(import! &self theory)
!(import! &self article)
(= (why (Assumption $local) ()) Local)
(= (why Variable (Local)) Bound)
(= (why Lambda (Bound)) Abs)
(= (why Close (Abs)) Closed)
!(let* (($q (quote (closed (Abs (fn x x)))))
        ((Derived $theory $goal $proof) (theory:derive Sealed $q 60000)))
    (article:read Sealed $q $proof 60000 why))
"""


def compare(binary, terms):
    for offset in range(0, len(terms), 8):
        batch = terms[offset:offset+8]
        queries = []
        expected = []
        for term in batch:
            literal = write(term)
            # Every word in this grammar denotes one node except
            # 'fn' and its binder declaration, both owned by Abs.
            words = literal.replace("(", " ").replace(")", " ").split()
            size = len(words) - 2 * words.count("fn")
            queries.append(f'!(syntax:fold Sealed (quote (("Seal" 0))) "Term" (quote {literal}) nodes 300000)')
            expected.append(f"[(Folded {size})]" if closed(term) else "[(NotDerived Sealed)]")
        for q, got, want in zip(queries, run(binary, IMPORT + "\n".join(queries)), expected, strict=True):
            if got != want:
                raise AssertionError((q, got, want))


# Enter a field with a fresh name environment when it is marked.
# This top-down reference does not compute a dependency list.
def in_scope(t, cuts, env=()):
    if isinstance(t, str):
        return t in env
    op, *args = t
    if op == "Sym":
        return True
    if op == "Abs":
        name, body = args
        outer = () if (op, 0) in cuts else env
        return in_scope(body, cuts, (*outer, name))
    return all(in_scope(child, cuts, () if (op, i) in cuts else env)
               for i, child in enumerate(args))


def watches(binary, terms):
    sample = [("Abs", "x", ("Seal", ("Abs", "x", "x"))),
              ("Abs", "x", ("Seal", ("Seal", "x"))),
              ("Abs", "x", ("Call", ("Abs", "z", "x"), ("Abs", "y", "y"))),
              ("Abs", "x", ("Call", "x", "x")),
              ("Abs", "x", ("Call", ("Drop", "x"), ("Lift", ("Seal", "x")))),
              *terms[-6:]]
    keys = [("Call", 0), ("Call", 1), ("Abs", 0), ("Seal", 0), ("Drop", 0), ("Lift", 0)]
    policies = [[k for i, k in enumerate(keys) if mask & (1 << i)] for mask in range(1 << len(keys))]

    def render(keys):
        return "(" + " ".join(f'("{op}" {i})' for op, i in keys) + ")"

    prefix = IMPORT + f"""
!(bind! &policies (quote ({" ".join(map(render, policies))})))
(= (review $t)
   (let (Watching $keys $ask) (syntax:watch Sealed "Term" $t 60000)
     (map-atom &policies $cuts ($ask $cuts))))
"""
    for t in sample:
        # Probe each field in isolation, then independently check every combination.
        sensitive = {k for k in keys if not in_scope(t, [k])}
        expected = []
        for policy in policies:
            lost = [k for k in policy if k in sensitive]
            if bool(lost) == in_scope(t, policy):
                raise AssertionError((t, policy, lost))
            expected.append(f"(Captures {render(lost)})" if lost else "InScope")
        check(binary, prefix + f"!(review (quote {write(t)}))", "(" + " ".join(expected) + ")")

    check(binary, IMPORT + """
!(let* (($v (quote (Vocabulary ((result-sort "Both" "T")
                    (congruence "Both" 0 (Arrow "T" "T") (body "T"))
                    (congruence "Both" 1 (Arrow "T" "T") (body "T"))))))
        ($t (quote (Both (fn x (Both (fn a x) (fn b b))) (fn y (Both (fn c c) (fn d y))))))
        ((Watching $deps $test) (syntax:watch $v "T" $t 50000)))
    (Result $deps ($test (quote (("Both" 1)))) ($test (quote (("Both" 0))))))
!(let (Watching $needs $ask) (syntax:watch Sealed "Term" (quote (Abs (fn x x))) 60000)
   (Checks $needs ($ask (quote (("Seal" 0) ("Seal" 0)))) ($ask (quote (("Bogus" 0))))
     ($ask (quote (("Seal" $open)))) ($ask (quote (("Seal" 1)))) ($ask (quote (("Abs" 0))))))
!(syntax:watch Sealed "Term" (quote (Abs (fn x x))) 1)
!(syntax:watch Sealed "Term" (quote (Call Start)) 60000)
""", '(Result (("Both" 0) ("Both" 1)) (Captures (("Both" 1))) (Captures (("Both" 0))))',
          "(Checks () (Outside resets) (Outside resets) (Outside resets) (Outside resets) InScope)",
          "(Pending search)", "(NotDerived Sealed)")
    return len(policies) * len(sample)


def profiles(binary):
    # All the installed signatures, including theories with the same
    # syntax but very different rules of inference.
    check(binary, IMPORT + """
!(import! &self theory)
!(map-atom (theory:names) $t
   (case $t
     ((Sealed (syntax:fold $t () "Term" (quote (Abs (fn x x))) nodes 50000))
      (DependentProofs (syntax:fold $t () "Proof" (quote (proof:AtHome (proof:Initial Here))) nodes 50000))
      (ExplicitPathsProofs (syntax:fold $t () "Proof" (quote (proof:AtHome (proof:Initial Here))) nodes 50000))
      (RequestReplay (syntax:fold $t () "Program" (quote (AskFor zero (fn x (Return x)))) nodes 50000))
      (ScopedEquations (syntax:fold $t () "Interface"
          (quote (Parameter (fn p (Operation EndRows (fn r EmptyInterface))))) nodes 50000))
      ($other (if (or (== $t Dependent) (or (== $t SimpleFunctions) (or (== $t ExplicitPaths) (== $t CubicalPaths))))
         (syntax:fold $t () "Method" (quote (Case succ (fn n (fn ih n)))) nodes 50000)
         (syntax:fold $t () "Form" (quote (All (fn x (Same x x)))) nodes 50000))))))
""", "(" + " ".join(f"(Folded {n})" for n in (4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 4, 4, 2, 3, 3)) + ")")


def revisions(binary):
    # Rebuild the dependency table from the installed header, without
    # using the generated induction labels or Relay's port descriptors.
    # Give each profile the same independent run as the theory tests.
    prefix = IMPORT + "!(import! &self theory)\n"
    [line] = run(binary, prefix + "!(theory:names)")
    [names] = parse_sexprs(line[1:-1])
    if len(set(names)) != 15 or len(names) != 15:
        raise AssertionError(names)
    total = 0
    for profile in names:
        [line] = run(binary, IMPORT + """
!(import! &self theory)
!(let $name PROFILE
   (let* (($forms (theory:forms $name))
          ($head (filter-atom $forms $r (or (== (car-atom $r) result-sort) (== (car-atom $r) congruence))))
          ($keys (map-atom (filter-atom $head $r (== (car-atom $r) congruence)) $r
                   (let* (($c (index-atom $r 1)) ($i (index-atom $r 2))) (quote ($c $i))))))
      (Profile $name $head (syntax:revision $name () $keys)
               (syntax:revision $name $keys ()))))
""".replace("PROFILE", profile.text))
        [(_, name, header, (result, lost, seeds), reverse)] = parse_sexprs(line[1:-1])
        if name != profile:
            raise AssertionError((name, profile))
        sorts = {op: sort for tag, op, sort in (r for r in header if len(r) == 3)}
        args = {op: [] for op in sorts}
        ports = []
        for tag, op, index, ty, *_ in (r for r in header if r[0] == Symbol("congruence")):
            while isinstance(ty, tuple) and ty[0] == Symbol("Arrow"):
                ty = ty[2]
            if index != len(args[op]):
                raise AssertionError((name, op, index))
            args[op].append(ty)
            ports.append((op, index))
        if (result != Symbol("LosesScopes") or tuple(ports) != lost
                or reverse != Symbol("PreservesScopes")):
            raise AssertionError((name, lost, reverse))
        seen = set()
        for tag, sort, op, inputs in seeds:
            if (tag != Symbol("Seed") or sort in seen or sorts[op] != sort
                    or inputs != tuple(args[op]) or not set(inputs) <= seen):
                raise AssertionError((name, sort, op, inputs))
            seen.add(sort)
        if seen != set(sorts.values()):
            raise AssertionError((name, seen))
        total += len(ports)
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True)
    binary = parser.parse_args().binary
    check(binary, EXAMPLE.read_text() + """
!(syntax:fold Sealed () "Term" (quote (Call (Abs (fn x x)) (Abs (fn y y)))) uses 60000)
!(syntax:fold Sealed () "Term" (quote (Abs (fn x (Abs (fn x (Call x x)))))) uses 60000)
!(syntax:fold RequestReplay (quote (("AskFor" 1))) "Program"
   (quote (AskFor zero (fn x (Return (Pair x x))))) uses 60000)
!(syntax:fold Dependent (quote (("NextCase" 0))) "Method"
   (quote (Case succ (fn m (fn x (Pair x x))))) uses 60000)
""", "(Folded 4)", "(NotDerived Sealed)", "(Folded 3)",
          "(Folded (Uses () (2)))", "(Folded (Uses () (1)))", "(Folded (Uses () (1 0)))",
          "(Folded (Uses () (2 1)))", "(Checked Sealed)", "(Rejected article)",
          '(LosesScopes (("Seal" 0)) ((Seed "Stage" "Home" ()) (Seed "Label" "Start" ()) '
          '(Seed "Term" "Sym" ("Label")) (Seed "Shape" "Neutral" ())))', "PreservesScopes",
          '(Changes (("AskFor" 0) ("AskFor" 1) ("Return" 0) ("Pair" 0) ("Pair" 1)) '
          '(Captures (("AskFor" 1))) (Captures (("Pair" 0) ("AskFor" 0))) InScope)',
          "(Folded (Uses () (1 1)))", "(Folded (Uses () (0 2)))",
          "(Folded (Uses () (2)))", "(Folded (Uses () (0 2)))")
    check(binary, CONTROLS,
          "(NotDerived Sealed)", "(Folded 5)", "(Outside resets)", "(Outside resets)",
          "(Outside resets)", "(NotDerived Sealed)", "(Outside open)", "(NotDerived Sealed)",
          "(NotDerived Sealed)", "(Outside sort)", "(Pending budget)", "(Pending search)",
          "(Outside budget)", "(Pending level)", "(Outside level)", "(Folded 4)",
          "(NotDerived RequestReplay)", "(Folded 6)", "(NotDerived RequestReplay)", "(Folded 5)",
          "(Results (Checked Sealed) (Rejected article) (Outside article) (Rejected article))",
          "(NotDerived Sealed)", "0", "Closed")
    check(binary, IMPORT + """
!(bind! &nat (quote (proof:Classify (proof:Natural Here) (proof:UniverseHead Base))))
!(let $nat &nat
   (syntax:fold DependentProofs () "Proof"
     (quote (proof:AtHome (proof:Abstraction $nat (fn x (fn h (proof:Reflexivity h)))))) nodes 60000))
!(let $nat &nat
   (syntax:fold DependentProofs () "Proof"
     (quote (proof:AtHome (proof:Abstraction $nat (fn x (fn h (proof:Reflexivity x)))))) nodes 60000))
!(syntax:revision Sealed () (quote (("Seal" 0) ("Seal" 0))))
!(syntax:revision Sealed () (quote (("Seal" 1))))
!(syntax:revision Sealed () (quote (("Seal" $open))))
!(syntax:revision Sealed () bogus)
""", "(Folded 9)", "(NotDerived DependentProofs)", *["(Outside resets)"] * 4)
    profiles(binary)
    ports = revisions(binary)
    terms = list(cases())
    compare(binary, terms)
    probes = watches(binary, terms)
    print(f"PASS: syntax induction, 15 profiles, {ports} ports, {len(terms)} scope/occurrence comparisons, {probes} policy probes and replay controls")


if __name__ == "__main__":
    main()
