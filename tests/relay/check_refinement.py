"""Cross the typed, tableau, article and clause readers through partial plans."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def check(binary, source, expected):
    run = subprocess.run([binary, "--quiet", "--lang", "relay", "-e", source],
                         cwd=ROOT, capture_output=True, text=True, timeout=90, check=True)
    lines = run.stdout.splitlines()
    if len(lines) != len(expected):
        raise AssertionError((expected, lines, run.stderr))
    for line, prefix in zip(lines, expected):
        if not line.startswith("[" + prefix) or not line.endswith("]"):
            raise AssertionError((prefix, line, run.stderr))
    return len(lines)


def controls(binary):
    source = (ROOT / "examples/relay/partial_proof.metta").read_text()
    source += """
!(== (refine:reconcile &dep (&a &b)) (refine:reconcile &dep (&b &a &a)))
!(refine:inspect &dep (refine:withdraw (&a &b) A))
!(refine:inspect &dep ((Draft &dep C ((Fill w $unknown)))))
!(refine:inspect &dep ((Draft &dep C ((Fill foreign zero)))))
!(refine:inspect &dep ((Draft other C ())))
!(refine:receive &dep (Packet &task (&manual &left &right)))
!(refine:receive &dep (Established &goal fake))
!(refine:reconcile &task (&manual &left (refine:propose (refine:fork &task B)
     right (Connection 3 ((Extend 1))))))
!(tab:replay &sig &rows ((Connection 0 ((Extend 1) (Extend 2))) (Split 0)))
!(tab:replay &sig &rows ((Connection 0 ((Extend 1) (Extend 2)))))
!(tab:replay &sig &rows ((Connection 0 ((Extend 1) (Extend 7)))))
!(tab:replay &sig &rows ((Split 9)))
!(refine:counterexample (Request v () (Tableau &sig (((Pos q)))))
    (Model 1 () ((p (False)) (q (True)))))
!(refine:counterexample &task (Model 1 () ((p (False)) (q (True)))))
!(bind! &id (quote (fn w Nat w)))
!(bind! &same (Request v (w) (SubjectTo (Dependent &id Nat)
    ((Conversion (fn n Nat Nat) &id (fn w Nat zero))))))
!(refine:reconcile &same ((Draft &same A ((Fill w zero)))))
!(refine:reconcile &same ((Draft &same A ((Fill w (succ zero))))))
!(bind! &child (Request v () (Dependent (Refl zero) (Id Nat zero zero))))
!(bind! &ask (refine:delegate &dep q &child))
!(refine:reconcile &dep (&a (refine:resume &ask D ())))
!(bind! &dup (Request v (w p p) (Dependent &fn &goal)))
!(refine:reconcile &dup ((Draft &dup A ((Fill w zero) (Fill p (Refl zero))))))
!(bind! &q (quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet))))
!(bind! &art (theory:article (theory:derive Aczel &q 5000)))
!(bind! &yes (Request v (article) (Theory Aczel &q (Refl) 5000)))
!(bind! &no (Request v (article) (Theory Aczel &q () 5000)))
!(refine:reconcile &yes ((Draft &yes S ((Fill article &art)))))
!(refine:reconcile &no ((Draft &no S ((Fill article &art)))))
!(bind! &ctx (quote ((Contextual 0 ((Pos p))) (Contextual 0 ((Neg p))) (Contextual 0 ((Neg p))))))
!(bind! &base (Request v (line) (Clauses &sig &ctx (Contextual 0 ()) (() (Choice) ()) ())))
!(bind! &one (refine:propose (refine:fork &base C) line (Line (Resolve 0 0 1 0) (Contextual 0 ()))))
!(bind! &two (refine:propose (refine:fork &base D) line (Line (Resolve 0 0 2 0) (Contextual 0 ()))))
!(refine:reconcile &base (&one))
!(refine:reconcile &base (&two))
!(refine:compare &base ((&one) (&two)))
!(refine:reconcile &base ((Draft &base E ((Fill line (Line (Resolve 0 0 3 0) (Contextual 0 ())))))))
!(refine:reconcile (Request v () Foreign) ())
!(bind! &smaller (quote ((Contextual 0 ((Neg p))) (Contextual 0 ((Pos p))))))
!(bind! &edited (Request v2 (line) (Clauses &sig &smaller (Contextual 0 ()) (() ()) ())))
!(bind! &restricted (Request v3 (line) (Clauses &sig &smaller (Contextual 0 ()) ((Choice) ()) ())))
!(refine:rebase &base (&two) &edited (1 Gone 0))
!(refine:rebase &base (&two) &restricted (1 Gone 0))
!(refine:rebase &base (&two) &edited (1 0 Gone))
!(refine:rebase &base (&two) &edited (1 0 0))
!(refine:explain &dep (&a &b))
"""
    expected = [
        "(Unfinished ", "(Pending (right))", "(Established (Inconsistent ", "(Rejected connection)",
        "(Pending (q))", "(Conflict w zero (succ zero))", "(Established (Sigma ", "(Rejected endpoints ",
        "True", "(Pending (p))", "(Rejected scope)", "(Rejected unknown-port)", "(Stale C)",
        "(Rejected request)", "(Rejected packet)", "(Rejected connection)", "(Rejected trailing)",
        "(Established (Inconsistent ", "(Rejected connection)", "(Rejected split)",
        "(Counterexample ", "(Rejected model)", "(Established Nat ", "(Outstanding ",
        "(Established (Sigma ", "(Established (Sigma ", "(Established (proves ", "(Refused rules (Refl))",
        "(Refused grade (0 1) (Choice))",
        "(Established (Contextual 0 ()) (Article ((Line (Resolve 0 0 2 0) (Contextual 0 ())))) (Support (0 2) ()))",
        "((Refused grade (0 1) (Choice)) (Established ", "(Rejected inference)", "(Unavailable Foreign)",
        "(Established (Contextual 0 ()) (Article ((Line (Resolve 1 0 0 0) (Contextual 0 ())))) (Support (0 1) ()))",
        "(Refused grade (0 1) (Choice))", "(Revised () (1 0 Gone Gone) ((Missing 3 (2))))",
        "(Rejected correspondence)", "(Review ((Sources w (A B)) (Sources p (A)) (Sources q (B))) (Established "
    ]
    return check(binary, source, expected)


def tactics(binary):
    source = """
!(import! &self relay_refinement_tactics)
!(bind! &id (quote (fn w Nat (fn proof (Id Nat w w) proof))))
!(bind! &task (Request r0 (w proof) (Dependent &id (Id Nat zero zero))))
!(bind! &first (refine:propose (refine:fork &task A) w zero))
!(tactic:focus &task (&first))
!(tactic:search &task (&first) B ((Fill proof ((Refl zero)))) 0)
!(let $xs (answers:values (reify (tactic:search &task (&first) B
            ((Fill proof ((Refl zero) (Refl (succ zero)) (Refl zero)))) 1)))
   (Count (size-atom $xs) (size-atom (filter-atom $xs $x (== (car-atom $x) Established)))))
!(tactic:search &task () B ((Fill proof ((Refl zero)))) 1)
!(tactic:search &task (&first) B ((Fill proof ((Refl zero))) (Fill proof ())) 1)
!(tactic:search &task (&first) B ((Fill nonexistent ())) 1)
!(tactic:search &task (&first) B ((Fill proof ((Refl zero)))) -1)
!(tactic:search &task (&first) B ((Fill proof ((Refl zero)))) 1)
!(let (Paused $team $port) (tactic:search &task (&first) B () 0)
     (tactic:search &task $team B ((Fill proof ((Refl zero)))) 1))
; An argument itself binds a variable. The returning proof must inhabit
; a function space, even before a particular natural number is supplied.
!(bind! &ho (quote (fn pred (Pi x Nat (Sort 0))
                       (fn f (Pi n Nat (App pred n)) (App f zero)))))
!(bind! &apply (Request w2 (predicate method) (Dependent &ho (Id Nat zero zero))))
!(bind! &pre (refine:propose (refine:fork &apply A) predicate (fn n Nat (Id Nat n n))))
!(tactic:focus &apply (&pre))
!(tactic:search &apply (&pre) B ((Fill method ((fn n Nat (Refl n))))) 1)
!(tactic:search &apply (&pre) B ((Fill method ((fn n Nat (Refl zero))))) 1)
"""
    return check(binary, source, ["(Need proof (Id Nat zero zero)", "(Paused ", "(Count 3 2)",
                                  "(Open () w)", "(Rejected strategy)", "(Rejected strategy)",
                                  "(Rejected strategy)", "(Established ", "(Established ",
                                  "(Need method ", "(Established ", "(Blocked method "])


def higher_order(binary):
    source = (ROOT / "examples/relay/mating.metta").read_text()
    return check(binary, source, ["(Established (Pi ", "(Blocked proof (Rejected endpoints ",
                                  "(Checked Checked Checked Checked)", "(Rejected type-mismatch "])


def delayed(binary):
    source = """
!(import! &self relay_refinement_tactics)
!(import! &self relay_identity)
!(bind! &one (succ zero))
!(bind! &body (quote (fn f (Pi n Nat Nat) (fn p (Id Nat zero zero)
    (Ref trans Nat (succ zero) (succ zero) (succ zero)
      (Ref cong Nat Nat f zero zero p) (Refl (succ zero)))))))
!(bind! &test (Request r0 (f p) (Dependent &body (Id Nat &one &one))))
!(bind! &good (Draft &test Human ((Fill f (fn n Nat (succ n))) (Fill p (Refl zero)))))
!(tactic:focus &test ())
!(refine:reconcile &test (&good))
!(refine:reconcile &test ((Draft &test Human ((Fill f (fn n Nat n)) (Fill p (Refl zero))))))
; A wrong argument is still checked when the body discards it.
!(bind! &ignore (Request rev (x) (Dependent (fn x Nat zero) Nat)))
!(refine:reconcile &ignore ((Draft &ignore S ((Fill x True)))))
!(bind! &tpl (quote (fn w Nat (fn p (Id Nat w (succ zero)) p))))
!(bind! &req (Request r (w p) (Dependent &tpl (Id Nat &one &one))))
!(bind! &fact (Draft &req Person ((Fill p (Refl &one)))))
!(tactic:inspect &req ())
!(bind! &answer (tactic:suggest &req (&fact) Solver))
!(refine:reconcile &req (&fact &answer))
!(bind! &next (Request r1 (w p) (Dependent &tpl (Id Nat &one &one))))
!(refine:rebase &req (&fact &answer) &next (0 1))
!(refine:rebase &req (&fact &answer) &next (1 0))
!(refine:rebase &req (&fact &answer) (Request r2 (w p) (Dependent &tpl (Id Nat zero zero))) (0 1))
!(bind! &eq (quote (Conversion (fn w Nat (fn p Nat Nat))
                       (fn w Nat (fn p Nat w)) (fn w Nat (fn p Nat zero)))))
!(bind! &guarded (Request r (w p) (SubjectTo (Dependent (fn w Nat (fn p Nat p)) Nat) (&eq))))
!(refine:reconcile &guarded ((Draft &guarded Person ((Fill w &one)))))
!(refine:reconcile &guarded ((Draft &guarded Person ((Fill w zero)))))
!(tactic:focus &guarded ((Draft &guarded Person ((Fill w &one)))))
!(tactic:focus &guarded ((Draft &guarded Person ((Fill w zero)))))
!(tactic:search &guarded ((Draft &guarded Person ((Fill w &one)))) Auto ((Fill p (zero))) 0)
!(tactic:search &guarded ((Draft &guarded Person ((Fill w zero)))) Auto ((Fill p (zero))) 1)
(: keep (Definition (Pi x Nat Nat) (fn x x)))
!(bind! &named (Request rev (p) (Dependent (fn p (Id Nat (Ref keep zero) zero) p) (Id Nat zero zero))))
!(tactic:focus &named ())
"""
    return check(binary, source, ["(Need f ", "(Established (Id Nat ", "(Rejected ",
                                  "(Rejected ", "(Goals ((PortInfo w Nat Missing) (PortInfo p (Id Nat (Port w)",
                                  "(Established ", "(Established ", "(Rejected correspondence)", "(Rejected ",
                                  "(Outstanding ", "(Pending (p))", "(Outstanding ", "(Need p Nat ",
                                  "(Outstanding ", "(Established Nat ", "(Need p (Id Nat (Ref keep zero) zero)"])


def matrices(binary):
    # For each pair of unit clauses and each polarity of a binary row,
    # try the *same* skeleton. Validate against an independent truth table.
    source = ["!(import! &self relay_refinement)",
              "!(bind! &sig (quote (Signature () ((p 0) (q 0)))))"]
    expected = []
    for a, b, c, d in product((False, True), repeat=4):
        def lit(name, sign):
            return f"({'Pos' if sign else 'Neg'} {name})"
        rows = f"(({lit('p', a)} {lit('q', b)}) ({lit('p', c)}) ({lit('q', d)}))"
        model = any((p == a or q == b) and p == c and q == d for p, q in product((0, 1), repeat=2))
        for trace in ["(Connection 0 ((Extend 1) (Extend 2)))",
                      "(Split 0) (Connection 3 ((Extend 1))) (Connection 3 ((Extend 2)))"]:
            source.append(f"!(tab:replay &sig {rows} ({trace}))")
            expected.append("(Rejected connection)" if model else "(Established (Inconsistent ")
    return check(binary, "\n".join(source), expected)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--binary", type=Path, required=True)
    executable = parser.parse_args().binary.resolve()
    print(f"PASS {controls(executable)} refinement observations, {matrices(executable)} tableau readings, "
          f"{tactics(executable) + delayed(executable)} tactic and {higher_order(executable)} higher-order observations")

