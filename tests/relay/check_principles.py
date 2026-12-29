"""Induction principle construction, insertion under binders, receiver replay."""
import argparse
from pathlib import Path

from transport_support import ROOT, S, check, parse_row, run


PRELUDE = """
!(import! &self principle)
!(import-as! &self mathematics math)
!(import! &self interface)
!(bind! &m (math:freeze))
"""
PROGRAM = ROOT / "examples/relay/induction_principles.metta"
PROTOCOL = (ROOT / "examples/relay/indexed_protocol.metta").read_text().split("(: step-once", 1)[0]
DISPATCH = (ROOT / "examples/relay/indexed_dispatch.metta").read_text().split("(= (recheck-at", 1)[0]

FOLD = """(quote (Has (fn p (Id (Sort 0) Nat Nat)
 (IndG Protocol (Params) (fn w (fn t (Sigma out Nat (Id (Id (Sort 1) Nat Nat) w w))))
  (Cases (Case reply (fn i (fn v (Pair v (Refl i)))))
         (Case branch (fn i (fn n (fn f (fn ih (Pair (succ (Fst (App ih n))) (Snd (App ih n)))))))))
  (Indices p) (branch p (succ zero) (fn k Nat (reply p k)))))
  (Pi p (Id (Sort 0) Nat Nat) (Sigma out Nat (Id (Id (Sort 1) Nat Nat) p p)))))"""
CAPTURE = """(quote (Has (fn p (Id (Sort 0) Nat Nat)
    (fn n Nat (IndG Nat (Params) (fn i (Id (Sort 1) Nat Nat))
      (Cases (Case zero p) (Case succ (fn k (fn ih p)))) (Indices) n)))
    (Pi p (Id (Sort 0) Nat Nat) (Pi n Nat (Id (Sort 1) Nat Nat)))))"""


def expected_tree(t, depth=0):
    """In these clients the outer p is small and every use needs the
    same action. Binder depth changes under methods and children."""
    if not isinstance(t, tuple):
        return t
    if t == (S("idx"), depth):
        motive = (S("Lam"), (S("Lam"), (S("Id"), (S("Sort"), 1), S("Nat"), (S("idx"), 1))))
        return S("J"), (S("Sort"), 0), S("Nat"), motive, (S("Refl"), S("Nat")), S("Nat"), t
    if t[0] in (S("Pi"), S("Sigma"), S("Lam")):
        return (*[expected_tree(x, depth) for x in t[:-1]], expected_tree(t[-1], depth + 1))
    return tuple(expected_tree(child, depth) for child in t)


def expected(u):
    check(u[0] == S("Has") and u[1][0] == S("Lam") and u[2][0] == S("Pi"), u)
    return (u[0], *(part[:2] + (expected_tree(part[2]),) for part in u[1:]))

def exact(binary, program, *rows):
    actual = run(binary, program)
    check(actual == [f"[{row}]" for row in rows], (rows, actual))


def compare(binary, family, source, answer, outer=None, budget=5000000):
    call = "(App (Ann $a $t) (Refl Nat))"
    if outer:
        call = f"(App {call} {outer})"
    program = family + PRELUDE + f"""
!(bind! &req {source})
!(let* (($r (interface:translate-one &m &req {budget}))
        ((Translation $k $ss $q (Has $t $a) $article) $r)
        ($back (interface:replay &m &req $r {budget})))
   (Output &req (Has $t $a) (== $q &req) (== $r $back)
        (type:normal {call})))
"""
    row, = run(binary, program)
    tag, src, dst, same, replay, result = parse_row(row)
    check(tag == S("Output") and same == replay == S("True"), row)
    check(dst == expected(src) and src != dst, (expected(src), dst))
    check(result == parse_row(f"[{answer}]"), result)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    four = "(Normal Nat (succ (succ (succ (succ zero)))))"
    exact(binary, PROGRAM,
          "(DispatchProof (Dispatch done step (Eliminate Dispatch (done step))) True Equal Equal "
          + four + ")",
          "(Generated (Layout 1 (begin follow fork chain) 1 0) Checked)",
          "(TrailProof True (Normal Nat (succ (succ (succ zero)))))", four)
    compare(binary, DISPATCH, "&src", four)
    record = ("(Normal (Sigma Nat (Id (Id (Sort 1) Nat Nat) (Refl Nat) (Refl Nat))) "
              "(Pair (succ (succ zero)) (Refl (Refl Nat))))")
    compare(binary, PROTOCOL, FOLD, record)
    compare(binary, PROTOCOL, FOLD.replace("(fn w (fn t", "(fn w (Id (Sort 1) Nat Nat) (fn t"), record)
    compare(binary, "", CAPTURE, "(Normal (Id (Sort 1) Nat Nat) (Refl Nat))", "(succ zero)")
    # Both terms are definitionally four; only one records the actual proof.
    exact(binary, DISPATCH + PRELUDE + """
!(bind! &answer (interface:translate-one &m &src 5000000))
!(let* (((Translation $key $ss $q $r $proof) &answer)
        ($constant (quote (Has (fn p (Id (Sort 0) Nat Nat) (succ (succ (succ (succ zero)))))
                         (Pi p (Id (Sort 0) Nat Nat) Nat))))
        ((Has $dest $T) $r)
        ((Has $flat $a) $constant))
   (NotTheProof (car-atom (type:equal $T $dest $flat))
       (interface:replay &m &src (Translation $key $ss $q $constant $proof) 5000000)
       (interface:replay &m &src (Translation $key (cdr-atom $ss) $q $r $proof) 5000000)
       (interface:replay &m &src (Translation $key $ss $q $q $proof) 5000000)))
!(principle:ordered &m Dispatch 0 (done done))
!(principle:ordered &m Dispatch 0 (done))
!(principle:ordered &m Dispatch 0 (step absent))
!(car-atom (principle:ordered &m Dispatch 0 (step done)))
!(car-atom (principle:derive &m Missing 0))
""", "(NotTheProof Equal (Rejected article) (Rejected source) (Rejected article))",
          "(Outside coverage)", "(Outside coverage)", "(Outside coverage)", "Principle", "Outside")
    exact(binary, """
!(include "examples/relay/changed_implementation.metta")
!(let* (((Ready $first) (interface:runner &old &client &before 500000))
        ((Ready $next) (interface:runner &new &client &after 500000))
        ($args (quote ((Refl Nat))))
        ((Judged $k $q $v) (App $first $args))
        ((Judged $kk $qq $w) (App $next $args))
        ((Judged $i $ask $bad) (App $first (quote (zero)))))
   (Results $v $w (car-atom $bad) (App $first (quote ($open))) (App $first bad)
      (interface:runner &new &client &before 500000)
      (interface:runner &new &client junk 500000)))
""", "(Results (Normal Nat zero) (Normal Nat (succ zero)) Rejected OpenQuery "
          "(Outside arguments) ChangedSignature (Outside packet))")
    exact(binary, """
!(import! &self theory)
!(let* (($q (quote (translate zero Nat)))
        ((Derived $theory $goal $proof) (theory:select-shared ExplicitPaths $q 50000))
        ((ByProof $page $call $fields) (theory:open-proof $proof))
        ($tampered (map-atom $fields $v (if (== $v ("Nat")) ("Bool") $v)))
        ($bad (theory:store-proof Shared (quote (ByProof $page $call $tampered)))))
     (Probe (car-atom $proof) (theory:shared-results $q $proof 1)
        (theory:replay ExplicitPaths $goal $bad 50000)
        (theory:replay ExplicitPaths $goal $proof 50000)))
!(theory:open-proof (QDag "invalid"))
!(let* (($q (quote (translate zero Nat)))
        ((Derived $theory $goal (QDag $wire)) (theory:select-shared ExplicitPaths $q 50000)))
   (theory:replay ExplicitPaths $goal (QDag (str:byte-slice $wire 0 80)) 50000))
!(theory:select-shared ExplicitPaths (quote (translate zero (Sort 0))) 50000)
!(theory:select-shared ExplicitPaths (quote (translate $open Nat)) 50000)
!(theory:select-shared ExplicitPaths (quote (translate zero Nat)) 0)
""", "(Probe QDag (Pending output) (Rejected article) (Checked ExplicitPaths))",
          "(Rejected article)", "(Rejected article)", "(Pending selection)", "(Outside open)",
          "(Pending budget)")
    # Reordering named arms is allowed and preserved. Nested uses of
    # identical layout share a single principle in the abstraction.
    exact(binary, """
!(import! &self principle)
!(import-as! &self mathematics math)
!(import! &self interface)
!(bind! &m (math:freeze))
!(bind! &q1 (quote (Has (IndG Nat (Params) (fn v Nat)
    (Cases (Case zero zero) (Case succ (fn k (fn ih (succ ih))))) (Indices) (succ zero)) Nat)))
!(bind! &q2 (quote (Has (IndG Nat (Params) (fn v Nat)
    (Cases (Case succ (fn k (fn ih (succ ih)))) (Case zero zero)) (Indices) (succ zero)) Nat)))
!(bind! &q3 (quote (Has (IndG Nat (Params) (fn v Nat)
    (Cases (Case zero (IndG Nat (Params) (fn v Nat)
    (Cases (Case zero zero) (Case succ (fn k (fn ih (succ ih))))) (Indices) (succ zero))) (Case succ (fn k (fn ih (succ ih))))) (Indices) (succ zero)) Nat)))
!(map-atom (&q1 &q2 &q3) $q
     (let* (($path (interface:translate-one &m $q 500000))
            ((Translation $k $ss $src (Has $t $a) $proof) $path))
         (Control (== $q (Has $t $a)) (size-atom $ss)
           (== $path (interface:replay &m $q $path 500000))
           (type:normal (Ann $a $t)))))
""", "((Control True 1 True (Normal Nat (succ zero))) "
          "(Control True 1 True (Normal Nat (succ zero))) "
          "(Control True 1 True (Normal Nat (succ (succ zero)))))")
    # With no methods at all the subject must still be supplied.
    exact(binary, """
(: Absurd (Inductive 0 (Sort 0) (Constructors)))
!(import! &self principle)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(import! &self interface)

!(car-atom (principle:derive &m Absurd 0))
!(let $q (quote (Has (fn v Absurd (IndG Absurd (Params) (fn i Nat) (Cases) (Indices) v)) (Pi v Absurd Nat)))
   (let $path (interface:translate-one &m $q 500000) (case $path
     (((Translation $k $ss $src $res $proof) (Ok (== $q $res) (== $path (interface:replay &m $q $path 500000))))
      ($bad $bad)))))
""", "Principle", "(Ok True True)")
    print("PASS: generated principles, inline induction, exact scoped transport and replay")


if __name__ == "__main__":
    main()
