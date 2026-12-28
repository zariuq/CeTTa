"""Induction computations under local assumptions, in both directions."""
import argparse
from pathlib import Path

from transport_support import ROOT, S, check, parse_row, run
from check_principles import PRELUDE, DISPATCH, PROGRAM, exact, expected

WORKED = ROOT / "examples/relay/scoped_equations.metta"
REPLIES = (ROOT / "examples/relay/reply_depth.metta").read_text().split("(= (recheck-at", 1)[0]
TRAIL = PROGRAM.read_text().split("(: Trail", 1)[1].split("!(bind!", 1)[0]
TRAIL = "(: Trail" + TRAIL
NAT = """(quote (Has (Refl (succ zero)) (Id Nat (IndG Nat (Params) (fn i Nat) (Cases (Case zero zero) (Case succ (fn k (fn h (succ h))))) (Indices) (succ zero)) (succ zero))))"""
STEP = """(quote (Has (fn p (Id (Sort 0) Nat Nat) (Refl (succ (succ (succ (succ zero)))))) (Pi p (Id (Sort 0) Nat Nat) (Id Nat (IndG Dispatch (Params Nat)
      (fn u (fn d Nat))
      (Cases
        (Case done (fn u (fn res res)))
        (Case step (fn u (fn key (fn br (fn ih (succ (App ih key))))))))
      (Indices p)
      (step Nat p (succ zero)
        (fn k Nat (step Nat p (succ k) (fn m Nat (done Nat p m)))))) (succ (succ (succ (succ zero))))))))"""
WALK = """(quote (Has (fn n Nat (Refl (succ n))) (Pi n Nat (Id Nat (IndG Trail (Params Nat) (fn i (fn t Nat))
    (Cases
      (Case begin (fn x x))
      (Case follow (fn pair (fn ih (succ ih))))
      (Case fork (fn i (fn both (fn ih (Snd ih)))))
      (Case chain (fn choose (fn ih (App ih n)))))
    (Indices zero)
    (chain Nat (fn k Nat (Pair zero
      (fork Nat zero (Pair (begin Nat zero)
          (follow Nat (Pair zero (begin Nat k))))))))) (succ n)))))"""


def examples(binary):
    exact(binary, WORKED,
          "((Equation leaf Equal) (Equation fork Equal))",
          "(At Under (Replayed True) (Unchanged True) (ReflOf (Chain 4 (Bound 0))))",
          "(At Under (Replayed True) (Unchanged True) "
          "(ReflOf (Chain 1 (NeutralIndG (Leaf IndG) (Leaf Reply) (Bound 0)))))",
          "((Refl (succ (succ (succ (succ zero))))) (Refl (succ (succ (succ (succ (succ zero)))))))",
          "(InstanceAt (zero) (Refl (succ (succ (succ (succ zero))))) IndG IndG)")
    exact(binary, REPLIES + PRELUDE + """
!(bind! &id-proof (interface:translate-one &m &law 3000000))
!(let* (((Translation $key $slots $src $res $proof) &id-proof)
        ((Translation $kk $other $q $r $bad) (interface:translate-one &m &neutral 3000000)))
     (Control (interface:replay &m &neutral &id-proof 3000000)
       (interface:replay &m &neutral (Translation $kk $other $q $r $proof) 3000000)
       (interface:replay &m &law (Translation $key $slots $src $res $bad) 3000000)
       (interface:replay &m &law &id-proof 0)))
!(let (Translations (Selections $k) $rows) (interface:batch &m (&law &neutral &law) 3000000)
     (Batch $k (map-atom $rows $row (car-atom $row)) (== (index-atom $rows 2) &id-proof)))
""", "(Control (Rejected source) (Rejected article) (Rejected article) (Pending budget))",
          "(Batch 2 (Translation Translation Translation) True)")
    exact(binary, """
!(import! &self theory)
!(bind! &rs (quote (Row (AtIndices FirstRow (Accept (fn r (Pair (App r zero) zero)))) EndRows)))
!(let* (($rows &rs)
         ($book (quote (Operation $rows (fn f (Parameter (fn g EmptyInterface))))))
         ($proof (quote (fn f (Pi n Nat Nat) (fn g (Pi n Nat Nat) (Refl zero)))))
         ($local (quote (Pi f (Pi n Nat Nat) (Pi g (Pi n Nat Nat) (Id Nat (App f zero) zero)))))
         ($other (quote (Pi f (Pi n Nat Nat) (Pi g (Pi n Nat Nat) (Id Nat (App g zero) zero)))))
         ($good (quote (under $book $proof $local $proof $local)))
         ($bad (quote (under $book $proof $other $proof $other)))
         ($p (theory:article (theory:derive ScopedEquations $good 400000))))
      (Isolation (theory:replay ScopedEquations $good $p 400000)
                 (theory:check ScopedEquations $bad 400000)
                 (theory:replay ScopedEquations $bad $p 400000)
                 (theory:check ExplicitPaths (quote (checks $proof $local)) 400000)))
""", "(Isolation (Checked ScopedEquations) (NotDerived ScopedEquations) "
          "(Rejected article) (NotDerived ExplicitPaths))")


def computed(binary, setup, request, changed=False):
    # Compare the unreduced source and destination, not just normal forms.
    code = setup + PRELUDE + f"""
!(bind! &req {request})
!(let* (((Abstract $key $ss $view) (interface:abstract &m &req))
        ($packet (interface:translate-one &m &req 4000000))
        ((Translation $sig $slots $src $dst $proof) $packet))
    (Result (car-atom $view) (== $key $sig) (== $slots $ss)
       (== &req $src) (== $packet (interface:replay &m &req $packet 4000000)) $src $dst))
"""
    line, = run(binary, code)
    row = parse_row(line)
    check(row[:6] == (S("Result"), S("Under"), *(S("True"),) * 4), row)
    src, dst = row[6:]
    if changed:
        check(src != dst and expected(src) == dst, (expected(src), dst))
    else:
        check(src == dst, (src, dst))


def instances(binary):
    exact(binary, REPLIES + PRELUDE + """
!(let* (((Prepared $packet $make $run) (interface:plan &m &law 3000000))
        ($args (quote ((succ zero))))
        ((Instance $key $xs $src (Has $t $T)) (App $make $args))
        ((Judged $id $ask (Normal $B $value)) (App $run $args)))
   (Local (== $id $key) (== $value $t) (== $B $T)
     (== $packet (interface:replay &m &law $packet 3000000))
     (interface:instances &m &law (quote (Prepared bogus forged junk)) 3000000)))
""", "(Local True True False True (Outside packet))")
    exact(binary, PRELUDE + """
!(bind! &req (quote (Has (fn x Nat (fn y (Id Nat x x) zero)) (Pi x Nat (Pi y (Id Nat x x) Nat)))))
!(let* (($path (interface:translate-one &m &req 500000))
        ((Ready $f) (interface:instances &m &req $path 500000)))
   (map-atom (quote ((zero) (zero (Refl zero)) ((succ zero) (Refl zero)) (True (Refl True)))) $args
        (let $r (App $f $args) (case $r (((Instance $id $inputs $src $dst) $dst) ($bad (car-atom $bad)))))))
""", "((Has (Lam (Id Nat zero zero) zero) (Pi (Id Nat zero zero) Nat)) "
          "(Has zero Nat) ArgumentRefused ArgumentRefused)")
    exact(binary, DISPATCH + PRELUDE + f"""
!(bind! &req {STEP})
!(let* (($path (interface:translate-one &m &req 4000000))
        ((Ready $make) (interface:instances &m &req $path 4000000))
        ((Instance $id $args (Has $t $T) (Has $u $U)) (App $make (quote ((Refl Nat))))))
   (Computed (== $t $u) (== $T $U) (car-atom (index-atom $T 2))
         (type:normal (Ann $U $u))))
""", "(Computed True False IndG (Normal (Id Nat (succ (succ (succ (succ zero)))) "
          "(succ (succ (succ (succ zero))))) (Refl (succ (succ (succ (succ zero)))))))")


def focus(binary):
    # All four methods are checked, but only tag3 is eliminated. A
    # binder spelling tag1 does not introduce another constructor.
    program = """(: Sum (Inductive 0 (Sort 0) (Constructors (tag0 Sum) (tag1 Sum) (tag2 Sum) (tag3 Sum))))
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &q (quote (Has (Refl zero) (Id Nat (IndG Sum (Params) (fn tag1 Nat) (Cases (Case tag0 (succ zero)) (Case tag1 (succ zero)) (Case tag2 (succ zero)) (Case tag3 zero)) (Indices) tag3) zero))))
!(let (Abstract $key $ss (Under $book $v $t)) (interface:abstract &m &q) $book)
"""
    book, = run(binary, program)
    check(book.count("(Operation ") == 1 and book.count("(Row ") == 1, book)
    # Both proof strategies are valid, but they have different premises.
    exact(binary, program.split("!(let (Abstract", 1)[0] + """
!(let* (($path (interface:translate-one &m &q 3000000))
     ((Translation $k $ss $s $t (Focused $proof)) $path))
  (At (== $s $t) (== (interface:replay &m &q $path 3000000) $path)
    (interface:replay &m &q (Translation $k $ss $s $t $proof) 3000000)))
!(let* (($path (interface:translate-one &m &q All 3000000))
     ((Translation $k $ss $s $t $proof) $path))
  (Whole (== $s $t) (== (interface:replay &m &q $path 3000000) $path)
   (interface:replay &m &q (Translation $k $ss $s $t (Focused $proof)) 3000000)))
!(let $p (interface:translate &m &q 3000000)
    (Enumerated (car-atom $p) (== $p (interface:replay &m &q $p 3000000))))
""", "(At True True (Rejected article))", "(Whole True True (Rejected article))",
          "(Enumerated Translation True)")

    for bad in (program.replace("(Case tag0 (succ zero))", "(Case tag0 True)"),
                program.replace("(Case tag3 zero)", "(Case tag3 (succ zero))"),
                program.replace("(Case tag2 (succ zero))", "(Case tag0 (succ zero))")):
        exact(binary, bad.split("!(let (Abstract", 1)[0] +
              "!(car-atom (interface:translate-one &m &q 3000000))", "SourceRefused")

    # A constructor produced by a method can be the subject of the
    # next elimination. A selector looking only at immediate subjects
    # leaves the outer computation stuck.
    nested = """(IndG Sum (Params) (fn s Sum)
       (Cases (Case tag0 tag3) (Case tag1 tag3) (Case tag2 tag3) (Case tag3 tag3))
       (Indices) tag0)"""
    layered = program.replace("(Indices) tag3", f"(Indices) {nested}")
    rows = run(binary, layered + """
!(let $p (interface:translate-one &m &q 3000000)
    (Replay (car-atom $p) (== $p (interface:replay &m &q $p 3000000))))
""")
    check(len(rows) == 2 and rows[0].count("(Row ") == 2 and
          rows[1] == "[(Replay Translation True)]", rows)


def written_motive(binary):
    # Check the authored rule separately from the native source gate.
    source = """!(import! &self interface)
!(import! &self theory)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &q (quote (Has
          (fn x Nat (fn y Nat (fn q (Id Nat x y)
            (J Nat x (fn z Nat (fn r (Id Nat x z) (Id Nat (succ x) (succ z)))) (Refl (succ x)) y q))))
          (Pi x Nat (Pi y Nat (Pi q (Id Nat x y) (Id Nat (succ x) (succ y))))))))
!(let (Has $t $a) &q (theory:check ExplicitPaths (quote (checks $t $a)) 400000))
!(let $p (interface:translate-one &m &q 500000) (case $p
  (((Translation $k $ss $s $t $proof) (Ok (== $s $t) (== $p (interface:replay &m &q $p 500000))))
   ($o (car-atom $o)))))"""
    for q in (source, source.replace("(fn z Nat", "(fn z"),
              source.replace("(fn r (Id Nat x z)", "(fn r")):
        exact(binary, q, "(Checked ExplicitPaths)", "(Ok True True)")
    for q in (source.replace("(fn z Nat", "(fn z Bool"),
              source.replace("(fn r (Id Nat x z)", "(fn r (Id Nat z x)")):
        exact(binary, q, "(NotDerived ExplicitPaths)", "SourceRefused")


def implementations(binary):
    # The new implementation gives the same answer at zero, but is
    # a different function. Only type-only uses can ignore that edit.
    exact(binary, """
!(import! &self interface)
!(bind! &d (quote (Record (: small (Definition Nat zero)))))
!(bind! &op (quote (Record (: use (Definition (Pi x Nat Nat) (fn x (succ (Ref small))))))))
!(bind! &m (module:install (Source &d &op)))
!(bind! &copy (module:install (Source &d (Record (: spare (Definition Nat zero))) &op)))
!(bind! &changed (module:install (Source &d
  (Record (: use (Definition (Pi x Nat Nat) (fn x (succ x))))))))
!(bind! &next (module:install (Source (Record (: small (Definition Nat (succ zero)))) &op)))
!(bind! &hidden (module:install (Source (Record (: small (Opaque Nat zero))) &op)))
!(bind! &q (quote (Has (Refl (succ zero)) (Id Nat (Ref use zero) (succ zero)))))
!(bind! &proof (interface:translate-one &m &q 500000))
!(let (Translation $k $ss $s $t $p) &proof
    (Before (map-atom $ss (Slot $n $mode $type) $n)
       (== $s $t) (== $s &q) (== &proof (interface:replay &m &q &proof 500000))))
!(car-atom (interface:carry &m &copy &q &proof 500000))
!(interface:carry &m &changed &q &proof 500000)
!(car-atom (interface:translate-one &changed &q 500000))
!(car-atom (interface:carry &m &next &q &proof 500000))
!(car-atom (interface:translate-one &hidden &q 500000))
!(let (Abstract $k $ss $p) (interface:abstract &m (quote (Has (Ref use zero) Nat)))
    (ByType (map-atom $ss (Slot $n $mode $type) ($n $mode)) (car-atom $p)))
""", "(Before (small use) True True True)", "Translation", "(Rejected source)",
          "Translation", "SourceRefused", "SourceRefused", "(ByType ((use Definition)) Has)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    examples(binary)
    focus(binary)
    written_motive(binary)
    implementations(binary)
    instances(binary)
    computed(binary, "", NAT)
    computed(binary, "", NAT.replace("(Case zero zero) (Case succ (fn k (fn h (succ h))))",
                                     "(Case succ (fn k (fn h (succ h)))) (Case zero zero)"))
    computed(binary, DISPATCH, STEP, changed=True)
    computed(binary, TRAIL, WALK)
    print("PASS: local constructor computation, open indices, transported proofs, isolation and replay")


if __name__ == "__main__":
    main()
