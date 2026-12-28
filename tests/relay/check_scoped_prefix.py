"""Named applications: exact beta cuts and their checked reuse after edits."""
import argparse
from pathlib import Path

from check_advisor_prefix import example_parts
from check_principles import exact
from prefix_oracle import to_db
from transport_support import ROOT, S, check, parse_row, run


def advisor(binary):
    row, references = run(binary, example_parts()[0] + """
!(import! &self interface)
!(let* (($p (interface:prefix &v1 &call 2000000))
        ((Prefix $id $ask (Has $u $T) (Using $names $rows $article)) $p)
        ((Prefix $j $call2 (Has $v $B) $proof) (interface:carry-prefix &v1 &v2 &call $p 2000000))
        ((Prefix $k $call3 (Has $w $C) $more) (interface:prefix &v3 &call 2000000))
        ((Prefix $l $call4 (Has $edit $D) $other) (interface:prefix &v1 &call-edit 2000000)))
  (Expected $names $u $T (== $u $v) (== $B $T) (== $C $T) (not (== $D $T)) $w $edit
       (interface:replay-prefix &v2 &call $p 2000000)
       (interface:replay-prefix &v1 &call-edit $p 2000000)
       (interface:carry-prefix &v1 &v3 &call $p 2000000)
       (interface:carry-prefix &v1 &v4 &call $p 2000000)
       (interface:replay-prefix &v1 &call
          (quote (Prefix $id $ask (Has $w $T) (Using $names $rows $article))) 2000000)
       (interface:replay-prefix &v1 &call
          (quote (Prefix $id $ask (Has $u $T) (Using $names () $article))) 2000000)))
!(let $p &method
  (Predictions &res-v1 &res-v3 &res-edit
    (quote (Sigma picked Nat (Sigma score Nat (Id Nat score (App $p picked)))))))
""")
    # Normalize only application spelling and names of bound variables.
    # In particular don't execute the method or simplify the result type.
    _, raw1, raw3, edited, family = parse_row(references)
    label, names, first, domain, *rest = parse_row(row)
    check((label, names) == (S("Expected"), (S("advise"),)), row)
    check(to_db(raw1) == to_db(first) and to_db(family) == to_db(domain), row)
    check(rest[:4] == [S("True")] * 4, row)
    check(to_db(raw3) == to_db(rest[4]) and to_db(edited) == to_db(rest[5]), row)
    check(tuple(rest[6:]) == parse_row("[(ChangedSignature (Rejected source) "
                                     "(Rejected interface) (Outside definitions) "
                                     "(Rejected article) (Rejected interface))]"), row)
    # The result type now recovers the family at the call itself.
    # Check against an independently ascribed cut and try forged readback.
    row, = run(binary, example_parts()[0] + """
!(import! &self interface)
!(bind! &plain
    (let* (($T (advise-type))
           ($rule (quote (fn policy (Pi x Nat Nat) (fn obs Nat
                    (Pair (succ obs) (Pair (App policy (succ obs)) (Refl (App policy (succ obs))))))))))
      (make-mod (quote (: advise (Definition $T $rule)))
                (quote (: reading (Definition Nat zero))) (quote (succ (succ zero))))))
!(let* (($p (interface:prefix &plain &call 2000000))
        ((Prefix $key $q (Has $raw $T) $proof) $p)
        ((App $body $arg) $raw)
        ($safe (quote (App (Ann (Pi obs Nat $T) $body) $arg)))
        ($review (math:reviewer &plain))
        ($lie (quote (Prefix $key $q (Anchored $raw (Has $raw $T)) $proof))))
  (Guard (check-eq $review $T &full $raw) (check-eq $review $T &full $safe)
       (== $p (interface:replay-prefix &plain &call $p 2000000))
       (interface:replay-prefix &plain &call $lie 2000000)
       $raw $safe $T))""")
    label, raw_status, guarded_status, replay, rejected, raw, held, ty = parse_row(row)
    check((label, raw_status, guarded_status, replay, rejected) == parse_row(
        "[(Guard Equal Equal True (Rejected readback))]"), row)
    app, (ann, (pi, nat, _), _), _ = held
    check((app, ann, pi, nat) == tuple(map(S, ["App", "Ann", "Pi", "Nat"])), held)
    check(to_db(raw) == ("App", to_db(held)[1][2], to_db(held)[2]), held)
    check(to_db(ty) == to_db(held)[1][1][2], held)


def carry_between_modules(binary):
    # Reorder unrelated definitions. Compare the narrow proof with
    # one unnecessarily exposing the implementation of bonus.
    exact(binary, example_parts()[0] + """
!(import! &self interface)
!(bind! &bigger (let (Answers ((Declarations $nat $add $bonus $obs $rule)))
    (module:query &v1 (quote (type:declarations)))
    (module:install (quote (Source
        (Record (: extra (Definition Nat zero))) (Record $rule) (Record $obs)
        (Record (: bonus (Definition Nat (succ (succ (succ zero)))))) (Record $add))))))
!(bind! &shut (let (Answers ((Declarations $nat $add $bonus $obs $rule)))
    (module:query &v1 (quote (type:declarations)))
    (module:install (quote (Source (Record $rule)
        (Record (: reading (Opaque Nat zero)))
        (Record (: bonus (Opaque Nat zero))) (Record $add))))))
!(let* (($p (interface:prefix &v1 &call 2000000))
        ($wide (interface:prefix &v1 &call (Using (advise bonus)) 2000000)))
  (Moved (map-atom (&v2 &bigger &shut &v3 &v4) $t
            (let $r (interface:carry-prefix &v1 $t &call $p 2000000)
             (case $r
               (((Prefix $new $q (Has $term $T) $article)
                  (Ok (== $r (interface:replay-prefix $t $q $r 2000000))
                     (== $p (interface:carry-prefix $t &v1 &call $r 2000000))))
                ($bad $r)))))
         (interface:carry-prefix &v1 &bigger &call $wide 2000000)))
""", "(Moved ((Ok True True) (Ok True True) (Ok True True) (Rejected interface) "
          "(Outside definitions)) (Rejected interface))")


def aliases(binary):
    exact(binary, """
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &m (module:install (quote (Source
    (Record (: bias (Definition Nat zero)))
    (Record (: step (Definition (Pi i Nat Nat) (fn i (succ i)))))
    (Record (: alias (Definition (Pi y Nat Nat) (Ref step))))))))
!(bind! &q (quote (Call (Ref alias) ((Ref bias)) ())))
(= (inspect $r)
   (case $r (((Prefix $k $call $answer (Using $names $rows $proof))
                (Result $names $answer (== $r (interface:replay-prefix &m $call $r 900000))))
             ($bad $r))))

!(inspect (interface:prefix &m &q 900000))
!(inspect (interface:prefix &m &q (Using (alias)) 900000))
!(inspect (interface:prefix &m &q (Using (step bias alias)) 900000))
!(inspect (interface:prefix &m (quote (Call (fn f (Pi n Nat Nat) f) ((Ref alias) (Ref bias)) ())) 900000))
!(import! &self reasons)
!(bind! &new (module:install (quote (Source
    (Record (: step (Definition (Pi i Nat Nat) (fn i (succ i)))))
    (Record (: alias (Definition (Pi y Nat Nat) (Ref step))))
    (Record (: bias (Definition Nat (succ zero))))))))
!(let* (($p (interface:prefix &m &q 900000))
        ($r (interface:carry-prefix &m &new &q $p 900000)))
  (car-atom $r))
!(let* (((Ready $w) (reasons:retain &m (Specialize &q) 900000))
        ((Yield $first $c) (App $w Next))
        ((Revised $kept $lost $q1) (App $c (At &new 900000))))
   (After $kept $lost (App $q1 View)))
""", "(Result (step alias) (Has (succ (Ref bias)) Nat) True)", "(Pending selection)",
          "(Result (bias step alias) (Has (succ (Ref bias)) Nat) True)",
          "(Result (step alias) (Has (succ (Ref bias)) Nat) True)", "Prefix",
          "(After (Kept ((step alias))) (Lost ()) (Frontier (Known ((step alias))) "
          "(Unresolved ()) (Next (Without (step)))))")


def dependencies(binary):
    exact(binary, """
(: Scalar (Definition (Sort 0) Nat))
(: choose (Definition (Pi x Nat Nat) (fn x (Ann (Ref Scalar) x))))
(: frozen (Opaque Nat zero))
!(type:uses (App (Ref choose) zero) Infer (Opening () (Without ())))
!(type:uses (App (Ref choose) zero) Infer (Opening (choose) (Without ())))
!(type:uses (App (Ref choose) zero) Infer (Opening (choose) (Without (Scalar))))
!(type:uses (Refl (Ref Scalar)) Infer (Opening () (Without ())))
!(type:uses (Refl (Ref Scalar)) (Id (Sort 0) Nat Nat))
!(type:uses zero Infer (Opening (frozen) (Without ())))
!(type:uses zero Infer (Opening (choose) (Without (choose))))
!(type:uses zero Infer (Opening (choose choose) (Without ())))
!(type:uses zero Infer (Opening (unknown) (Without ())))
!(type:uses zero Infer (Opening () (Without ())))
!(type:normal (Ref choose zero))
""", "(Uses ())", "(Uses (Scalar choose))",
          "(Residual body-check (type:uses (App (Ref choose) zero) Infer (Opening (choose) (Without (Scalar)))))",
          "(Uses ())", "(Uses (Scalar))",
          "(Residual opaque-definition (type:uses zero Infer (Opening (frozen) (Without ()))))",
          "(Residual excluded-opening (type:uses zero Infer (Opening (choose) (Without (choose)))))",
          "(Residual duplicate-opening (type:uses zero Infer (Opening (choose choose) (Without ()))))",
          "(Residual unknown-definition (type:uses zero Infer (Opening (unknown) (Without ()))))",
          "(Uses ())", "(Normal Nat zero)")
    exact(binary, """
!(import! &self interface)
!(import-as! &self mathematics math)
(: Scalar (Definition (Sort 0) Nat))
(: p (Opaque (Id (Ref Scalar) zero zero) (Refl zero)))
(: choose (Definition (Pi y (Id (Ref Scalar) zero zero) Nat) (fn y zero)))
!(bind! &m (math:freeze))
!(bind! &q (quote (Call (fn y Nat (Pair y (Ref p))) (zero) ())))
(= (inspect $r)
   (case $r (((Prefix $k $call $answer (Using $names $rows $proof))
                (Result $names $answer (== $r (interface:replay-prefix &m $call $r 900000))))
             ($bad $r))))

!(type:uses (App (fn y Nat (Pair y (Ref p))) zero) Infer (Opening () (Without ())))
!(inspect (interface:prefix &m &q 900000))
!(inspect (interface:prefix &m &q (Using (Scalar)) 900000))
""", "(Uses (Scalar))", *["(Result (Scalar) (Has (Pair zero (Ref p)) "
          "(Sigma Nat (Id (Ref Scalar) zero zero))) True)"] * 2)
    for declaration, term, ty, uses in (
        ("(Pi x (Ref Scalar) (Ref Scalar)) (fn x x)", "zero", "(Ref Scalar)", "(Uses (Scalar))"),
        ("(Pi x Nat Nat) (fn x (Ann (Ref Scalar) x))", "(Ann (Ref Scalar) zero)", "Nat", "(Uses ())"),
    ):
        source = f"""
!(import! &self interface)
!(import-as! &self mathematics math)
(: Scalar (Definition (Sort 0) Nat))
(: ident (Definition {declaration}))
!(bind! &m (math:freeze))
!(bind! &q (quote (Call (Ref ident) (zero) ())))
(= (inspect $r)
   (case $r (((Prefix $k $call $answer (Using $names $rows $proof))
                (Result $names $answer (== $r (interface:replay-prefix &m $call $r 900000))))
             ($bad $r))))

!(inspect (interface:prefix &m &q 900000))
!(inspect (interface:prefix &m &q (Using (ident Scalar)) 900000))
!(type:uses (App (Ref ident) zero) Nat)
"""
        result = f"(Result (ident Scalar) (Has {term} {ty}) True)"
        exact(binary, source, result, result, uses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    dependencies(binary)
    aliases(binary)
    advisor(binary)
    carry_between_modules(binary)
    print("PASS: named prefix replay, signature edits, exclusions and dependent result recovery")


if __name__ == "__main__":
    main()
