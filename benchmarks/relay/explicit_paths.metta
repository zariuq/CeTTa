; Check proofs under binders, including distinct proofs of one conclusion.
; Run with --lang relay. Each row gives the operation, the expected number
; of proofs and the inputs supplied to the source judgment.
!(import! &self theory)
!(import! &self article)

(= (arguments)
   (let $one (quote (AfterRow FirstRow))
     (quote
       ((prefix 1 (specialize (App (App (fn x (fn y (Pair x y))) zero) True) $one $one))
        (mixed 1 (has (App (App (fn x Nat (fn y (Pair x y))) zero) True)))
        (bare 1 (computes (App (fn x (Refl x)) zero)))
        (function 1 (rises (Pi n Nat (Sort 0)) (Pi n Nat (Sort 1))))
        (first 1 (rises (Sigma i (Sort 0) Nat) (Sigma i (Sort 1) Nat)))
        (second 1 (rises (Sigma i Nat (Sort 0)) (Sigma i Nat (Sort 1))))))))

; A is a small path. A family P expects a path at the next level B.
; The occurrence in the type of the result must move with the argument.
(= (families $A $B)
   (let $family (quote (Pi q $B (Sort 0)))
     (quote
       ((call 1 (translate
          (fn p $A (fn P $family (fn f (Pi q $B (App P q)) (App f p))))
          (Pi p $A (Pi P $family (Pi f (Pi q $B (App P q)) (App P p))))))
        (domain 1 (translate
          (fn p $A (fn P $family (fn z (App P p) z)))
          (Pi p $A (Pi P $family (Pi z (App P p) (App P p))))))
        (endpoint 3 (translate (fn p $A (Refl p)) (Pi p $A (Id $B p p))))
        (dependent 1 (translate
          (fn p $A (fn P $family (fn z (App P p) (Pair z (Refl z)))))
          (Pi p $A (Pi P $family (Pi z (App P p) (Sigma w (App P p) (Id (App P p) w z)))))))
        (pair 4 (translate (fn p $A (Pair p (Refl p))) (Pi p $A (Sigma q $B (Id $B q p)))))
        (same-goal 2 (translate (fn p $A p) (Pi p $A $B)))))))

(= (insertions $A $B)
   (let* (($C (quote (Id (Sort 2) Nat Nat)))
          ($method (quote (App (fn X (Sort 0) (Pi p (Id (Sort 0) X X) (Id (Sort 1) X X))) Nat))))
     (quote
       ((field 1 (elaborate (fn p $A (Pair zero p)) (Pi p $A (Sigma z Nat $B))))
        (both 1 (elaborate (fn p $A (App (fn a $B (Ann $C a)) p)) (Pi p $A $C)))
        (method 1 (elaborate (Ann $method (fn p p)) (Pi p $A $B)))
        (left 1 (elaborate (fn p $A (Fst (Pair (Ann $B p) zero))) (Pi p $A $B)))
        (right 1 (elaborate (fn p $A (Snd (Pair zero (Ann $B p)))) (Pi p $A $B)))
        (ascription 1 (elaborate (fn p $A (Ann (App (fn q $B Nat) p) zero)) (Pi p $A Nat)))
        (witness 1 (rebuild Here (fn p $A (Refl (Ann $B p)))))))))

; A neutral function and its eta expansion test comparison underneath
; a projection. The successor has two proofs with the same statement.
(= (comparisons)
   (let* (($F (quote (Pi i Nat Nat)))
          ($P (quote (Pi g $F (Sigma i Nat Bool))))
          ($T (quote (Pi g $F (Sigma i (Sort 0) (Sort 0))))))
     (quote
       ((identity 1 (checks (fn f $F (fn p (Id $F f f) p))
                            (Pi f $F (Pi p (Id $F f f) (Id $F (fn x Nat (App f x)) f)))))
        (value 1 (agrees (Pi f $F (Pi h $P Bool))
            (fn f $F (fn h $P (Snd (App h f))))
            (fn f $F (fn h $P (Snd (App h (fn i Nat (App f i))))))))
        (carrier 1 (agrees (Pi f $F (Pi h $T (Sort 0)))
            (fn f $F (fn h $T (Code (Fst (App h f)))))
            (fn f $F (fn h $T (Code (Fst (App h (fn i Nat (App f i)))))))))
        (successor 2 (joins (succ (Ann Nat zero)) (succ zero)))))))

(= (questions)
   (let* (($A (quote (Id (Sort 0) Nat Nat))) ($B (quote (Id (Sort 1) Nat Nat))))
     (union-atom (arguments) (union-atom (families $A $B)
        (union-atom (insertions $A $B) (comparisons))))))

(= (certificates $q)
   (collapse
     (case (theory:propose ExplicitPaths $q 500000)
       (((Derived ExplicitPaths $claim $proof)
          (article:export ExplicitPaths $claim $proof 500000))
        ($bad $bad)))))

; The first term follows the proof, and also the stage for rebuild.
(= (change-input $statement)
   (let $i (if (== (car-atom $statement) rebuild) 3 2)
     (map-atom (range-atom 0 (size-atom $statement)) $pos
        (if (== $i $pos) Bool (index-atom $statement $pos)))))

; Recover every output from the proof alone. A changed input of the
; same grammatical sort must fail with that proof.
(= (check-path (Certified ExplicitPathsProofs $statement))
   (let* ((($op $args) (decons-atom $statement))
          ($proof (car-atom $args))
          ($changed (change-input $statement)))
      (and (== (theory:infer ExplicitPathsProofs (quote ($op $proof)) 500000)
               (quote (Inferred ExplicitPathsProofs $statement)))
           (== (theory:check ExplicitPathsProofs $changed 500000) (NotDerived ExplicitPathsProofs)))))

(= (run-paths)
   (map-atom (questions) ($name $n $q)
      (let $rows (certificates $q)
        (if (and (== (size-atom $rows) $n)
              (foldl-atom $rows True $ok $c (and $ok (check-path $c))))
            $n (Mismatch $name (size-atom $rows))))))

!(run-paths)
