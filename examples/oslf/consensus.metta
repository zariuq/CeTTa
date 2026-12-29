; Relay receives a definition and a membership table as ordinary module
; texts. The two independent readings give membership and common voters.
; The proof must use actual members of both groups at each ordered pair.
!(import! &self oslf)
!(import! &self fs)
!(import! &self system)
!(import! &self str)
!(import! &self nat)
!(import-as! &self "fibres.metta" finite)

!(bind! &model (let* (($spec (fs:read-text &spec)) ($family (fs:read-text &family)))
                   (quote (("Consensus.module" $spec) ("Quorums.module" $family)))))
!(bind! &stage (str:concat (system:arg 0) ""))
!(bind! &faults (parse (str:concat (system:arg 1) "")))
!(bind! &signature (oslf:image &model &stage ()))
!(bind! &voters (finite:points &signature "Voter" "v"))
!(bind! &groups (finite:points &signature "Group" "q"))

(= (observations $goal $file)
   (let* (($receipt (case (fs:exists $file)
                      ((True (fs:read-text $file))
                       ($_ (oslf:evidence &model &stage $goal "" 1 ())))))
          ($status (oslf:replay &model &stage $goal "" $receipt ())))
     (finite:checked $receipt $status)))

!(bind! &membership (observations "(everyOf Group (box (typed Voter)))" &members))
!(bind! &pairs (observations "(everyOf PairSort (box (typed Voter)))" &common))

(= (proof-name $q $v)
   (str:string->symbol (format-args "member_{}_{}" ($q $v))))

(= (member-cases $membership)
   (foldl-atom &groups (Constructors) $clauses (Point $name $q $_)
     (let $people (finite:targets $membership ($name) &voters)
       (union-atom $clauses (map-atom $people (Point $_v $v $_n)
          (let $m (proof-name $q $v) (quote ($m (Member $q $v)))))))))

!(bind! &declared
  (if (or (== &membership Unverified) (== &pairs Unverified)) Withheld
   (let* (($v (finite:constructors Voter &voters))
         ($q (finite:constructors Quorum &groups))
         ($m (member-cases &membership))
         ($order (finite:enumerate &voters))
         ($_v (add-atom &self (quote (: Voter (Inductive 0 (Sort 0) $v)))))
         ($_q (add-atom &self (quote (: Quorum (Inductive 0 (Sort 0) $q)))))
         ($_m (add-atom &self (quote (: Member (Inductive 0 (Pi q Quorum (Pi v Voter (Sort 0))) $m)))))
         ($_i (add-atom &self (quote (: ordinal (Definition (Pi v Voter Nat)
                  (fn v (IndG Voter (Params) (fn w Nat) $order (Indices) v))))))))
    Ready)))

; The module supplies exactly the finite voter and quorum types,
; membership steps and the ordinal number of each voter.
; A bound holds when its upper index is its lower index plus a gap.
(: addNat (Definition (Pi x Nat (Pi n Nat Nat))
  (fn x (fn n (IndG Nat (Params) (fn m Nat)
     (Cases (Case zero x) (Case succ (fn m (fn total (succ total)))))
     (Indices) n)))))

(: Bound (Inductive 1 (Pi l Nat (Pi r Nat (Sort 0)))
  (Constructors (byGap (Pi l Nat (Pi n Nat (Bound l (Ref addNat l n))))))))

; Covered x y b n carries n strictly increasing common voters at or above b.
(: Covered (Inductive 0 (Pi x Quorum (Pi y Quorum (Pi b Nat (Pi n Nat (Sort 0)))))
  (Constructors
    (endCover (Pi x Quorum (Pi y Quorum (Pi b Nat (Covered x y b zero)))))
    (addCover (Pi x Quorum (Pi y Quorum (Pi b Nat (Pi v Voter (Pi n Nat
      (Pi o (Bound b (Ref ordinal v)) (Pi l (Member x v) (Pi r (Member y v)
      (Pi rest (Covered x y (succ (Ref ordinal v)) n) (Covered x y b (succ n)))))))))))))))

; The same ordered list, with one proof of a predicate at each member.
(: Marked (Inductive 1
  (Pi P (Pi v Voter (Sort 0)) (Pi b Nat (Pi n Nat (Sort 0))))
  (Constructors
    (noneMarked (Pi P (Pi v Voter (Sort 0)) (Pi b Nat (Marked P b zero))))
    (moreMarked (Pi P (Pi v Voter (Sort 0))
      (Pi b Nat (Pi v Voter (Pi n Nat (Pi o (Bound b (Ref ordinal v))
        (Pi hit (App P v) (Pi rest (Marked P (succ (Ref ordinal v)) n) (Marked P b (succ n)))))))))))))

; Map an overlap witness to a list of the same length. At every step the
; two membership proofs supply exactly the arguments of the given function.
(: markOverlap (Definition
  (Pi P (Pi v Voter (Sort 0))
    (Pi x Quorum (Pi y Quorum (Pi b Nat (Pi n Nat (Pi cover (Covered x y b n)
      (Pi both (Pi v Voter (Pi l (Member x v) (Pi r (Member y v) (App P v))))
          (Marked P b n))))))))
  (fn P (fn x (fn y (fn b (fn n (fn cover
    (IndG Covered (Params)
      (fn p (fn q (fn low (fn width (fn h
        (Pi both (Pi v Voter (Pi l (Member p v) (Pi r (Member q v) (App P v))))
            (Marked P low width)))))))
      (Cases
        (Case endCover (fn p (fn q (fn low (fn both (noneMarked P low))))))
        (Case addCover (fn p (fn q (fn low (fn v (fn k (fn order (fn left (fn right
          (fn tail (fn ih (fn both
            (moreMarked P low v k order (App (App (App both v) left) right)
                        (App ih both)))))))))))))))
      (Indices x y b n) cover)))))))))

(: Void (Inductive 0 (Sort 0) (Constructors)))

; A fault allowance rules out every increasing list of n+1 faulty voters.
(: AtMost (Definition
  (Pi fault (Pi v Voter (Sort 0)) (Pi n Nat (Sort 0)))
  (fn fault (fn n (Pi excess (Marked fault zero (succ n)) Void)))))

(: Signed (Definition
  (Pi support (Pi v Voter (Sort 0)) (Pi q Quorum (Sort 0)))
  (fn support (fn q (Pi v Voter (Pi p (Member q v) (App support v)))))))

; For any two votes that only a faulty voter can cast together, two
; quorums cannot both certify them if the fault bound holds.
(: Agreement (Definition
  (Pi n Nat (Sort 1))
  (fn n (Pi fault (Pi v Voter (Sort 0)) (Pi bound (Ref AtMost fault n)
    (Pi L (Pi v Voter (Sort 0)) (Pi R (Pi v Voter (Sort 0))
      (Pi conflict (Pi v Voter (Pi l (App L v) (Pi r (App R v) (App fault v))))
        (Pi x Quorum (Pi y Quorum
          (Pi a (Ref Signed L x) (Pi b (Ref Signed R y) Void))))))))))))

(: excludeConflict (Definition
  (Pi n Nat (Pi overlap (Pi x Quorum (Pi y Quorum (Covered x y zero (succ n))))
                (Ref Agreement n)))
  (fn n (fn overlap (fn fault (fn bound (fn L (fn R (fn conflict
    (fn x (fn y (fn a (fn b
      (App bound
        (Ref markOverlap fault x y zero (succ n) (App (App overlap x) y)
          (fn v (fn l (fn r
            (App (App (App conflict v) (App (App a v) l)) (App (App b v) r))))))))))))))))))))

; A row is indexed by the two actual groups. Its candidates are sorted
; by declaration position, so a repeated proof can never raise the count.
(= (cells $rows)
   (map-atom &groups (Point $left $i $_u)
     (map-atom &groups (Point $right $j $_v)
       (let $people (finite:targets $rows ("Pair" ($left) ($right)) &voters)
         (Cell $i $j $people)))))

(= (minimum-overlap $cells)
   (foldl-atom $cells (size-atom &voters) $least $row
     (foldl-atom $row $least $low (Cell $_a $_b $vs)
       (let $n (size-atom $vs) (if (< $n $low) $n $low)))))

(= (take-witnesses $n $choices)
   (foldl-atom $choices () $acc $v
     (if (< (size-atom $acc) $n) (union-atom $acc (cons-atom $v ())) $acc)))

(= (covered $x $y $b $vs)
   (if (== $vs ()) (quote (endCover $x $y $b))
     (let* (((Point $_ $v $index) (car-atom $vs))
            ($left (proof-name $x $v))
            ($right (proof-name $y $v))
            ($tail (cdr-atom $vs))
            ($n (size-atom $tail))
            ($gap (- $index $b))
            ($next (covered $x $y (+ $index 1) $tail)))
       (quote (addCover $x $y $b $v $n (byGap $b $gap) $left $right $next)))))

(= (line $q $row $n)
   (let $entries (map-atom $row (Cell $x $y $people)
                    (let $t (covered $x $y 0 (take-witnesses (+ $n 1) $people))
                      (quote (Case $y $t))))
     (let $cases (cons-atom Cases $entries)
       (quote (Case $q (fn y (IndG Quorum (Params)
                (fn b (Covered $q b zero (succ $n))) $cases (Indices) y)))))))

(= (agreement-proof $cells $n)
   (let* (($fields (map-atom $cells $row
             (let (Cell $x $_y $_p) (car-atom $row) (line $x $row $n))))
          ($cases (cons-atom Cases $fields)))
     (quote (fn x (IndG Quorum (Params)
            (fn a (Pi y Quorum (Covered a y zero (succ $n)))) $cases (Indices) x)))))

(= (check-agreement $n $proof)
   (let* (($term (quote (App (Ref excludeConflict $n) $proof)))
          ($goal (quote (Ref Agreement $n))))
     (car-atom (type:check $term $goal))))

(= (valid-family $n)
   (if (nat:integer? $n)
       (and (>= $n 0) (and (<= $n (size-atom &voters))
            (and (> (size-atom &groups) 0) (> (size-atom &voters) 0))))
       False))

; An optional proof is data for the checker. The types, the ordinals
; and all membership constructors still come from the supplied model.
(= (propose $matrix $n)
   (case (fs:exists &witness)
     ((True (parse (fs:read-text &witness)))
      ($_ (agreement-proof $matrix $n)))))

!(if (and (== &declared Ready) (valid-family &faults))
     (let* (($matrix (cells &pairs))
            ($proof (propose $matrix &faults))
            ($result (check-agreement &faults $proof)))
       (case (system:args)
         ((($_stage $_f print) (Proposal $proof))
          (($_stage $_f) (Result (minimum-overlap $matrix) $result))
          ($_ InvalidRequest))))
     InvalidFamily)
