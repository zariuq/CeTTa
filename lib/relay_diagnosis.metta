!(import! &self level)
!(import! &self inspect)
!(import! &self effects (AskFor Choose Fail Program Return))

; A bit is an observation at a particular instrument.
(: ReadingBit (Inductive 0 (Pi q Nat (Sort 0))
   (Constructors (dark (Pi q Nat (ReadingBit q)))
                 (bright (Pi q Nat (ReadingBit q))))))
(: Investigation (Definition (Sort 0) (Program Nat (fn i (ReadingBit i)) Nat)))

(: testBit (Definition
  (Pi q Nat (Pi a (Ref Investigation) (Pi b (Ref Investigation) (Ref Investigation))))
  (fn q (fn a (fn b
    (AskFor Nat (fn i (ReadingBit i)) Nat q
       (fn r (IndG ReadingBit (Params) (fn i (fn x (Ref Investigation)))
         (Cases (Case dark (fn i a)) (Case bright (fn i b))) (Indices q) r))))))))

; A row is one possible world, a column one binary instrument. Every
; retained split must solve BOTH possible results within the bound.
; Combine choices at their own site instead of distributing them
; across the siblings of earlier questions.
(= (diagnose:design $rows $bound)
   (case (diagnose:validate $rows $bound)
     (((Columns $n) (diagnose:solve $rows (range-atom 0 (size-atom $rows)) (range-atom 0 $n) $bound))
      ($bad $bad))))

(= (diagnose:validate $rows $bound)
   (if (and (level:natural $bound) (== (get-metatype $rows) Expression))
       (if (== $rows ()) NoCandidates
          (let $first (car-atom $rows)
            (if (== (get-metatype $first) Expression)
                (diagnose:matrix $rows (size-atom $first))
                BadMatrix)))
       BadInput))

(= (diagnose:matrix $rows $n)
   (if (foldl-atom $rows True $ok $row
         (if (== (get-metatype $row) Expression)
             (and $ok (and (== (size-atom $row) $n)
               (foldl-atom $row True $bits $bit
                    (and $bits (or (== $bit 0) (== $bit 1))))))
             False))
      (Columns $n)
      BadMatrix))

(= (diagnose:solve $rows $ids $columns $depth)
   (case $ids
     ((($i) (Identified $i))
      ($many
        (if (== $depth 0) Unresolved
           (foldl-atom $columns Unresolved $prior $q
             (let $split (diagnose:split $rows $ids $columns (- $depth 1) $q)
               (if (== $split Unresolved) $prior
                 (if (== $prior Unresolved) $split
                     (quote (Either $prior $split)))))))))))

(= (diagnose:split $rows $ids $columns $budget $q)
   (let* (($zeros (diagnose:filter $rows $ids $q 0))
          ($ones (diagnose:filter $rows $ids $q 1)))
     (if (or (== $zeros ()) (== $ones ())) Unresolved
        (let* (($rest (filter-atom $columns $j (not (== $j $q))))
               ($a (diagnose:solve $rows $zeros $rest $budget)))
          (if (== $a Unresolved) Unresolved
             (let $b (diagnose:solve $rows $ones $rest $budget)
               (if (== $b Unresolved) Unresolved (quote (Probe $q $a $b)))))))))

(= (diagnose:filter $rows $ids $q $bit)
   (filter-atom $ids $i (== $bit (index-atom (index-atom $rows $i) $q))))

(= (diagnose:nat $n)
   (foldl-atom (range-atom 0 $n) zero $k $i (succ $k)))

(= (diagnose:program $tree)
   (case $tree
     (((Identified $i)
        (let $x (diagnose:nat $i) (quote (Return Nat (fn i (ReadingBit i)) Nat $x))))
      ((Either $a $b)
        (let* (($l (diagnose:program $a)) ($r (diagnose:program $b)))
          (quote (Choose Nat (fn i (ReadingBit i)) Nat $l $r))))
      ((Probe $q $a $b)
        (let* (($site (diagnose:nat $q))
               ($l (diagnose:program $a)) ($r (diagnose:program $b)))
          (quote (Ref testBit $site $l $r))))
      ($other $other))))

; A profile says which bit an instrument would report, if present.
; The tail is shifted as a function, with an explicit missing case.
(: ProfileBit (Inductive 0 (Sort 0)
     (Constructors (unlisted ProfileBit) (dim ProfileBit) (lit ProfileBit))))
(: ImpossibleTest (Inductive 0 (Sort 0) (Constructors)))
(: pushBit (Definition
    (Pi b ProfileBit (Pi rest (Pi i Nat ProfileBit) (Pi i Nat ProfileBit)))
    (fn b (fn rest (fn i (IndG Nat (Params) (fn n ProfileBit)
       (Cases (Case zero b) (Case succ (fn n (fn ih (App rest n))))) (Indices) i))))))

; Unlike partial correctness, identification requires a return.
; The budget counts only measurements, not strategy decisions.
(: Identifies (Definition
  (Pi profile (Pi i Nat ProfileBit) (Pi expected Nat
      (Pi p (Ref Investigation) (Pi budget Nat (Sort 0)))))
  (fn profile (fn expected (fn p
    (IndG Program (Params Nat (fn i (ReadingBit i)) Nat)
      (fn code (Pi budget Nat (Sort 0)))
      (Cases
        (Case Return (fn x (fn budget (Id Nat x expected))))
        (Case Fail (fn budget ImpossibleTest))
        (Case Choose (fn l (fn r (fn L (fn R (fn budget
           (Sigma first (App L budget) (App R budget))))))))
        (Case AskFor (fn q (fn k (fn tests (fn budget
           (IndG Nat (Params) (fn n (Sort 0))
             (Cases (Case zero ImpossibleTest)
                    (Case succ (fn n (fn ih
                       (IndG ProfileBit (Params) (fn bit (Sort 0))
                         (Cases (Case unlisted ImpossibleTest)
                                (Case dim (App (App tests (dark q)) n))
                                (Case lit (App (App tests (bright q)) n)))
                         (Indices) (App profile q))))))
             (Indices) budget)))))))
      (Indices) p))))))

(= (diagnose:profile $row)
   (foldl-atom (inspect:reverse $row) (quote (fn i unlisted)) $tail $value
     (let $b (if (== $value 0) dim lit)
       (quote (Ref pushBit $b $tail)))))

; Ask for an inhabitant of the actual program judgement, not of
; the decision tree the synthesizer says it compiled.
(= (diagnose:witness $goal)
   (case $goal
     ((Unit ())
      ((Id Nat $x $y) (if (== $x $y) (quote (Refl $x)) NoWitness))
      ((Sigma $a $b)
        (let $l (diagnose:witness $a)
          (if (== $l NoWitness) NoWitness
            (let $r (diagnose:witness $b)
              (if (== $r NoWitness) NoWitness (quote (Pair $l $r)))))))
      ($other NoWitness))))

(= (diagnose:row $m $profile $i $program $depth)
   (let* (($id (diagnose:nat $i))
          ($claim (quote (Ref Identifies $profile $id $program $depth))))
     (case (module:query $m (quote (type:normal $claim)))
       (((Answers ((Normal (Sort 0) $goal)))
          (case (diagnose:witness $goal)
            ((NoWitness (quote (Unchecked $i $goal)))
             ($proof
               (case (module:query $m (quote (type:check $proof $claim)))
                 (((Answers ((Checked $T))) (quote (Has $proof $claim)))
                  ($other (quote (Unchecked $i $goal)))))))))
        ($other (quote (NotJudged $i $other)))))))

(= (diagnose:verify $m $rows $program $bound)
   (case (diagnose:validate $rows $bound)
     (((Columns $n)
        (let* (($depth (diagnose:nat $bound))
               ($claims (map-atom (range-atom 0 (size-atom $rows)) $i
                  (diagnose:row $m (diagnose:profile (index-atom $rows $i)) $i $program $depth)))
               ($missing (filter-atom $claims $c
                  (case $c (((Has $p $t) False) ($other True))))))
          (if (== $missing ())
              (quote (Verified $claims))
              (quote (Unconfirmed $missing)))))
      ($other $other))))
