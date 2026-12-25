!(import! &self observe)
!(import-as! &self evidence ev)
!(import-as! &self clauses cl)
!(import-as! &self clause-check check)
!(import-as! &self model-reading reading)

; Interpret a checked proof DAG in the existing positive evidence algebra.
; Roots are source *occurrences*. The appended counter-assumption has the
; separate name Opposite and is never a user fact. A dependency slice is
; sufficient for this proof, not a claim of logical necessity.
(= (why:tree $count $lines $i)
   (if (< $i $count) (Given $i)
     (if (== $i $count) (Given Opposite)
       (let (Line $rule $claim) (index-atom $lines (- $i (+ 1 $count)))
         (case (check:parents $rule)
           ((($x) (why:tree $count $lines $x))
            (($x $y) (Both (why:tree $count $lines $x) (why:tree $count $lines $y)))))))))
(= (why:inspect $q $proof $budget)
   (case (observe:replay $q $proof $budget)
     (((Checked Superposition)
        (let* (((Reading $rev $sig $xs () Entails $lit) $q)
               ((Evidence $r (Proof $lines $end $article)) $proof)
               ($trace (check:trace $sig (cl:pack (reading:counter $xs $lit)) $lines)))
          (if (== $trace Invalid) (Rejected history)
            (if (== (check:at $trace $end) (Contextual 0 ()))
              (Supports $q (why:tree (size-atom $xs) $lines $end)) (Rejected end)))))
      ((Checked (InModel $answer)) (Evaluated $q $answer))
      ((Checked $method) (Justified $q $method))
      ($other $other))))
(= (why:live $map)
   (cons-atom Opposite
     (filter-atom (range-atom 0 (size-atom $map)) $i (not (== Gone (index-atom $map $i))))))

; A surviving explanation authorizes trying a zero-search rebuild, never
; copying an article into a new revision. Otherwise retain all usable lines
; and expose the gaps to the next strategy.
(= (why:revise $q $proof $next $map $budget)
   (case (why:inspect $q $proof $budget)
     (((Supports $asked $tree)
        (case (reading:revise $next $proof $map)
          (((Revision $gaps $pending)
             (if (ev:holds $tree (why:live $map))
               (Rechecked $gaps (reading:resume $next $pending 0 $budget))
               (Needs $gaps $pending)))
           ($bad $bad))))
      ($bad (NotReusable $bad)))))

; Count routes and distinct sufficient root sets separately.
(= (why:compare $q $left $right $map $budget)
   (case ((why:inspect $q $left $budget) (why:inspect $q $right $budget))
     ((((Supports $a $p) (Supports $b $r))
        (let* (($choices (Either $p $r)) ($live (why:live $map)))
          (Paths (ev:count $choices $live) (ev:minimal $choices))))
      ($bad (NotComparable $bad)))))

; A ledger is scoped by one question. It is not a rule of explosion.
; Do not mix proof of an opposite with a countermodel of entailment.
(= (why:sign Pos) Neg)
(= (why:sign Neg) Pos)
(= (why:opposite (Reading $r $s $base () Entails ($sign $atom)))
   (let $opposite (why:sign $sign)
     (Reading $r $s $base () Entails (quote ($opposite $atom)))))
(= (why:lane $q $packet $budget)
   (case (why:inspect $q $packet $budget)
     (((Supports $ask $p) (For $p))
      ((Evaluated $ask True) (For Table))
      ((Evaluated $ask False) (Against Table))
      ((Justified $ask Countermodel) (Counterexample $packet))
      ((Justified $ask ($kind True)) (For $kind))
      ((Justified $ask ($kind False)) (Against $kind))
      ($other (case $q
        (((Reading $r $sig $xs () Entails $lit)
           (case (why:inspect (why:opposite $q) $packet $budget)
             (((Supports $opposite $tree) (Opposed $tree))
              ($none (Unverified $other)))))
         ($otherQ (Unverified $other))))))))
(= (why:lanes $q $packets $budget)
   (Lanes $q (map-atom $packets $packet (why:lane $q $packet $budget))))
