; Laws as an interface. A signature with laws stands for every program that
; implements it: a log, a scheduler, a set, a number. Two questions about a
; claimed rule  l = r :
;   does it hold in EVERY lawful implementation, for all inputs?
;   if not, which small implementation breaks it?
; The first is one computation in the infinite model, with fresh constants
; p, q for "any input". The second is a finite table.
!(import! &self detect)
!(import-as! &self model-reading reading)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self finite-model fm)
!(import! &self observed-types (same?))

; Something with a neutral element and an associative operation.
(= (chain)
   (World (quote (Signature ((then 2) (q 0) (p 0) (done 0)) ())) None (quote (
     ((Pos (eq (then done $x) $x)))
     ((Pos (eq (then $x done) $x)))
     ((Pos (eq (then (then $x $y) $z) (then $x (then $y $z)))))))))

; Search all tables of one size for a lawful one where the claim fails.
(= (breaks $w $l $r $n)
   (let* (((World $sig $see $laws) $w)
          ($ask (quote (Neg (eq $l $r))))
          ($q (detect:ask chain $sig $laws $ask $n $n))
          ($cs (detect:roots (cl:pack $laws) $ask))
          ($h (search (fm:search $sig $cs $n)))
          ($s (work:schedule $h dfs)))
     (classify-page $q (take $h 1))))
; A completed, empty page triggers independent coverage checking.
; The page is not itself a negative certificate.
(= (classify-page $q $page)
   (case $page
     (((Page ((Witness $m $k)) $state)
        (case (detect:replay $q (Evidence $q (Candidate $m)))
          (((Found $n $tests) (Implementation $m)) ($bad $bad))))
      ((Page () complete)
        (case $q
          (((ExistsTable $r $sig $base $lit $lo $hi)
             (case (detect:replay $q (detect:search $q (fm:capacity $sig $lo)))
               (((Absent (Sizes $i $j) $seen)
                  (if (== $i $j) (NoneOfSize $i) (Undetermined interval)))
                ($other (Undetermined $other)))))
           ($bad (Undetermined coverage)))))
      ((Page () paused) (Pending budget))
      ((Page () waiting) (Pending dependency))
      ($other (Undetermined $other)))))
(= (rule? $w $l $r)
   (case (same? $w $l $r)
     (((Same $n) (HoldsEverywhere $n))
      ((Undetermined (DistinctReducts $a $b))
        (case (breaks $w $l $r 2)
          (((Implementation $m) (Fails (Implementation $m)))
           ((NoneOfSize $k) (Undetermined (NoneOfSize $k)))
           ($other $other))))
      ($other $other))))
!(rule? (chain) (then (then p done) (then q p)) (then p (then q p)))
; => (HoldsEverywhere (then p (then q p)))
!(rule? (chain) (then p p) p)
; => (Fails (Implementation (Model 2 ((then (1 0 0 1)) (q (1)) (p (0)) (done (1))) ())))
; Order matters in general. No table of size 2 shows it, one of size 3 does.
!(rule? (chain) (then p q) (then q p))
; => (Undetermined (NoneOfSize 2))
(= (letters) (quote (Model 3 ((then (0 1 2 1 1 1 2 2 2)) (q (2)) (p (1)) (done (0))) ())))
; The existing reader checks the laws and the claim inside the table, and
; its answer can be replayed against the same question.
(= (inside $w $table $l $r)
   (let* (((World $sig $see $laws) $w)
          ($q (reading:ask chain $sig $laws () (In $table) (quote (Pos (eq $l $r))))))
     (reading:replay $q (reading:start $q 0 0) 0)))
!(inside (chain) (letters) (then p q) (then q p))
; => (Checked (InModel False))
!(inside (chain) (letters) (then (then p done) (then q p)) (then p (then q p)))
; => (Checked (InModel True))
