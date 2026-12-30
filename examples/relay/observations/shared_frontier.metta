!(import! &self effects)
!(import! &self open)
!(import! &self nat (compare-nat))
!(import! &self hedberg (Decision Found Excluded))

; Two editions agree about the first reading. The next reply decides
; whether to return another copy of that reading or fail.
(= (reading)
   (let $R (quote (fn n Nat Nat))
     (quote (effects::AskFor Nat $R Nat zero (fn x
       (effects::Choose Nat $R Nat
          (effects::Return Nat $R Nat x)
          (effects::AskFor Nat $R Nat (succ zero) (fn y
            (IndG Decision (Params (Id Nat y (succ zero)))
              (fn d (Decision (Id Nat y (succ zero))) (effects::Program Nat $R Nat))
              (Cases (Case Found (fn p (effects::Return Nat $R Nat x)))
                     (Case Excluded (fn no (effects::Fail Nat $R Nat))))
              (Indices) (Ref compare-nat y (succ zero)))))))))))

!(bind! &left ((zero (succ zero)) ((succ zero) zero)))
!(bind! &right ((zero (succ zero)) ((succ zero) (succ zero))))
!(bind! &base (let (Common $rows) (open:common &left &right) $rows))
!(bind! &saved (reify (open:run &base (reading))))
!(open:view (reflect &saved))

; Ask only for what remains. Compare whole bags including the reads.
(= (compare $world)
   (let* (($later (reify (open:revise $world (reflect &saved))))
          ($fresh (reify (open:run $world (reading)))))
     (Answers (count $later) (SameAsFresh (== $later $fresh)))))
!(compare &left)
!(compare &right)

; A bag from the completed left run has already lost the failed arm.
!(let* (($old (reify (open:run &left (reading))))
        ($later (reify (open:revise &right (reflect $old))))
        ($fresh (reify (open:run &right (reading)))))
   (FromFinished (count $later) (SameAsFresh (== $later $fresh))))

; Save the full first run without knowing which reply might change.
; Cutting at the first discrepancy gives back the shared frontier.
; The repaired record can itself be edited again.
!(bind! &record (open:save &left (reading)))
!(bind! &repaired (open:repair &right &record))
!(Surprise (SameCut (== (open:cut &right &record) (open:save &base (reading))))
           (SameRows (== (reify (open:rows &repaired)) (reify (open:run &right (reading)))))
           (SameRecord (== &repaired (open:save &right (reading))))
           (BackAgain (== (open:repair &left &repaired) &record)))

; In the generated request theory, Guard compares the second reply to
; one. Compare the observed answers and the individual reads in each run.
!(import! &self theory)
(= (world $rows)
   (foldl-atom $rows EmptyTable $rest ($q $x) (Bind $q $x $rest)))
!(bind! &prog (quote (AskFor zero (fn x
   (Choose (Return x) (AskFor (succ zero) (fn y (Guard y (succ zero) (Return x)))))))))
(= (front $rows)
   (let (Inferred RequestReplay (run $table Start $program $f))
     (theory:infer RequestReplay (run (world $rows) Start &prog) 120000) $f))
!(bind! &cut (front &base))
!(bind! &a (front &left))
!(bind! &b (front &right))

(= (reads Start) ())
(= (reads (Read $q $x $rest)) (cons-atom ($q $x) (reads $rest)))
(= (visible (Answer $x $why)) (Answered $x (reads $why)))
(= (visible (NoneLeft $why)) (empty))
(= (visible (Wait $q $k $why)) (Waiting $q Nat (reads $why)))
(= (visible (Both $x $y)) (amb (visible $x) (visible $y)))
(= (agree $f $rows)
   (== (reify (visible $f)) (reify (open:view (open:run $rows (reading))))))
!(Compare (agree &cut &base) (agree &a &left) (agree &b &right))
!(let* (($start (world &base)) ($l (world &left)) ($r (world &right)))
   (CheckedReuse
     (theory:check RequestReplay (revisit $start &prog &cut $l &a) 120000)
     (theory:check RequestReplay (revisit $start &prog &cut $r &b) 120000)
     (theory:check RequestReplay (revisit $l &prog &a $r &b) 120000)))

; The receiver can also infer the common stop and the new result
; from the source, the old result and the two tables.
!(let* (($l (world &left)) ($r (world &right))
        ((Inferred RequestReplay (repair $u $p $past $v $at $after))
           (theory:infer RequestReplay (repair $l &prog &a $r) 120000))
        ($claim (repair $l &prog &a $r $at $after))
        ($proof (theory:article (theory:derive RequestReplay $claim 120000))))
   (Certificate (== $at &cut)
                (== (reify (visible $after)) (reify (open:rows &repaired)))
                (theory:replay RequestReplay $claim $proof 120000)
                (theory:replay RequestReplay (repair $l &prog &a $r &a $after) $proof 120000)))
