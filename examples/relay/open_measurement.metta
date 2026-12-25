; The first measurement chooses the index of the second question.
; An arbitrary natural is allowed; there is no table of all naturals.
!(import! &self trail)
!(import! &self depth)
!(import! &self depth (Depth DepthOf small-zero))
!(import! &self nat)
!(import-as! &self mathematics math)
!(import! &self effects (AskFor Program Return))
!(import! &self results (AllResults))
!(import! &self session (Access key-of look spend))

(: Instrument (Inductive 0 (Sort 0)
     (Constructors (size Instrument) (height (Pi n Nat Instrument)))))
(: Report (Definition (Sort 0) (Sigma size Nat Nat)))
(: Correct (Definition (Pi x (Ref Report) (Sort 0))
    (fn x (Depth (Fst x) (Snd x)))))
(: ReadingAt (Definition (Pi d Instrument (Sort 0))
    (fn d (IndG Instrument (Params) (fn _ (Sort 0))
       (Cases (Case size Nat) (Case height (fn n (Ref DepthOf n))))
       (Indices) d))))
(: Response (Definition (Pi q (Access Instrument) (Sort 0))
    (fn q (Ref ReadingAt (Ref key-of Instrument q)))))

(: inspect-size (Definition (Program (Access Instrument) (Ref Response) (Ref Report))
    (AskFor (Access Instrument) (Ref Response) (Ref Report) (look Instrument size)
      (fn n (AskFor (Access Instrument) (Ref Response) (Ref Report)
             (spend Instrument (height n))
             (fn result (Return (Access Instrument) (Ref Response) (Ref Report)
                            (Pair n (Fst result)))))))))
(: checked-report (Definition
   (Ref AllResults (Access Instrument) (Ref Response) (Ref Report) (Ref Correct) (Ref inspect-size))
   (fn n (fn sample (Snd sample)))))

; A policy on paths can make a further demand beyond well-typedness.
; Here the first instrument must return a positive number.
(: room (Definition (Pi q (Access Instrument) (Pi r (Ref Response q) (Sort 0)))
    (fn q (IndG Instrument (Params)
       (fn d (Pi u (Ref ReadingAt d) (Sort 0)))
       (Cases (Case size (fn x (Sigma k Nat (Id Nat (succ k) x))))
              (Case height (fn n (fn result Unit))))
       (Indices) (Ref key-of Instrument q)))))

(= (survey)
    (quote (OpenSession Instrument (Ref ReadingAt) (Ref Report) (Ref Correct)
              (Ref room) (Ref inspect-size) (Ref checked-report))))
(= (path-for $n $k $evidence)
    (let $before (nat:term (- $n 1))
      (let $original (nat:term $n)
         (quote (Pair $original (Pair (Pair $before (Refl $original))
                       (Pair (Pair $k $evidence) (Pair () ()))))))))

!(bind! &sample (let (Answer $n $d $proof) (depth:resume (depth:start 7) 3)
                    (path-for 7 $d $proof)))
!(let (SelectedPath (Pair $events (Pair $n $k)) $claim) (trail:plan (survey) &sample)
    (DepthReport (nat:read $n) (nat:read $k)))

; A count with the wrong source index is not evidence about this sample.
!(car-atom (let (Answer $n $k $p) (depth:resume (depth:start 6) 3)
             (trail:plan (survey) (path-for 7 $k $p))))
!(car-atom (trail:plan (survey) (quote (Pair zero (Pair (Pair zero (Refl zero))
                                        (Pair (Pair zero small-zero) (Pair () ())))))))

; A checked path is a proposal. Publication still needs both resources.
!(bind! &field (let (Pair $n (Pair $ok (Pair $sample $t))) &sample
      (world:new (quote ((Start trial) (Reply trial size $n)
                         (Reply trial (height $n) $sample))))))
!(bind! &permit (trail:grant &field trial (survey) &sample))
!(let (Offers $p) (propose &permit)
    (case (commit &permit $p)
      (((Committed (Observed (Returned trial selected (Pair $n $k))))
        (Published (nat:read $n) (nat:read $k)))
       ($bad $bad))))
!(let ((Reply trial size $n) (Returned trial selected $result)) (world:facts &field) (Remaining (nat:read $n)))

; The same path, built one step at a time. There is no menu of
; all possible sizes. An invalid reply leaves the prefix intact.
!(bind! &m (math:freeze))
!(bind! &c (trail:start &m (survey)))
!(trail:pending &c)
!(trail:advance &c (At 0))
!(trail:advance &c (quote (Give zero (Pair zero (Refl zero)))))
!(bind! &n7 (nat:term 7))
!(bind! &later (let* (($n &n7) ($prev (nat:term 6)))
    (trail:advance &c (quote (Give $n (Pair $prev (Refl $n)))))))
!(let (Question (spend Instrument (height $n)) (Provide $type)) (trail:pending &later)
     (WaitingForHeight (nat:read $n)))
(= (observed-depth $i)
   (let (Answer $n $k $proof) (depth:resume (depth:start $i) 4)
      (quote (Give (Pair $k $proof) ()))))
!(car-atom (trail:advance &later (observed-depth 6)))
!(bind! &final (trail:advance &later (observed-depth 7)))
!(let (Complete $path $qs $r) (trail:finish &final) (== $path &sample))

; The same measurement can be read or spent. The answer types
; agree. The two questions make different demands on the world.
(= (survey-with $mode)
   (let* (($Q (quote (Access Instrument))) ($R (quote (Ref Response)))
          ($A (quote (Ref Report)))
          ($p (quote (AskFor $Q $R $A (look Instrument size)
             (fn n (AskFor $Q $R $A ($mode Instrument (height n))
                (fn result (Return $Q $R $A (Pair n (Fst result)))))))))
          ($h (quote (fn n (fn sample (Snd sample))))))
     (quote (OpenSession Instrument (Ref ReadingAt) $A (Ref Correct) (Ref room) $p $h))))

!(bind! &old-trail (trail:history &final))
!(bind! &shifted (trail:replay &m (survey-with look) &old-trail))
!(let (Stopped $why $cut (History $unused)) &shifted (AtChange $why (size-atom $unused)))
!(let (Stopped $why $cut $more) &shifted
    (let (Complete $path $events (Pair $n $k)) (trail:finish (trail:advance $cut (observed-depth 7)))
      (let (SelectedPath $checked $claim) (trail:plan (survey-with look) $path)
         (Reconsidered (nat:read $n) (nat:read $k)))))
