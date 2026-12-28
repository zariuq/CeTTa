; The recursive copy and the identity have different code. On an open
; input even their conversion is blocked. Induction proves agreement at
; every natural number.
!(import! &self identity (cong))
!(import-as! &self mathematics math)
(: copy (Definition (Pi n Nat Nat) (fn n
    (IndG Nat (Params) (fn _ Nat)
      (Cases (Case zero zero) (Case succ (fn k (fn ih (succ ih))))) (Indices) n))))
(: plain (Definition (Pi n Nat Nat) (fn n n)))
(: copy-id (Definition (Pi n Nat (Id Nat (Ref copy n) n))
   (fn n (IndG Nat (Params) (fn k (Id Nat (Ref copy k) k))
      (Cases (Case zero (Refl zero))
             (Case succ (fn k (fn ih (Ref cong Nat Nat (fn i (succ i)) (Ref copy k) k ih)))))
      (Indices) n))))
(: early (Definition (Pi n Nat (Sigma v Nat Nat)) (fn n (Pair (Ref copy n) zero))))
(: late (Definition (Pi n Nat (Sigma v Nat Nat)) (fn n (Pair n (succ zero)))))

; Both proofs compute to reflexivity. Inspection can still distinguish
; the proof that used path induction, even at the same dependent type.
(: direct (Definition (Pi n Nat (Id Nat n n)) (fn n (Refl n))))
(: through (Definition (Pi n Nat (Id Nat n n))
   (fn n (J Nat n (fn k (fn p (Id Nat n k))) (Refl n) n (Refl n)))))
(= (body-of $name)
   (let (: $k (Definition $T $body)) (reflect (cdr-atom (type:declarations)))
     (if (== $k $name) (quote (Ann $T $body)) (empty))))

!(bind! &m (math:freeze))
!(bind! &read (quote (Observe Nat (fn n Nat Nat) (fn n Nat Nat) (fn n (fn y y)))))
!(bind! &score (quote (Observe Nat (fn n Nat (Sigma v Nat Nat)) (fn n Nat Nat) (fn n (fn y (Fst y))))))
!(bind! &tag (quote (Observe Nat (fn n Nat (Sigma v Nat Nat)) (fn n Nat Nat) (fn n (fn y (Snd y))))))
!(bind! &left (quote (Ref early)))
!(bind! &right (quote (Ref late)))
!(bind! &proof (quote (Ref copy-id)))
!(bind! &bounds (quote (Levels 0 0 0)))

(= (verdict (Judged $key $query $answer)) (car-atom $answer))
!(type:equal (Code (Pi n Nat Nat)) (quote (Ref copy)) (quote (Ref plain)))
!(type:equal (Pi n Nat Nat) (Ref copy) (Ref plain))
!(verdict (math:agreement &m &read (quote (Ref copy)) (quote (Ref plain)) &proof &bounds))

; Obtain a written function from the active declarations. Pass one
; scoped application to inspection, checking and actual execution.
!(let (: early (Definition $T $body)) (reflect (cdr-atom (type:declarations)))
   (let* (($call (quote (App (Ann $T $body) (succ zero))))
          ((Judged $key (type:normal $asked) (Normal $type $answer))
             (math:review &m (quote (type:normal $call))))
          ((Judged $id $ask $result)
             (math:review &m (quote (type:check $call $type (Levels 0 0 0)))))
          ($live (run $call))
          ((Answers ($other)) (module:query &m $call)))
     (Reading (== $asked $call) (== $id $key) $result $live (== $live $answer) (== $other $answer))))
!(let* (($program (body-of early))
        ($bad (quote (App $program Nat)))
        ((Judged $key $query $ans) (math:review &m (quote (type:normal $bad))))
        ($attempt (module:query &m $bad)))
  (Invalid (car-atom $ans) $attempt))

!(let* (($a (body-of direct)) ($b (body-of through))
        ($fibre (quote (fn n Nat (Id Nat n n))))
        ($obs (quote (Observe Nat $fibre $fibre (fn n (fn p p)))))
        ($test (math:agreement &m $obs $a $b (quote (fn n (Refl (Refl n)))) &bounds))
        ((Judged $k $ask $raw) (math:review &m
          (quote (type:equal (Code (Pi n Nat (Id Nat n n))) (quote $a) (quote $b)))))
        ((Judged $id $q $values) (math:review &m
          (quote (type:equal (Pi n Nat (Id Nat n n)) $a $b (Levels 0 0 0))))))
   (Evidence (== $a $b) (car-atom $raw) (car-atom $values) (verdict $test)
     (math:replay-agreement &m $obs $a $b $test)
     (math:replay-agreement &m $obs $b $a $test)))

; The reports have the same score and different tags.
!(let* (($ok (math:agreement &m &score &left &right &proof &bounds))
        ($bad (math:agreement &m &tag &left &right &proof &bounds))
        ((Judged $key (type:check $p $statement $limit) $answer) $ok)
        ($changed (quote (Judged $key (type:check (Refl zero) $statement $limit) $answer))))
   (Readouts (verdict $ok) (verdict $bad)
     (math:replay-agreement &m &score &left &right $ok)
     (math:replay-agreement &m &tag &left &right $ok)
     (math:replay-agreement &m &score &left &right $changed)
     (math:replay-agreement &m &tag &left &right $bad)))
!(type:equal Nat (Fst (Ref early zero)) (Fst (Ref late zero)) (Levels 0 0 0))
!(type:equal Nat (Snd (Ref early zero)) (Snd (Ref late zero)) (Levels 0 0 0))
!(verdict (math:agreement &m &score &left (quote (fn n (Pair n Nat))) &proof &bounds))

; An edit changes the first component. Ask the new module afresh.
!(let* (($old (math:agreement &m &score &left &right &proof &bounds))
        ($records (cdr-atom (math:document ())))
        ($rows (map-atom $records $r
                 (case $r
                   (((Record (: late (Definition $T $body)))
                      (quote (Record (: late (Definition $T (fn n (Pair (succ n) (succ zero))))))))
                    ($other $r)))))
        ($fresh (module:install (cons-atom Source $rows))))
   (Edited (math:replay-agreement $fresh &score &left &right $old)
           (verdict (math:agreement $fresh &score &left &right &proof &bounds))
           (module:query &m (quote (Ref late zero)))
           (module:query $fresh (quote (Ref late zero)))))
