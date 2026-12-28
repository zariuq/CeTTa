; A ticket stores a function and evidence indexed by that function.
; Check the declaration and compare both readings under a fresh binder.
!(import! &self judgment)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &pack (quote (Sigma f (Pi n Nat Nat) (Id (Pi n Nat Nat) f f))))
!(bind! &left (let $T &pack (quote (fn p $T p))))
!(bind! &right (let $T &pack
    (quote (fn p $T (Pair (fn n Nat (App (Fst p) n)) (Snd p))))))
!(bind! &change (let $T &pack
    (quote (fn p $T (Pair (fn n Nat (succ n)) (Refl (fn n Nat (succ n))))))))
!(bind! &type (let $T &pack (quote (Pi p $T $T))))

(= (read-both $claim)
   (let (Readings $q $result (Judged $id $call $verdict)) (judgment:compare &m $claim 150000)
     (case $result
       (((Evidence $name $goal $proof $steps)
         (let (Readings $repeated $checked $local) (judgment:replay &m $claim $proof 150000)
           (Report (car-atom $verdict) (car-atom $result) (Replay (== $checked $result)))))
        ($bad (Report (car-atom $verdict) $bad))))))
(= (agree $type $x $y) (read-both (quote (agrees $type $x $y))))

!(agree &type &left &right)
!(agree &type &left &change)
!(let $T &pack
   (read-both (quote (checks (fn p $T (Refl p))
       (Pi p $T (Id $T p (Pair (fn n Nat (App (Fst p) n)) (Snd p))))))))

; Agreement on the single sample one does not imply equality of functions.
!(bind! &rise (quote (fn n Nat (succ n))))
!(bind! &flat (quote (fn n Nat (succ (succ zero)))))
!(let* (($f &rise) ($g &flat))
   (agree Nat (quote (App $f (succ zero))) (quote (App $g (succ zero)))))
!(agree (quote (Pi n Nat Nat)) &rise &flat)

; Quoting records the written program, not the result of comparison.
!(let* (($T &type) ($f &left) ($g &right))
   (agree (quote (Code $T)) (quote (quote $f)) (quote (quote $g))))
