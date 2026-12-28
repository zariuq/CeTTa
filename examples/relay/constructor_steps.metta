; The length index computes to one. Prepare the operation once,
; then present three subjects. The last is a vector of length zero.
!(import! &self interface)
!(import-as! &self mathematics math)
(: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
  (Constructors
    (vnil (Pi A (Sort 0) (Vec A zero)))
    (vcons (Pi A (Sort 0)
      (Pi n Nat (Pi hd A (Pi tl (Vec A n) (Vec A (succ n))))))))))

!(bind! &m (math:freeze))
!(bind! &head (quote (IndG Vec (Params Nat) (fn i (fn v Nat))
  (Cases (Case vnil zero) (Case vcons (fn k (fn h (fn t (fn ih (succ h)))))))
  (Indices (Fst (Pair (succ zero) zero))))))
!(bind! &inputs (quote (
  (vcons Nat zero zero (vnil Nat))
  (vcons Nat zero (succ zero) (vnil Nat))
  (vnil Nat))))

!(let (Prepared (Dispatch $sig $head $type $arms) $run) (interface:prepare-layer &m &head 0)
  (Plan (map-atom $arms (Arm $label (Contextual $n $rule)) (At $label $n))
    (map-atom &inputs $subject
      (case (App $run $subject)
        (((Step $id $call $T $out)
           (let (Judged $k $q (Normal $a $result)) (math:review &m (quote (type:normal $out)))
             (Computed $T $result)))
         ($bad (car-atom $bad)))))))

; The full Transform route derives the same next expression. Its
; one-step article must not attest even the correct final number.
!(let* (((Prepared $plan $run) (interface:prepare-layer &m &head 0))
        ((Step $key $input $T $out) (App $run (car-atom &inputs)))
        ($path (interface:layer &m $input 2000000))
        ((Layer $stamp $src $type $rhs $proof) $path)
        ($wrong (quote (Layer $stamp $src $type (succ zero) $proof))))
   (Checked (== $out $rhs)
     (== $path (interface:replay-layer &m $input $path 2000000))
     (interface:replay-layer &m $input $wrong 2000000)))

; Leave out the indices to specialize the methods for every length.
; A new length reuses the rows, not the previous typing decision.
!(let* (((IndG $name $params $P $cases $is) &head)
        ($common (quote (IndG $name $params $P $cases)))
        ((Family (Methods $key $h $T $slots) $at) (interface:prepare-layer &m $common 0))
        ((Prepared (Dispatch $_k $_h $_t $ss) $run) (App $at $is))
        ((Prepared $plan $empty) (App $at (Indices zero))))
   (Fold (== $slots $ss)
      (car-atom (App $run (car-atom &inputs)))
      (car-atom (App $empty (car-atom &inputs)))
      (car-atom (App $empty (vnil Nat)))
      (car-atom (App $at (Indices True)))))
