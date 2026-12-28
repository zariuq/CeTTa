; A family with a parameter and an index. The receiver has no Reach
; or here. Supply their meanings and the meaning of path induction.
!(import-as! &self mathematics math)
(: Reach (Inductive 1 (Pi x Nat (Pi y Nat (Sort 0)))
     (Constructors (here (Pi x Nat (Reach x x))))))
!(bind! &m (math:freeze))
!(bind! &family (quote (fn x (fn y (Id Nat x y)))))
!(bind! &ctor (quote (fn x (Refl x))))
!(bind! &op (quote (fn x (fn p (fn h (fn y (fn e (J Nat x p h y e))))))))
!(import! &self interface)
!(bind! &dst (module:install (quote (Source))))
(= (reading $op)
   (let* (($F &family) ($c &ctor))
     (interface:model &m &dst Reach 0
       (quote ((Reach $F) (here $c) ((Eliminate Reach (here)) $op))))))

; Same declared type, but inspect the starting number first.
!(bind! &slow (quote (fn x (fn p (fn h (fn y (fn e
  (IndG Nat (Params) (fn n (App (App p y) e))
     (Cases (Case zero (J Nat x p h y e)) (Case succ (fn n (fn ih ih))))
     (Indices) x))))))))

; The source client returns the successor of the starting point.
; Its target implementation uses identity elimination instead.
!(bind! &answer (quote (Has
  (fn x (fn y (fn e (IndG Reach (Params x) (fn z (fn w Nat))
     (Cases (Case here (succ x))) (Indices y) e))))
  (Pi x Nat (Pi y Nat (Pi e (Reach x y) Nat))))))

; --- Read ---
!(let* (((Model $a $b $ls $k) (reading &op))
        ((LawRefused $label (Judged $id $ask ($tag $why $detail))) (reading &slow)))
   (Compared (== $a $b) (map-atom $ls (Holds $l $q) $l) $label $tag $why))
!(let* (((Model $a $b $ls $k) (reading &op))
        ($reply (App $k &answer)))
    (case $reply
      (((Instance $dest (Has $t $T))
       (let $one (quote (succ zero))
         (module:query &dst (quote (type:normal (App (App (App (Ann $T $t) $one) $one) (Refl $one)))))))
       ($bad $bad))))

; A later field type itself uses the first elimination principle.
(: Wrap (Inductive 0 (Sort 0)
     (Constructors (wrap (Pi value (IndG Reach (Params zero) (fn y (fn e (Sort 0)))
       (Cases (Case here Nat)) (Indices zero) (here zero)) Wrap)))))
!(bind! &nested (math:freeze))
(= (wrap-model $op)
   (let* (($F &family) ($c &ctor))
     (interface:model &nested &dst Wrap 0 (quote (
      (Reach $F) (here $c) (Wrap Nat) ((Eliminate Reach (here)) $op)
      (wrap (fn n n)) ((Eliminate Wrap (wrap)) (fn P (fn k (fn n (App k n))))))))))
!(case (wrap-model &op) (((Model $a $b $ls $k) (map-atom $ls (Holds $l $q) $l)) ($bad $bad)))
!(case (wrap-model &slow)
   (((LawRefused $tag (Judged $sig $ask (Rejected $why $where))) (Refused $tag $why))
    ($bad $bad)))

; At a variable start, agreement needs induction. Reflexivity cannot replace it.
!(bind! &type (quote (Pi x Nat (Pi p (Pi y Nat (Pi e (Id Nat x y) (Sort 0)))
    (Pi h (App (App p x) (Refl x))
       (Pi y Nat (Pi e (Id Nat x y) (App (App p y) e))))))))
!(let* (($slow &slow) ($quick &op) ($T &type)
        ($goal (quote (Pi x Nat (Id Nat
            (App (App (App (App (App (Ann $T $slow) x) (fn y (fn e Nat))) zero) x) (Refl x))
            (App (App (App (App (App (Ann $T $quick) x) (fn y (fn e Nat))) zero) x) (Refl x))))))
        ($proof (quote (fn x (IndG Nat (Params)
           (fn n (Id Nat (IndG Nat (Params) (fn k Nat)
                   (Cases (Case zero zero) (Case succ (fn k (fn ih ih)))) (Indices) n)
                 zero))
           (Cases (Case zero (Refl zero)) (Case succ (fn k (fn ih ih))))
           (Indices) x)))))
    (let ($ind $refl) (map-atom (quote ($proof (fn x (Refl zero)))) $p
      (let (Judged $sig $goal2 $verdict) (math:review &dst (quote (type:check $p $goal)))
         (car-atom $verdict)))
      (ByInduction $ind ByReflexivity $refl)))
