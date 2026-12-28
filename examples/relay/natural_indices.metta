; The earlier parameter determines whether the later literal means a Nat.
!(import! &self vectors (Vec Cons Nil))
!(import-as! &self mathematics math)
!(import! &self sketch)
(: Indexed (Inductive 1 (Pi A (Sort 0) (Pi a A (Sort 0)))
   (Constructors (here (Pi A (Sort 0) (Pi a A (Indexed A a)))))))
!(bind! &m (math:freeze))
!(sketch:indices &m 6 (quote (Vec Bool 3)))
!(sketch:indices &m 2 (quote (Vec Bool 3)))
!(sketch:indices &m 6 (quote (Vec Bool)))
!(sketch:indices &m 6 (quote (Vec 3 2)))
!(sketch:indices &m 6 (quote (Vec Bool -1)))
!(let (Elaborated $t $kind) (sketch:indices &m 6 (quote (Vec Bool 1)))
   (sketch:show &m $t (quote (By Cons (Use True) (By Nil)))))
!(sketch:indices &m 6 (quote (Indexed Nat 2)))
!(sketch:indices &m 6 (quote (Indexed Bool 2)))
!(sketch:indices &m 6 (quote (Indexed Nat (quote 2))))

; The ordinary reader can use the expected type or a supplied field.
!(import! &self lists (List cons nil))
!(type:elaborate (cons zero nil))
!(type:check nil (List Bool))
!(type:infer nil)
!(type:check (cons zero nil) (List Bool))
!(type:infer (Vec Bool 3))
!(type:normal (Vec Bool (+ 1 2)))
!(type:check (Refl 3) (Id Nat 3 (+ 2 2)))
!(type:check (fn m (Refl m)) (Pi m Nat (Id Nat m (+ 0 m))))
!(type:infer (cons (Sort 0) Nat (nil (Sort 0))))
!(type:normal (cons Nat (cons Bool nil)))
!(type:infer (cons (Sort 0) (Sort 0) nil))

; The equation and the returned question share one unknown.
(= (supply $value)
   (let (Residual (Equations (Has $k Nat)) $question) (type:infer (Vec Bool $n))
     (let $_ (unify $k $value) (run $question))))
!(supply 3)
!(supply True)

; A parameter left out of the source also has a slot in the retry.
(= (of-type $T)
   (let (Residual (Equations (IsType $A)) $q) (type:infer nil)
     (let $_ (unify $A $T) (run $q))))
!(of-type (Sort 0))
!(of-type True)

; Use the same answer at both positions, then check the whole proof.
(= (twice $v)
   (let (Residual (Equations $eq (Has $k Nat) (Has $k Nat)) $q)
        (type:check (Refl 6) (Id Nat 6 (+ $n $n)))
     (let $_ (unify $k $v)
       (case (run $eq)
         (((Equal Nat) (Proved $v (run $q)))
          ((Rejected $why $term) (Refused $v $why))
          ($open $open))))))
!(twice (amb 2 3 4))
!(twice True)

; Compare indices beyond one machine word. The high bit still matters.
!(type:infer (Vec Bool 18446744073709551616))
!(type:equal Nat (+ 18446744073709551616 7) (succ 18446744073709551622))
!(type:equal Nat (+ 18446744073709551616 7) 7)

; Compare the proof behind the two inserted successors with the
; receiver's judgment for the explicit recursion. The same number
; reached by another route still has a different written question.
!(import! &self judgment)
!(bind! &sum (quote (Has (Refl 2) (Id Nat 2 (+ 1 1)))))
!(bind! &same-result (quote (Has (Refl 2) (Id Nat 2 (+ 0 2)))))
!(let (Written $key $source (Has $proof (Id Nat $to $calculation)) $article)
    (judgment:written &m &sum 200000)
    (Reading (car-atom $calculation)
             (car-atom (judgment:replay-written &m &sum $article 200000))
             (car-atom (judgment:written &m &same-result 200000))
             (judgment:replay-written &m &same-result $article 200000)))
!(judgment:written &m &sum 1)

; A tail determines its length. Every earlier constructor uses
; the same index, increased once for each intervening element.
!(type:elaborate (Cons True (Cons False Nil)))
!(type:check (Cons 1 (Cons 2 Nil)) (Vec Nat 2))
!(type:check (Cons 1 (Cons 2 Nil)) (Vec Nat 3))
!(type:infer (Cons True (Cons zero Nil)))
!(type:infer (fn n Nat (fn tail (Vec Bool n) (Cons True tail))))
(= (finish-vector $tail $value)
  (let (Residual (Equations (Has $xs (Vec Nat $n)) (Has $n Nat)) $q)
        (type:infer (Cons zero (Cons zero (Cons zero $rest))))
    (let* (($_ (unify $n $value)) ($_ (unify $xs $tail)))
      (case (run $q) (((Rejected $why $ask) (Refused $value $why)) ($yes $yes))))))
!(finish-vector (quote (Cons zero Nil)) (amb 0 1))
