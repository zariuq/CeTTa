!(import-as! &self mathematics math)
!(import! &self identity (sym))
!(import! &self set-laws (Respects factors-respects))
!(import! &self develop (develop))

!(bind! &book (develop &self (quote (
  (known Nat zero (succ Nat))
  (plus : Nat -> Nat -> Nat)
  (= (plus zero $n) $n)
  (= (plus (succ $m) $n) (succ (plus $m $n)))
  (data Numbers Nil (Cons Nat Numbers))
  (join : Numbers -> Numbers -> Numbers)
  (= (join Nil $ys) $ys)
  (= (join (Cons $x $xs) $ys) (Cons $x (join $xs $ys)))
  (len : Numbers -> Nat)
  (= (len Nil) zero)
  (= (len (Cons $x $xs)) (succ (len $xs)))
  (twice : Numbers -> Nat)
  (= (twice $xs) (len (join $xs $xs)))
  (theorem width (x y : Numbers) (== (len (join x y)) (plus (len x) (len y))) (induction x))
  (theorem put-back (x : Numbers) (== (join x Nil) x) (induction x))
  )) Context))

; The equations above run directly. Their checked declarations also
; prove that the length after doubling depends only on the input length.
(: double-same (Definition
   (Ref Respects Numbers Nat (Ref len) Nat (Ref twice))
   (Ref factors-respects Numbers Nat (Ref len) Nat (Ref twice)
      (fn n (Ref plus n n))
      (fn x (Ref sym Nat (Ref twice x) (Ref plus (Ref len x) (Ref len x))
                     (Ref width x x))))))

; A stronger question asks for every element. Joining Nil is
; sufficiently informative because put-back recovers the input.
(: exact-same (Definition
   (Ref Respects Numbers Numbers (fn x (Ref join x Nil)) Numbers (fn x x))
   (Ref factors-respects Numbers Numbers (fn x (Ref join x Nil)) Numbers (fn x x)
       (fn x x) (Ref put-back))))

!(bind! &width-view (quote (View Numbers Nat (Ref len) Nat (Ref twice))))
!(bind! &exact (quote (View Numbers Numbers (fn x (Ref join x Nil)) Numbers (fn x x))))
!(bind! &lossy (quote (View Numbers Nat (Ref len) Numbers (fn x x))))
!(bind! &m (math:freeze))
!(bind! &width-law (math:respects &m &width-view (quote (Ref double-same)) (Levels 0 0 0)))
!(bind! &exact-law (math:respects &m &exact (quote (Ref exact-same)) (Levels 0 0 0)))
