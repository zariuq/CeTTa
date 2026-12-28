; The first two calls have the same head and operands. They differ
; in how many applications to reduce before stopping.
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &one (quote (Call (fn x (fn y (Pair x y))) (zero) ((succ zero)))))
!(bind! &both (quote (Call (fn x (fn y (Pair x y))) (zero (succ zero)) ())))
!(bind! &return (quote (Call (fn f (Pi x Nat Nat) f) ((fn x x)) ())))
!(bind! &path (quote (Call (fn x Nat (fn y (Refl x))) (zero) ((succ zero)))))

(= (inspect-call $question)
   (let $route (interface:prefix &m $question 800000)
     (case $route
       (((Prefix $key $q $answer $proof)
          (Result $answer (Replayed (== $route (interface:replay-prefix &m $question $route 800000)))))
        ($bad $route)))))

; There is no domain for y yet.
!(type:infer (App (fn x (fn y (Pair x y))) zero))
!(inspect-call &one)
!(inspect-call &both)
!(inspect-call &return)
!(inspect-call &path)

; The argument a was written outside both x and y. It retains its
; original type A even though a nested call supplies y locally.
!(type:infer (fn A (Sort 0) (fn a A
     (App (App (fn x (App (fn y (fn z (Refl z))) x)) zero) a))))

; An unused operand must still type check.
!(type:infer (App (App (fn x (fn y (Refl x))) zero) (App zero zero)))

; Neither identity supplies its own domain. Keep the written types
; at the two use sites as well as the exact unannotated residual.
!(bind! &twice (quote (Call (fn f (Pi g (Pi x Nat Nat) (Pi y Nat Nat))
      (fn h (Pi z Nat Nat) (App f h))) ((fn g g) (fn a a)) ())))
!(inspect-call &twice)
