; The same equations serve as a live function and as the source of
; the induction program. The recursive call is on the tail at length k.
!(import-as! &self family-equations ind)
!(import! &self formation (kernel:review-in))
!(bind! &vec (module:install (quote (Source (Record (: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
     (Constructors
       (Nil (Pi A (Sort 0) (Vec A zero)))
       (Cons (Pi A (Sort 0) (Pi n Nat (Pi x A (Pi xs (Vec A n) (Vec A (succ n)))))))))))))))
!(bind! &doc (quote (Source
  (Record (: rec.map (Pi A (Sort 0) (Pi B (Sort 0) (Pi f (Pi x A B) (Pi n Nat (Pi v (Vec A n) (Vec B n))))))))
  (Record (= (rec.map $A $B $f zero (Nil $A)) (Nil $B)))
  (Record (= (rec.map $A $B $f (succ $k) (Cons $A $k $x $xs))
   (Cons $B $k (App $f $x) (rec.map $A $B $f $k $xs)))))))
!(bind! &m (ind:install &vec Vec &doc))

!(module:query &m (quote (rec.map Nat Nat (fn i Nat (succ i)) (succ (succ zero)) (Cons Nat (succ zero) zero (Cons Nat zero (succ zero) (Nil Nat))))))
!(module:query &m (quote (Ref rec.map Nat Nat (fn i Nat (succ i)) (succ (succ zero)) (Cons Nat (succ zero) zero (Cons Nat zero (succ zero) (Nil Nat))))))
!(module:query &m (quote (type:infer
   (Ref rec.map.Cons Nat Nat (fn i Nat (succ i)) zero (succ zero) (Nil Nat)))))

; Ask about all lengths and all functions, not just this application.
!(bind! &laws (quote
  ((Has (Ref rec.map.Nil)
     (Pi A (Sort 0) (Pi B (Sort 0) (Pi f (Pi x A B)
       (Id (Vec B zero) (Ref rec.map A B f zero (Nil A)) (Nil B))))))
   (Has (Ref rec.map.Cons)
     (Pi A (Sort 0) (Pi B (Sort 0) (Pi f (Pi x A B)
       (Pi k Nat (Pi x A (Pi tail (Vec A k)
         (Id (Vec B (succ k))
           (Ref rec.map A B f (succ k) (Cons A k x tail))
           (Cons B k (App f x) (Ref rec.map A B f k tail)))))))))))))
!(kernel:review-in host:relay-kernel "kernel" &m &laws)
