; Two observations of an inquiry at horizon k+1. The caller needs a
; sample with a witness at that horizon. The right reply is at k.
!(import! &self relay_inspection)
!(bind! &base (module:install (quote (Source
    (Record (: Inquiry (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
       (Constructors
          (noted (Pi A (Sort 0) (Pi n Nat (Pi sample A (Inquiry A n)))))
          (survey (Pi A (Sort 0) (Pi k Nat
             (Pi more (Pi j Nat (Sigma l (Inquiry A j) (Inquiry A k)))
               (Inquiry A (succ k))))))))))
    (Record (: sealed (Opaque (Inquiry Nat zero) (noted Nat zero zero))))
    (Record (: test (Definition (Inquiry Nat (succ zero))
         (survey Nat zero (fn j (Pair (noted Nat j j) (Ref sealed)))))))))))

; A strict application asks for both replies, even though its result
; is the first one.
!(bind! &doc (quote (Source
  (Record (: rec.both (Pi A (Sort 0) (Pi n Nat (Pi x (Inquiry A n)
       (Sigma a A (Id Nat n n)))))))
  (Record (= (rec.both $A $n (noted $A $n $a)) (Pair $a (Refl $n))))
  (Record (= (rec.both $A (succ $k) (survey $A $k $more))
     (App (App (fn x (Sigma a $A (Id Nat (succ $k) (succ $k)))
                 (fn y (Sigma a $A (Id Nat $k $k)) x))
              (rec.both $A (succ $k) (Fst (App $more (succ $k)))))
          (rec.both $A $k (Snd (App $more (succ $k))))))))))

; In the second clause the right call occurs inside checked syntax.
; It becomes a reference there, not a second live pattern match.
!(bind! &hold (quote (Source
  (Record (: rec.first (Pi A (Sort 0) (Pi n Nat (Pi x (Inquiry A n)
       (Sigma a A (Id Nat n n)))))))
  (Record (= (rec.first $A $n (noted $A $n $a)) (Pair $a (Refl $n))))
  (Record (= (rec.first $A (succ $k) (survey $A $k $more))
     (App (App (fn x (Sigma a $A (Id Nat (succ $k) (succ $k)))
                 (fn y (Sigma a $A (Id Nat $k $k)) x))
              (rec.first $A (succ $k) (Fst (App $more (succ $k)))))
          (Ann (Sigma a $A (Id Nat $k $k)) (rec.first $A $k (Snd (App $more (succ $k)))))))))))

; Submit both translations and their inspection families together.
!(bind! &set (inspect:batch Shared &base
    (cons-atom (On Inquiry &doc) (cons-atom (On Inquiry &hold) ()))))
!(bind! &m (let (Inspections ($a $b)) &set (inspect:module $a)))
!(module:query &m (quote (type:equal (Pi A (Sort 0) (Pi n Nat (Pi x (Inquiry A n)
       (Sigma a A (Id Nat n n))))) (Ref rec.both) (Ref rec.first))))
!(bind! &trial (quote (Nat (succ zero) (Ref test))))
!(let (Inspections ($strict $first)) &set (inspect:compare $strict &trial))
!(let (Inspections ($strict $first)) &set (inspect:compare $first &trial))

; The opaque reply has been replaced by a constructor.
!(bind! &open (quote (Nat (succ zero)
    (survey Nat zero (fn j (Pair (noted Nat j j) (noted Nat zero zero)))))))
!(let (Inspections ($strict $first)) &set (inspect:compare $strict &open))
!(let (Inspections ($strict $first)) &set (inspect:compare $first &open))
