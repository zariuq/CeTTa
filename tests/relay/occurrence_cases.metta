; Additional packets for the independent reader. Load occurrences.metta first.
!(import! &self formation)
!(import! &self lists (List))
(= (ask-path $m $p $t)
   (family:packet $m Occurs $p $t (path:infer $m $p)))
!(ask-path &s &left &type)
!(ask-path &s &right &type)
!(let (Has $p $t) (hop:claim &before &saved) (ask-path &s $p $t))
!(let (Has $p $t) (hop:claim &before &gone) (ask-path &s $p $t))
!(let* (((Rebuilt $i $next) (hop:rebuild &before &after &saved))
        ((Has $p $t) (hop:claim &after $next)))
     (ask-path &s $p $t))

; The extra constructor gives another valid signature, but not the
; ordinary material list interpretation.
!(bind! &alt
   (let (Declarations (: List (Inductive $n $k $cs)) $ds) (formation:source (List Occurs))
     (let $more (cons-atom Constructors (cons-atom (quote (gap (Pi A (Sort 0) (List A)))) (cdr-atom $cs)))
       (module:install (quote (Source
            (Record (: List (Inductive $n $k $more))) (Record $ds)))))))
!(ask-path &alt (quote (first-at Nat zero (gap Nat))) (quote (Occurs Nat zero (cons Nat zero (gap Nat)))))
!(ask-path &alt &left &type)

!(import! &self vectors (Cons Nil Vec))
!(bind! &v (math:freeze))
!(let $p (quote (Cons (List Nat) zero (nil Nat) (Nil (List Nat))))
    (family:packet &v Vec $p (quote (Vec (List Nat) (succ zero))) (family:infer &v Vec $p 60000)))
!(let $p (quote (cons (Vec Nat zero) (Nil Nat) (nil (Vec Nat zero))))
    (family:packet &v List $p (quote (List (Vec Nat zero))) (family:infer &v List $p 60000)))
