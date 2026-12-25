; A path into a list. A proof selects an occurrence, not merely a
; value. The element type can itself store occurrence identities.
!(import! &self lists (cons List))

(: Occurs (Inductive 1
   (Pi A (Sort 0) (Pi x A (Pi xs (List A) (Sort 0))))
   (Constructors
     (first-at (Pi A (Sort 0) (Pi x A (Pi xs (List A)
       (Occurs A x (cons A x xs))))))
     (past-one (Pi A (Sort 0) (Pi x A (Pi y A (Pi xs (List A)
       (Pi p (Occurs A x xs) (Occurs A x (cons A y xs)))))))))))
(: position-of (Definition
   (Pi A (Sort 0) (Pi x A (Pi xs (List A) (Pi p (Occurs A x xs) Nat))))
   (fn A (fn x (fn xs (fn p (IndG Occurs (Params A)
      (fn v (fn vs (fn h Nat)))
      (Cases (Case first-at (fn v (fn tail zero)))
             (Case past-one (fn v (fn w (fn tail (fn path (fn ih (succ ih))))))))
      (Indices x xs) p)))))))

(= (hop:path $a $entry $table $n)
   (let (cons $b $first $tail) $table
     (if (== $n 0) (first-at $a $entry $tail)
         (past-one $a $entry $first $tail (hop:path $a $entry $tail (- $n 1))))))
