; The same equations serve as a live function and as the source of
; the induction program. The recursive call is on the tail at length k.
!(import-as! &self family-equations ind)
!(import! &self formation (kernel:review-in))
!(import! &self level)
!(import-as! &self equations eqs)
!(bind! &vec (module:install (quote (Source (Record (: Vec (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
     (Constructors
       (Nil (Pi A (Sort 0) (Vec A zero)))
       (Cons (Pi A (Sort 0) (Pi n Nat (Pi x A (Pi xs (Vec A n) (Vec A (succ n)))))))))))))))
!(bind! &doc (quote (Source
  (Record (: rec.map (Pi A (Sort 0) (Pi B (Sort 0) (Pi f (Pi x A B) (Pi n Nat (Pi v (Vec A n) (Vec B n))))))))
  (Record (= (rec.map $A $B $f zero (Nil $A)) (Nil $B)))
  (Record (= (rec.map $A $B $f (succ $k) (Cons $A $k $x $xs))
   (Cons $B $k (App $f $x) (rec.map $A $B $f $k $xs)))))))

; A second operation and its proof by induction. All three sets of
; equations generate definitions and laws in the same signature.
!(bind! &items (quote (
   (On Vec (Source
     (Record (: rec.length (Pi A (Sort 0) (Pi n Nat (Pi v (Vec A n) Nat)))))
     (Record (= (rec.length $A zero (Nil $A)) zero))
     (Record (= (rec.length $A (succ $k) (Cons $A $k $x $xs)) (succ (rec.length $A $k $xs))))))
   (On Vec (Source
     (Record (: rec.length-is-index (Pi A (Sort 0) (Pi n Nat (Pi v (Vec A n)
        (Id Nat (rec.length A n v) n))))))
     (Record (= (rec.length-is-index $A zero (Nil $A)) (Refl zero)))
     (Record (= (rec.length-is-index $A (succ $k) (Cons $A $k $x $xs))
        (J Nat (rec.length $A $k $xs)
          (fn y (fn p (Id Nat (succ (rec.length $A $k $xs)) (succ y))))
          (Refl (succ (rec.length $A $k $xs)))
          $k (rec.length-is-index $A $k $xs)))))))))
!(bind! &m (ind:library &vec (cons-atom (On Vec &doc) &items)))
!(bind! &xs (quote (Cons Nat (succ zero) zero (Cons Nat zero (succ zero) (Nil Nat)))))
!(let $v &xs
   (module:query &m (quote (rec.length-is-index Nat (succ (succ zero))
      (rec.map Nat Nat (fn i Nat (succ i)) (succ (succ zero)) $v)))))
!(let $v &xs
    (module:query &m (quote (rec.length Nat (succ (succ zero)) $v))))
!(let $v &xs
    (module:query &m (quote (Ref rec.length Nat (succ (succ zero)) $v))))
!(let $v &xs
    (module:query &m (quote (rec.length-is-index Nat (succ (succ zero)) $v))))
!(let $v &xs
    (module:query &m (quote (Ref rec.length-is-index Nat (succ (succ zero)) $v))))

; Every map preserves length. Neither the element types nor the
; function, index or vector is supplied at the time of this check.
!(bind! &proof (quote (fn A (fn B (fn f (fn n (fn v
    (Ref rec.length-is-index B n (Ref rec.map A B f n v)))))))))
!(bind! &claim (quote
    (Pi A (Sort 0) (Pi B (Sort 0) (Pi f (Pi x A B) (Pi n Nat (Pi v (Vec A n)
       (Id Nat (Ref rec.length B n (Ref rec.map A B f n v)) n))))))))
!(let* (($t &proof) ($T &claim))
   (case (module:query &m (quote (type:check $t $T)))
     (((Answers ((Checked $type))) Checked) ($bad $bad))))
!(kernel:review-in host:relay-kernel "kernel" &m (cons-atom (Has &proof &claim) ()))

; A station can report twice. Build the vector only from a completed
; enumeration of natural-valued readings. A new reading can change the
; survey while the theorem about the retained vector is unchanged.
(= (survey:record (Readings $n $xs) $x)
   (let $item (foldl-atom (range-atom 0 $x) zero $k $i (succ $k))
      (Readings (succ $n) (Cons Nat $n $item $xs))))
(= (survey:finish $module $first $second)
   (case ($first $second)
      ((((Page $early more) (Page $late complete))
         (let $all (eqs:append $early $late)
            (if (foldl-atom $all True $ok $v (and $ok (level:natural $v)))
                (survey:measure $module $all) WrongReading)))
       ($incomplete Incomplete))))
(= (survey:measure $module $all)
   (let* (($back (foldl-atom $all () $acc $x (cons-atom $x $acc)))
          ((Readings $n $v) (foldl-atom $back (Readings zero (Nil Nat))
                 $acc $x (survey:record $acc $x))))
     (module:query $module (quote (rec.length-is-index Nat $n
           (rec.map Nat Nat (fn i Nat (succ i)) $n $v))))))
!(bind! &readings (new-space))
!(add-atom &readings (reading north 1))
!(add-atom &readings (reading north 1))
!(add-atom &readings (reading south 0))
!(bind! &scan (search (amb (match &readings (reading north $x) $x)
                          (match &readings (reading south $x) $x))))
!(work:schedule &scan dfs)
!(bind! &early (take &scan 1))
!(add-atom &readings (reading south 2))
!(bind! &review (work:revalidate &scan))
!(let $status &review $status)
!(bind! &late (if (== &review revalidated) (take &scan 10) &review))
!(survey:finish &m &early &late)
!(add-atom &readings (reading north 0))
!(work:revalidate &scan)
!(survey:finish &m &early &late)
