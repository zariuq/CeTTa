; Compare a fresh proof with a reference to the same declared proof.
; Both programs install the declaration, including when it is unused.
; The projection still requires the other component to be well typed.
!(import! &self system)
!(import! &self str)

(= (declarations $n)
   (quote (Source
    (Record (: iterate (Definition (Pi x Nat Nat)
        (fn x (IndG Nat (Params) (fn k Nat)
          (Cases (Case zero zero) (Case succ (fn p (fn ih (succ ih)))))
          (Indices) x)))))
    (Record (: proof (Definition (Id Nat (Ref iterate $n) $n) (Refl $n)))))))

(= (question $proof)
   (quote (type:infer (Fst (Pair zero $proof)))))

(= (repeat-use $module $ask $remaining)
   (if (== $remaining 0) Checked
     (case (module:query $module $ask)
       (((Answers ((Typed Nat))) (repeat-use $module $ask (- $remaining 1)))
        ($other (Unexpected $other))))))

(= (elapsed $module $ask $uses)
   (let* (($start (system:monotonic-ns))
          ($result (repeat-use $module $ask $uses))
          ($end (system:monotonic-ns)))
     (ElapsedNs (- $end $start) $result)))

(= (compare run $doc $uses $direct $reference)
   (let $m (module:install $doc)
     (case (module:query $m (question (quote (Refl (succ False)))))
       (((Answers ((Rejected $why $term)))
          (Uses $uses (Direct (elapsed $m $direct $uses))
                      (Named (elapsed $m $reference $uses))))
        ($bad (Unexpected $bad))))))

; Emit complete programs when the measurement includes reading source.
(= (document $doc $uses $q)
   (let $asks (map-atom (range-atom 0 $uses) $i (quote (Ask $q)))
     (source:write sexpr (union-atom $doc $asks))))
(= (compare emit $doc $uses $direct $reference)
   (amb (document $doc $uses $direct) (document $doc $uses $reference)))

(= (declaration-cost $mode $depth $uses)
   (if (and (>= $depth 0) (> $uses 0))
     (let $n (foldl-atom (range-atom 0 $depth) zero $a $i (quote (succ $a)))
       (compare $mode (declarations $n) $uses
                (question (quote (Refl $n))) (question (quote (Ref proof)))))
     ExpectedDepthAndPositiveCount))

(= (arguments $mode $d $n)
   (let* (($depth (str:concat $d "")) ($uses (str:concat $n "")))
     (if (and (and (> (str:char-length $depth) 0) (str:is-all-in digit $depth))
              (and (> (str:char-length $uses) 0) (str:is-all-in digit $uses)))
       (declaration-cost $mode (str:string->number $depth) (str:string->number $uses))
       ExpectedDepthAndPositiveCount)))

!(case (system:args)
   ((() (declaration-cost run 150 32))
    (($d $n) (arguments run $d $n))
    ((emit $d $n) (arguments emit $d $n))
    ($other (Usage depth uses))))
