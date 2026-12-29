; The argument zero determines the omitted type Nat.
!(import! &self article)
!(import! &self theory)
(: id (Definition (Pi A (Sort 0) (Pi x A A))
      (fn A (Sort 0) (fn x A x))))

(= (prove $application)
   (let (Elaborated $type $term) (type:elaborate $application)
     (article:certify Dependent (quote (has $term $type)) 60000)))

; Infer both the term and its type from a proof alone.
!(bind! &answer (prove (quote (Ref id zero))))
!(let* (((Certified $page (has $proof $term $type)) &answer)
        ((Elaborated Nat $explicit) (type:elaborate (Ref id Nat zero)))
        ((Inferred $name (has $p $x $a)) (theory:infer $page (quote (has $proof)) 60000)))
   (Reconstructed (== $term $explicit) (== $term $x) $a (type:normal $x)))

; Both applications have type Nat. The proof of one cannot certify the other.
!(let* (((Certified $page $claim) &answer)
        ((has $proof $term $type) $claim)
        ((Elaborated $b $other) (type:elaborate (Ref id (succ zero)))))
   (Results (theory:check $page $claim 60000)
            (theory:check Dependent (quote (has $other $b)) 60000)
            (theory:check $page (quote (has $proof $other $b)) 60000)))

; A local hypothesis under two binders must still refer to the outer one.
!(let (Certified $page (has $proof $term $type))
      (prove (quote (fn x Nat (fn y Nat (Refl x)))))
   (theory:check $page (quote (has $proof (fn a Nat (fn b Nat (Refl a))) $type)) 60000))

; An untyped binder needs a supplied domain. The policies stay separate.
(: short-id (Definition (Pi A (Sort 0) (Pi x A A)) (fn A (fn x x))))
!(let* (((Elaborated $a $x) (type:elaborate (Ref short-id zero)))
        ($q (quote (has $x $a)))
        ((Certified $page $full) (article:certify ExplicitPaths $q 60000)))
   (Policies (theory:check Dependent $q 60000)
             (theory:check $page $full 60000)
             (theory:check DependentProofs $full 60000)))

; Prepare a closed Transform goal. Even a reflexivity proof must refer
; to a term of the page, never a helper of the compiler.
!(import! &self syntax)
!(let* (((Certified $page (has $proof $term $type)) &answer)
        ((Ready $send) (syntax:goals $page))
        ((Goal $target $query) ($send (quote (Infer (has $proof) 60000))))
        ((Goal $checked $text) ($send (quote (For (has $proof $term $type) 60000))))
        ($bad (quote (widens (proof:AtHomeInclusion (proof:SameShape Here Unknown)) Unknown Unknown))))
   (Prepared $target (== $target $checked) ($send (quote (For $bad 60000)))))

; Both equations give eight. The earlier proof still identifies its own program.
(: warmer (-> Nat Nat))
(= (warmer $n) (+ $n 1))
!(bind! &before (prove (quote (warmer 7))))
!(remove-atom &self (= (warmer $n) (+ $n 1)))
!(add-atom &self (= (warmer $n) (+ 1 $n)))
!(let* (((Certified $checker (has $proof $old $a)) &before)
        ((Certified $page (has $next $new $b)) (prove (quote (warmer 7))))
        ((Inferred $name (has $p $term $type)) (theory:infer $checker (quote (has $proof)) 60000)))
   (Revised (warmer 7) (== $term $old) (== $term $new)
            (type:equal Nat $old $new)
            (theory:check $page (quote (has $proof $new $b)) 60000)))
