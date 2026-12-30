; A suspended receiver and a historical reader share a proof prefix.
; The permission to act concerns the current ordinary function.
!(import! &self checker)
!(import! &self article)
!(import! &self guest)
!(import! &self theory)
!(import! &self system)

(: choose-end (-> Nat Nat Nat))
(= (choose-end $x $y) $x)
!(bind! &term (quote (fn x Nat (fn y Nat (Refl x)))))
!(bind! &goal (quote (Pi x Nat (Pi y Nat (Id Nat (choose-end x y) x)))))
(= (current)
   (let* (($p &term) ($t &goal)) (car-atom (type:check $p $t))))
!(current)

; Only the proof travels to the checker computed from the definition.
!(bind! &proof
   (let* (($q (article:question &self &term 3))
          ((Certified DependentProofs (has $p $t $a)) (article:certify Dependent $q 60000)))
     $p))
!(bind! &receiver (checker:open DependentProofs))
; With the argument probes, stop inside the first expansion, after
; matching an occurrence and before deciding the firing.
!(bind! &fine (== (system:args) (quote (probes))))
(= (start $request)
   (let (Ready $submit) &receiver
     (if &fine ($submit (quote (Search $request Probes)))
               ($submit (quote (Search $request))))))
(= (first-match $reader)
   (let $page (guest:visit $reader 1)
     (if (and &fine (== $page (quote (Page () paused))))
       (let (ProbeFrontier $n $steps $spent $left $states $met $fired $status) (work:view $reader)
         (if (== $met 0) (first-match $reader) $page))
       $page)))
!(bind! &work (let $p &proof (start (quote (Infer (has $p) 250000)))))
!(guest:visit &work 0)
!(first-match &work)
!(work:view &work)
!(bind! &history (work:fork &work))

; Attach the grant to the unfinished reader before handing it over.
!(bind! &desk (world:recorded (quote ((Waiting)))))
!(bind! &grant (world:grant &desk (Requires (Has &term &goal)
    (quote (Rule (take (Waiting)) (Sent))))))
!(bind! &proposal (propose &grant))
!(work:watch &work &grant &proposal)
!(work:fork &work)
!(bind! &recipient (work:transfer &work))
!(work:view &work)
!(add-atom &self (quote (= (unrelated $x) $x)))
!(guest:visit &recipient 1)
!(work:view &recipient)

; The same domain and codomain, but a different result.
!(remove-atom &self (quote (= (choose-end $x $y) $x)))
!(add-atom &self (quote (= (choose-end $x $y) $y)))
!(current)
!(guest:visit &recipient 250000)
!(commit &grant &proposal)
!(world:facts &desk)
!(work:cancel &recipient)

; Recovery at the original definition still works. Check all returned
; fields with the original proof and try exchanging the two binders.
!(let* (((Report ((answer $t $a)) (Unproved $n) (Withheld 0) (Waiting 0))
            (guest:visit &history 250000))
        ($old (theory:read-result $t))
        ($type (theory:read-result $a))
        ($p &proof)
        ((Ready $submit) &receiver)
        ($other (quote (fn x Nat (fn y Nat (Refl y))))))
    (Recovered (Has $old $type)
      ($submit (quote (For (has $p $old $type) 250000)))
      ($submit (quote (For (has $p $other $type) 250000)))))
!(work:view &history)
!(work:cancel &history)
