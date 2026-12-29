!(import! &self checker)
!(import! &self article)

; Only the proof is sent.
!(bind! &proof
   (let* (($q (article:question &self (quote (fn x Nat (fn y Nat (Refl x)))) 3))
          ((Certified DependentProofs (has $p $t $a)) (article:certify Dependent $q 60000)))
      $p))

!(let* (((Ready $ask) (checker:open DependentProofs))
        ($p &proof)
        ($early ($ask (quote (Infer (has $p) 0))))
        ((Inferred $page (has $w $term $type)) ($ask (quote (Infer (has $p) 250000))))
        ($other (quote (fn x Nat (fn y Nat (Refl y))))))
    (Result $early (Has $term $type) (SameProof (== $w $p))
            ($ask (quote (For (has $p $other $type) 250000)))))
