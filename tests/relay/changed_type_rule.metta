; A counterexample to identifying a theory by a proof name.
; Read Dependent.module once and change just one conclusion in memory.
; Only the guest reads the edited rules. The installed checker keeps
; its own rules. Both readings use the same term and proof syntax.
!(import! &self checker)
!(import! &self syntax)
!(import! &self guest)
!(import! &self str)
!(import! &self system)
!(import! &self theory)

(= (change $source)
   (let ($before $after)
       (str:split "Initial . s:Stage |- infer(s,\"Zero\",\"Nat\");" $source)
     (str:join "Initial . s:Stage |- infer(s,\"Zero\",\"Bool\");" (quote ($before $after)))))

!(bind! &proof (quote (proof:AtHome (proof:Initial Here))))
!(bind! &ports (syntax:goals DependentProofs))
!(bind! &installed (checker:open DependentProofs))
!(bind! &edited
   (let $source (document:text &source)
      (guest:firings (if (== (system:args) (quote (original))) $source (change $source))
                     "Core" Proofs)))

(= (replies $q)
   (let* (((Compiled $_n $_frames $image) &edited)
          ((Ready $prepare) &ports)
          ((Report $answers (Unproved $failed) (Withheld 0) (Waiting 0))
            (guest:replies $image ($prepare $q) 5000)))
     $answers))

!(let* (($p &proof)
        ((Ready $ask) &installed)
        ($edition ($ask Edition))
        ((Checker $profile $rules $decls $modes) $edition)
        ((Compiled $_n $_frames $image) &edited)
        ($key (sha256 $image))
        ($guest (quote (Checker $profile (GuestRules $key) $decls $modes)))
        ($q (quote (Infer (has $p) 5000)))
        ((Inferred DependentProofs (has $p $x $a)) ($ask $q))
        (((answer $raw $type)) (replies $q))
        ($y (theory:read-result $raw))
        ($b (theory:read-result $type))
        ($original (quote (For (has $p $x $a) 5000)))
        ($changed (quote (For (has $p $y $b) 5000))))
   (Claims (Installed $x $a ($ask (quote (At $edition $original))) ($ask $changed))
           (Guest $y $b (replies $original) (replies $changed))
           (AtGuestEdition ($ask (quote (At $guest $changed))))))
