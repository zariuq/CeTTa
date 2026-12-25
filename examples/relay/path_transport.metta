; Compare direct and composed actions on proofs between small types.
!(import! &self path)
!(import! &self formation)

!(bind! &small (quote (Sort 0)))
!(bind! &large (quote (Sort 2)))
!(bind! &direct (path:lift &small &large))
!(bind! &other (path:route &small (quote ((Sort 1) (Sort 2)))))
!(let* (((Has $f $T) &direct) ((Has $g $U) &other))
  (case (type:equal $T $f $g) (((Rejected $why $q) $why) ($r $r))))
!(let* (((Has $f $T) &direct) ((Has $g $U) &other))
   (bind! &agree (path:cohere &small &large $f $g)))
!(let (Has $h $T) &agree (type:normal (App (App (App $h Nat) Nat) (Refl Nat))))

; Reversing the second inclusion is not a valid route.
!(case (path:route &small (quote ((Sort 1) (Sort 0))))
    (((Rejected $why $q) (Refused $why)) ($other $other)))

; No declaration supplies either route as an assumption.
!(let* (($f &direct) ($g &other) ($h &agree))
    (case (formation:check-all host:formation "formation" (Levels 384 0 3 3)
             (quote (Declarations)) (quote ($f $g $h)))
      (((Audited $who ((Receipt $id $answer))) $answer) ($other $other))))
