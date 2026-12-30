!(include "square_law.metta")
!(import! &self system)

; With a selected mode, write just the program for that mode.
(= (plan:output $options $mode $page)
   (if (== $options ()) (plan:compile &self &measure &goal $page 3)
     (if (== $options (quote ($mode)))
       (case (plan:compile &self &measure &goal $page 3)
         (((Plan $_ $source) (println! $source))
          ($other $other)))
       (empty))))

!(bind! &options (system:args))
!(bind! &answer (case &options
  ((() (square:proof)) ((checked) (square:proof)) ((edited) (square:proof)) ($_ none))))
; Same caller, with the factorization withheld and then supplied.
!(plan:output &options ordinary none)
!(plan:output &options checked &answer)
; Coefficient three changes only the two interior answers.
!(remove-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (times $l $r))) (times $r $r))))
!(add-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (plus (times $l $r) (times $l $r)))) (times $r $r))))
!(if (== &options ()) (review &answer) (empty))
!(plan:output &options edited &answer)
!(case &options ((() ()) ((ordinary) ()) ((checked) ()) ((edited) ())
                  ($_ (Usage ordinary checked edited))))
