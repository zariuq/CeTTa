; Named input comes from the caller. Imports come from the guest profile.
!(import! &self tcalc)
!(import! &self tcalc (dk:tcalc))
(= (dk:load-text $parser $name $text)
   (case (dk:tcalc)
     (((tcalc:refused $why) (tcalc:refused $why))
      ((tcalc:unavailable $why) (tcalc:unavailable $why))
      ((tcalc:incomplete $why) (tcalc:incomplete $why))
      ($s
        (case (tcalc:declare $s MODULE_NAME (cons-atom $name ()))
         ((True (case (dk:read-text $s $parser $text)
                  (((dk:checked $last) (dk:module $s $last)) ($stop $stop))))
          ($stop $stop)))))))
