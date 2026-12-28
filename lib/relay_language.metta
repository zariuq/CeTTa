; A language presentation is data. Elaboration produces ordinary
; declarations in a fresh Space; the caller explicitly enters the result.
(= (lang:elaborate $source)
   (case $source
     (((Rewrite $label $pattern $body) (quote (Declared (= $pattern $body))))
      ((Binders $name $signature) (quote (Declared (: $name $signature))))
      ((Demand $name $order) (quote (Declared (: (Strategy $name) $order))))
      ((Signature $name $type) (quote (Declared (: $name $type))))
      ((Fact $atom) (quote (Declared $atom)))
      ($unknown (quote (Obligation $unknown))))))

(= (lang:emit (Building $s) $d)
   (case (lang:elaborate $d)
     (((Declared $atom)
        (let* (($_ (add-atom $s $atom))
               ($_ (add-atom $s (Authored $d $atom))))
           (Building $s)))
      ((Obligation $reason) (Obligation $reason)))))
(= (lang:emit (Obligation $reason) $d) (Obligation $reason))

(= (lang:compile (Language $name $declarations))
   (new $module
     (case (foldl-atom $declarations (Building $module) $s $d (lang:emit $s $d))
       (((Building $target)
          (let $_ (in $target (quote ready)) (LanguageSpace $name $target)))
        ((Obligation $reason) (Obligation $reason))))))

(= (lang:run (LanguageSpace $name $space) $program) (in $space (run $program)))
(= (lang:describe (LanguageSpace $name $space)) (match $space (Authored $source $atom) $source))
(= (lang:change (LanguageSpace $name $space) $old $new)
   (let* (((Declared $left) (lang:elaborate $old))
          ((Declared $right) (lang:elaborate $new)))
         (if (empty? (transform:commit-one $space (, (take $left) (take (Authored $old $left)))
                                  (, $right (Authored $new $right))))
             Unchanged Changed)))
