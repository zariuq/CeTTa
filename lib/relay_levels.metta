!(import-as! &self mathematics math)

; An instance is a fresh, checked mathematical module. Raising the
; declared sorts is a source transformation, not a new conversion.
; Keep Nat in the shared basis. Never rewrite a quoted program.
(= (level:natural $x)
   (if (== (get-metatype $x) Grounded)
      (let $bits (integer:bit-length $x)
         (if (== (get-metatype $bits) Grounded) (>= $x 0) False))
      False))
(= (level:lift $k $cut)
   (case (scope:view $cut)
     (((Children $parts)
        (let ($head $args) (decons-atom $parts)
          (case (scope:view $head)
            (((Leaf Sort)
              (case $args
                ((($num)
                   (case (scope:view $num)
                      (((Leaf $n)
                         (if (level:natural $n)
                            (let $m (scope:make $cut (Leaf (+ $n $k)))
                              (scope:make $cut (Children ($head $m))))
                            InvalidLevel))
                       ($bad InvalidLevel))))
                 ($bad InvalidLevel))))
             ((Leaf quote) ContainsQuotation)
             ($other (level:fields $k $cut $parts))))))
      ((Bound $i) $cut)
      ((Leaf $v) $cut)
      ($bad InvalidScope))))

(= (level:fields $k $cut $parts)
   (let* (($fields (map-atom $parts $child (level:lift $k $child)))
          ($ready (foldl-atom $fields Ready $ok $piece
                     (case $piece
                       (((Contextual $n $body) $ok)
                        ($error $error))))))
      (if (== $ready Ready)
          (scope:make $cut (Children $fields)) $ready)))

(= (level:instance $k)
    (if (level:natural $k)
      (let* (($math (math:document ()))
             ($source (module:install $math)))
        (case $source
          (((Unadmitted $why) (Unadmitted $why))
           ($valid
             (case (level:lift $k (Contextual 0 $math))
               (((Contextual 0 $raised) (module:install $raised))
                ($problem $problem)))))))
      InvalidLevel))
