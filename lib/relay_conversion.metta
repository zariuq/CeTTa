; A service may establish equality in a named region. A failure to
; establish it is not evidence that the two terms differ.
(= (conv:audit $service $authority $articles)
   (case ($service $articles)
     (((Compared $who $rows)
       (if (== $who $authority)
           (if (== (size-atom $rows) (size-atom $articles))
               (Audited $who $rows) Incomplete)
           WrongAuthority))
      ($other Unavailable))))

(= (conv:compare $service $authority $level $fuel $T $x $y)
   (conv:submit $service $authority (quote (Compare $level $fuel $T $x $y))))

; As in formation, pass fuel alone or (Levels fuel recursion carrier motive).
(= (conv:compare $service $authority $options $T $x $y)
   (conv:submit $service $authority (quote (Compare $options $T $x $y))))

; Both readings start from the same closed article, never from a
; separately supplied verdict or a second copy of the proposed terms.
(= (conv:submit $service $authority $q)
   (case (scope:generalize $q)
     (((Contextual 0 $closed)
       (let $own (case $closed
               (((Compare $options $T $x $y) (type:equal $T $x $y))
                ((Compare $level $fuel $T $x $y) (type:equal $T $x $y))
                ($bad NotAComparison)))
         (if (== $own NotAComparison) NotAComparison
           (Comparison $own (conv:audit $service $authority (cons-atom $closed ()))))))
      ($open OpenQuery))))

; The service receives the actual readout, not the name of a
; mutable declaration to look up in its own world.
(= (conv:induction $service $authority $name)
   (let $row (type:induction $name)
     (case $row
       (((Induction $id $body)
          (Paths $id (conv:audit $service $authority (cons-atom $row ()))))
        ($other $other)))))
