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
   (let* (($own (type:equal $T $x $y))
          ($q (quote (Compare $level $fuel $T $x $y)))
          ($audit (conv:audit $service $authority (cons-atom $q ()))))
      (Comparison $own $audit)))

; The service receives the actual readout, not the name of a
; mutable declaration to look up in its own world.
(= (conv:induction $service $authority $name)
   (let $row (type:induction $name)
     (case $row
       (((Induction $id $body)
          (Paths $id (conv:audit $service $authority (cons-atom $row ()))))
        ($other $other)))))
