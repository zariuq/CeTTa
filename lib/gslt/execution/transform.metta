; The direct and demand compilers can be loaded in either order. Both
; share this import so HE registers one set of Transform operations.
; Two registrations would give two results even for a single program.
!(import! &self tcalc)

(= (gslt:outgoing $sort $term)
   (format-args "(focus {} (e. {}) (r. (@ (answer (@apply r unit)))))" ($sort $term)))

; Observe a closed focus. A stuck choice of subterm does not establish
; normality. On every successful return, one branch records the source
; and another continues with the reduct. Both branches use the same space
; and budget. No term, binder or locally issued name is reparsed mid-run.
(= (gslt:focus-ends $text $sort $term $profile)
   (let* (($type (repr $sort))
          ($input (repr $term))
          ($again (gslt:outgoing $type "$next"))
          ($first (gslt:outgoing $type $input))
          ($source (format-args
            "{}\n(transform follow (take (origin $s) (answer $next)) (make (origin $next) {}))\n(transform record (take (origin $s) (answer $next)) (make (moved $s)))\n(origin {})\n{}\n"
            ($text $again $input $first))))
     (gslt:focus-observations (gslt:tuple-list (tcalc:outcomes $source $profile)) LNil LNil)))
(= (gslt:focus-successors $text $sort $term $profile)
   ; Pass the focus as syntax. The host can have its own definition of @.
   (let $reply (tcalc:outcomes-with $text $profile ((focus $sort (e. $term) (r. (@ (answer (@apply r unit)))))))
     (gslt:focus-observations (gslt:tuple-list $reply) LNil LNil)))
(= (gslt:focus-observations LNil $points $moved) (unfinished LNil))
(= (gslt:focus-observations (LCons $line $rest) $points $moved)
   (case $line
     (((explored $_ $_1 (finished true) $_2)
       (complete (gslt:dedup (gslt:filter-out (gslt:reverse $points) $moved))))
      ((outcome (moved $from)) (gslt:focus-observations $rest $points (LCons $from $moved)))
      ((outcome (answer $to)) (gslt:focus-observations $rest (LCons $to $points) $moved))
      ((outcome $a (origin $here)) (gslt:focus-observations $rest (LCons $here $points) $moved))
      ((outcome (origin $here) $a) (gslt:focus-observations $rest (LCons $here $points) $moved))
      ($_ (gslt:focus-observations $rest $points $moved)))))
