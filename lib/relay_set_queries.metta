; Finite presentations: retain the row and its occurrence order.
; A view or a class is not a finite presentation. Check the source
; reading even if the destination alone would accept the graph.
!(import! &self relay_perspectives)

(= (set:across $source $target)
   (if (set:closed (quote ($source $target)))
      (case (set:read $source)
        (((Material $from $i $rows) (set:interpret (Picture $i $rows) $target))
         ($other $other)))
      (Unresolved open route)))

; The certificate concerns the original numbered rows, not just
; equivalent representatives. Check the same evidence at both ends.
(= (set:carry $op $a $b $proof $target)
   (if (set:closed (quote ($op $a $b $proof $target)))
     (if (set:check $op $a $b $proof)
       (case (set:across $a $target)
         (((Material $m $i $xs)
           (case (set:across $b $target)
             (((Material $n $j $ys)
               (let* (($x (Material $m $i $xs)) ($y (Material $n $j $ys)))
                 (if (set:check $op $x $y $proof)
                   (Carried $op $x $y $proof)
                   (Rejected destination))))
              ($other $other))))
          ($other $other)))
       (Rejected source))
     (Unresolved open route)))

; A logic-programming generator over concrete edges. Equal children
; reached at different slots remain different answers.
(= (set:each $source)
   (case (set:read $source)
      (((Material $mode $i $rows)
        (let* (($row (index-atom $rows $i))
               ($positions (set:indices $row))
               ($k (superpose $positions))
               ($j (index-atom $row $k)))
          (Witness (Occurrence $i member $k $j) (Material $mode $j $rows))))
       ($other $other))))

; To see d levels of each child ask for d+1 levels of the parent.
; This also works for a supplied observation or a perspective program.
(= (set:views $source $d)
   (if (set:nat $d)
     (let $whole (set:observe $source (+ $d 1))
        (if (set:shadow? $whole) (Views (set:children $whole)) $whole))
     (Invalid depth)))

; A report determines a fibre, not one preferred representative.
; Resolve only against the caller's concrete presentation.
(= (set:witnesses $source $view)
   (if (set:shadow? $view)
     (let (Shadow $d $tables) $view
       (case (set:each $source)
         (((Witness $slot (Material $mode $i $rows))
           (if (== (set:shadow-at (Repeated $rows) $i $d) $view)
               (Witness $slot (Material $mode $i $rows)) (fail)))
          ($other $other))))
     (Invalid shadow)))

; The callback receives only a child report, never a row identifier.
; No result, several results, and non-Boolean predicates are not false.
(= (set:on-views $op $source $d $f)
   (case (set:views $source $d)
     (((Views $children)
       (let $result
         (foldl-atom $children (Results ()) $acc $view
           (case $acc
             (((Results $xs)
               (case (answers:values (reify ($f $view)))
                 ((($y) (if (if (== $op Image) (set:shadow? $y) (ev:has (True False) $y))
                            (Results (ev:insert $xs $y))
                            (Invalid result)))
                  ($bad (Unresolved answers $bad)))))
              ($bad $bad))))
         (case $result
           (((Results $xs)
             (case $op
                ((Some (ev:has $xs True))
                 (Every (not (ev:has $xs False)))
                 (Image (Views (sort-atom $xs)))
                 ($other (Invalid operation)))))
            ($bad $bad)))))
      ($other $other))))
(= (set:some-at $source $d $f) (set:on-views Some $source $d $f))
(= (set:all-at $source $d $f) (set:on-views Every $source $d $f))
(= (set:image-at $source $d $f) (set:on-views Image $source $d $f))
