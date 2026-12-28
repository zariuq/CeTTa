; Typed incidence. An edge is a node that can occur at the end of
; another edge. A port's position is local to its source and role.
!(import! &self relay (answers))

(= (graph:sort $g $type)
   (count (transform:commit-one $g (absent (Kind $type)) (Kind $type))))
(= (graph:node $g $id $type $data)
   (count (transform:commit-one $g
     (, (read (Kind $type)) (absent (Node $id $other $old)))
     (Node $id $type $data))))
(= (graph:role $g $source $role $target $law)
   (if (or (== $law bag) (or (== $law set) (== $law sequence)))
       (count (transform:commit-one $g
         (, (read (Kind $source)) (read (Kind $target))
            (absent (Role $source $role $old $previous)))
         (Role $source $role $target $law)))
       0))

; A set admits a target at most once. A bag or sequence only
; requires a fresh position. Either check is part of the firing.
(= (graph:attach $g $edge $role $rank $end)
   (case (match $g (, (Node $edge $s $x) (Role $s $role $t $mode)) $mode)
     ((Empty 0)
      ($law
       (let $sources (if (== $law set)
         (quote (, (read (Node $edge $a $left)) (read (Node $end $b $right))
                   (read (Role $a $role $b set))
                   (absent (Port $edge $role $rank $anything))
                   (absent (Port $edge $role $pos $end))))
         (quote (, (read (Node $edge $a $left)) (read (Node $end $b $right))
                   (read (Role $a $role $b $law))
                   (absent (Port $edge $role $rank $anything)))))
         (count (transform:commit-one $g $sources (Port $edge $role $rank $end))))))))
(= (graph:occurrences $g $edge $role)
   (match $g (Port $edge $role $rank $end) (Occurrence $edge $role $rank $end)))
(= (graph:payload $g $id) (match $g (Node $id $type $data) $data))
(= (graph:members $g $edge $role)
   (match $g (Port $edge $role $position $target) $target))
(= (graph:ranked $g $edge $role)
   (match $g (Port $edge $role $position $target) (At $position $target)))
(= (graph:view $g $edge $role)
   (let $mode (match $g (, (Node $edge $s $x) (Role $s $role $t $law)) $law)
     (if (== $mode sequence)
         (map-atom (answers (quote (graph:ranked $g $edge $role))) (At $pos $item) $item)
         (answers (quote (graph:members $g $edge $role))))))

; A note cites a port occurrence, not merely its content. A matched
; observation can have several grounds without becoming several facts.
(= (graph:note $g (Occurrence $edge $role $rank $end) $source $evidence)
   (count (transform:commit-one $g
     (, (read (Port $edge $role $rank $end))
        (absent (Note $edge $role $rank $end $source $evidence)))
     (Note $edge $role $rank $end $source $evidence))))
(= (graph:grounds $g (Occurrence $edge $role $rank $end))
   (match $g (Note $edge $role $rank $end $source $proof)
          (Supported $source $proof)))

; Frontier is deliberately visible: a finite view cannot decide
; equality of all future observations, nor justify circular reasoning.
(= (graph:unfold $g $node $role $fuel)
   (if (<= $fuel 0) (Frontier $node)
       (let* (($item (graph:payload $g $node))
              ($children (graph:view $g $node $role)))
         (Branch $item
            (map-atom $children $child (graph:unfold $g $child $role (- $fuel 1)))))))
