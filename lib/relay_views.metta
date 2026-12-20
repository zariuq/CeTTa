!(import! &self relay_math)

; A view carries a local type and a map into a shared type, both
; specialized to the question being asked. Recheck the exported value
; in the receiver. An unknown, rejected or malformed view is visible
; but never contributes a value to the agreement test.
(= (view:send $receiver $B $wire $view)
   (case $view
     (((View $id $schema $A $route)
         (case (scope:generalize $id)
           (((Contextual 0 $tag)
              (let $term (quote (App (Ann (Pi x $A $B) $route) $wire))
                (case (module:query $schema (quote (type:normal $term)))
                  (((Answers ((Normal $local $value)))
                     (case (module:query $receiver (quote (type:normal (Ann $B $value))))
                       (((Answers ((Normal $target $result))) (Accepted $tag $result))
                        ($why (NotImported $tag $why)))))
                   ((Answers ((Rejected $why $code))) (RejectedAt $tag $why))
                   ($waiting (UnresolvedAt $tag $waiting))))))
            ($bad InvalidLabel))))
      ($bad InvalidView))))

; Agreement here means identical normalized testimony up to renaming;
; e.g., two distinct witnesses of one proposition can still disagree.
(= (view:read $rows)
    (foldl-atom $rows NoReply $state $row
      (case $row
        (((Accepted $id $value)
           (case $state
             ((NoReply (Agrees $value))
              ((Agrees $prior) (if (=alpha $prior $value) $state Disagreement))
              ($else $state))))
         ($other $state)))))
(= (view:compare $receiver $B $wire $views)
   (if (== (get-metatype $views) Expression)
      (let $rows (map-atom $views $v (view:send $receiver $B $wire $v))
        (Readout (view:read $rows) $rows))
      InvalidViews))
