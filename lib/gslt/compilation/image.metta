; Neither a metavariable of the client nor a binder is a variable of
; the host language. Mark every tuple as data before reading it, including
; tuples whose head has a meaning to the host. Restore the exact names.
(= (image:unused $text $stem)
   (case (str:find $text $stem)
     (((TextNotFound $_) $stem)
      ($offset (if (== (get-type $offset) Number)
                   (image:unused $text (str:concat $stem "_"))
                   (gslt:bad "expected program text for a fresh prefix" $stem))))))
(= (image:replace $text $before $after)
   (str:join $after (str:split $before $text)))
(= (image:read $text $mark)
   (let $data (image:replace (image:replace $text "$" $mark) "(" "(image:node ")
     (parse (gslt:format "({})" $data))))
(= (image:raw $term)
   (image:replace (image:replace (repr $term) "(image:node)" "()") "(image:node " "("))
(= (image:fields $term) (let* ((($_ $tail) (decons-atom $term)) (($_2 $args) (decons-atom $tail))) $args))
(= (image:head $term)
   (if (== (get-metatype $term) Expression)
       (if (> (size-atom $term) 1) (index-atom $term 1) none)
       none))

(= (image:label $mark $name)
   (image:replace (image:replace (str:concat $name "") $mark "$") "(image:node " "("))
