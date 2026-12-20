; A simultaneous assignment. Every right side belongs to the caller's
; scope, so a lookup never substitutes into another supplied value.
(= (proof:index $keys $name)
   (if (== $keys ()) (empty)
       (let ($here $more) (decons-atom $keys)
         (if (== $here $name) 0 (+ 1 (proof:index $more $name))))))

(= (proof:environment $names $values)
   (let* ((true (== (size-atom $names) (size-atom $values)))
          (true (== (size-atom $names) (size-atom (unique-atom $names)))))
     (Assignment $names $values)))

(= (proof:lookup (Assignment $names $values) $name)
   (index-atom $values (proof:index $names $name)))

(= (proof:instantiate (Scheme $names $body) $values)
   (let $env (proof:environment $names $values)
     ($body (|-> ($name) (proof:lookup $env $name)))))
