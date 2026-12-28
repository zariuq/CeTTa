; Distinguish a result that every branch excludes from one that just
; the current major does not reach. The two equations below project the
; two minor premises. Each table trial replaces exactly one component.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (kind) (known (Sort (Succ Zero))))
(= (s) (kernel:name ("Bit")))
(= (r $op) (kernel:pair (s) $op))
(= (bit-type) (kernel:node (Const (s) ())))
(= (bit $tag) (kernel:node (Const (r $tag) ())))
(= (left) (bit "off"))
(= (right) (bit "on"))
(= (motive) (kernel:node (Lam (bit-type) (bit-type))))
(= (bit-cases $op $m $u $v) (kernel:apply (bit $op) ($v $u $m)))
(= (split-bits) (bit-cases "rec" (motive) (left) (left)))
(= (major) (kernel:node (Local 0 (bit-type))))
(= (header $cs $np $ni $nn $rec)
   (Inductive (s) (Says $cs $np $ni $nn $rec false) ((r "off") (r "on"))))
(= (both) (header ((s)) 0 0 0 false))
(= (over-three $body)
   (kernel:node (Lam (kernel:node (Pi (bit-type) (kind)))
     (kernel:node (Lam (bit-type) (kernel:node (Lam (bit-type) $body)))))))
(= (rule $op $params $tag $at $result)
   (let* (($h (bit-cases $op (kernel:node (Bound 2)) (kernel:node (Bound 1)) (kernel:node (Bound 0))))
          ($lhs (over-three (kernel:node (App $h (bit $at))))))
     (Equation (r $op) (r $tag) $params $lhs (over-three $result) (kind))))
(= (on-rule $op) (rule $op () "on" "on" (kernel:node (Bound 0))))
(= (off-rule $op) (rule $op () "off" "off" (kernel:node (Bound 1))))
(= (standard)
   (kernel:each Add
     ((Constant (s) () (kind))
      (Constant (r "off") () (bit-type)) (Constant (r "on") () (bit-type))
      (both) (off-rule "rec") (on-rule "rec") (off-rule "other") (on-rule "other"))))
!(standard)

(= (bit-excludes $f $y) (kernel:branches (bit-type) $f (major) $y))
!(holds "both branches exclude the other value" (collapse (bit-excludes (split-bits) (right))))
!(answers "the last branch returns it"
   (collapse (bit-excludes (bit-cases "rec" (motive) (left) (right)) (right))) false)
!(answers "the first branch returns it"
   (collapse (bit-excludes (bit-cases "rec" (motive) (right) (left)) (right))) false)
!(refused "the constructor at different levels"
   (collapse (bit-excludes (split-bits) (kernel:node (Const (r "on") (Zero))))))
!(refused "merely having equations does not make a recursor"
   (collapse (bit-excludes (bit-cases "other" (motive) (left) (left)) (right))))
!(refused "the motive changes its domain"
   (collapse (bit-excludes (bit-cases "rec" (kernel:node (Lam (kind) (bit-type))) (left) (left)) (right))))
!(refused "the result type changes"
   (collapse (bit-excludes (bit-cases "rec" (kernel:node (Lam (bit-type) (kind))) (left) (left)) (right))))
!(holds "the declared enumeration" (collapse (kernel:enumeration (r "rec"))))
!(refused "another name" (collapse (kernel:enumeration (r "other"))))
!(answers "the equation at the first constructor"
   (collapse (kernel:observe-rule (kernel:node (App (bit-cases "rec" (motive) (left) (right)) (left)))))
   (left))
!(answers "the equation at the second constructor"
   (collapse (kernel:observe-rule (kernel:node (App (bit-cases "rec" (motive) (left) (right)) (right)))))
   (right))

(= (headers $value)
   (let* (($old (both)) ($_out (remove-atom &kernel:inductives $old)) ($_in (kernel:do Add $value))
          ($recognized (collapse (kernel:enumeration (r "rec"))))
          ($excluded (collapse (bit-excludes (split-bits) (right))))
          ($_undo (remove-atom &kernel:inductives $value)) ($_restore (kernel:do Add $old)))
     (Pair $recognized $excluded)))
!(answers "the name of the type" (collapse (headers (header ((r "other")) 0 0 0 false))) (Pair () ()))
!(answers "another member" (collapse (headers (header ((s) (r "other")) 0 0 0 false))) (Pair () ()))
!(answers "a parameter" (collapse (headers (header ((s)) 1 0 0 false))) (Pair () ()))
!(answers "an index" (collapse (headers (header ((s)) 0 1 0 false))) (Pair () ()))
!(answers "an auxiliary" (collapse (headers (header ((s)) 0 0 1 false))) (Pair () ()))
!(answers "a recursive type" (collapse (headers (header ((s)) 0 0 0 true))) (Pair () ()))

!(holds "restoring the header permits the split" (collapse (bit-excludes (split-bits) (right))))
(= (try-rule $new)
   (let* (($old (off-rule "rec")) ($_out (remove-atom &kernel:equations $old))
          ($_in (kernel:do Add $new)) ($result (collapse (bit-excludes (split-bits) (right))))
          ($_undo (remove-atom &kernel:equations $new)) ($_restore (kernel:do Add $old)))
     $result))
!(refused "a spurious level parameter"
   (try-rule (rule "rec" ((Param 0)) "off" "off" (kernel:node (Bound 1)))))
!(refused "the left side computes on the wrong constructor"
   (try-rule (rule "rec" () "off" "on" (kernel:node (Bound 1)))))
!(refused "the returned branch must match the admitted equation"
   (try-rule (rule "rec" () "off" "off" (right))))
!(holds "restoring the equation permits the split" (collapse (bit-excludes (split-bits) (right))))
; Inversion caches are sound only for an immutable file prefix.
; These two trials deliberately step outside that discipline.
(= (forget-inversions) (remove-atom &kernel:file (At "required" $_node $_type)))
(= (replace-type $old $new)
   (let* (($_clear (forget-inversions)) ($_out (remove-atom &kernel:constants $old)) ($_in (kernel:do Add $new))
          ($result (collapse (bit-excludes (split-bits) (right))))
          ($_again (forget-inversions)) ($_undo (remove-atom &kernel:constants $new)) ($_restore (kernel:do Add $old)))
     $result))
!(refused "every branch starts with its actual type"
   (replace-type (kernel:constant (r "off")) (Constant (r "off") () (kind))))
!(holds "restoring the constructor type permits the split" (collapse (bit-excludes (split-bits) (right))))
!(refused "a proposition has no observable choice of proof"
   (replace-type (kernel:constant (s)) (Constant (s) () (known (Sort Zero)))))
!(holds "restoring the table restores the observation" (collapse (bit-excludes (split-bits) (right))))
; Universes are substituted on both sides of the admitted equation.
(= (polymorphic-case $rule)
   (let* (($id (r "polymorphic")) ($k (r "off"))
          ($f (kernel:node (Const $id ((Param 0))))) ($x (kernel:node (Const $id (Zero))))
          ($t (kernel:node (Sort (Param 0))))
          ($key (if $rule $k 0))
          ($l (if $rule (kernel:node (App $f (left))) $f))
          ($term (if $rule (kernel:node (App $x (left))) $x))
          ($law (Equation $id $key ((Param 0)) $l $t (kind)))
          ($_register (kernel:do Add $law))
          ($answer (if $rule (kernel:observe-rule $term) (kernel:expose $term)))
          ($_clear (remove-atom &kernel:equations $law)))
     (kernel:form $answer)))
!(answers "the universe of a definition" (collapse (polymorphic-case false)) (Sort Zero))
!(answers "the universe of a recursor result" (collapse (polymorphic-case true)) (Sort Zero))
!(answers "the remaining fields retain their order"
   (collapse (kernel:minor-fields (known (Lam (Sort (Succ Zero)) (Lam (Sort (Succ Zero)) 0))) 0 (29 13)))
   (13 29))
!(summary enumeration)
