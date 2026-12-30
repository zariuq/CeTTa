; The two ways of sequencing three producers.
!(import! &self (library let-laws))

(= (items) red)
(= (items) red)
(= (items) blue)
(= (expand $x) (left $x))
(= (expand $x) (right $x))
(= (tag $v) (seen $v))
!(let $y (let $x (items) (expand $x)) (tag $y))
!(let $x (items) (let $y (expand $x) (tag $y)))

; Abstract over the operations. Bind the second result in one case,
; then deliberately refer to the first result in the other.
!(let* (($left (LetValue
                 (LetValue (Source "items") (fn x (ApplyValue "expand" x)))
                 (fn y (ApplyValue "tag" y))))
        ($right (LetValue (Source "items")
                  (fn a (LetValue (ApplyValue "expand" a) (fn b (ApplyValue "tag" b))))))
        ($wrong (LetValue (Source "items")
                  (fn a (LetValue (ApplyValue "expand" a) (fn b (ApplyValue "tag" a))))))
        ($proof (let-laws:prove $left))
        ($same (let-laws:check $left $right $proof))
        ($changed (let-laws:check $left $wrong $proof)))
    (Association $same $changed))
