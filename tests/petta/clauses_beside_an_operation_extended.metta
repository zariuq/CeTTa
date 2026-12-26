; Needs --profile extended: there an operation of PeTTa and a program's
; equations of the same name answer together, the operation first.  The
; equations also answer where the operation has no answer.
(= (decons $x) (own $x))
(= (implies $a $b) (own $a $b))
(= (reverse $x) (own $x))
(= (first $x) (own $x))

; Both answer.
!(collapse (decons (1 2)))
!(collapse (implies true false))
!(collapse (reverse (1 2)))
!(collapse (first (1 2)))

; What is no list has no parts, and what is no truth value implies nothing:
; the equations alone answer.
!(collapse (decons 1))
!(collapse (decons ()))
!(collapse (implies 1 2))
!(collapse (first 1))

; So it is wherever the call stands: in a body, behind a computed operand, and
; with the name in a variable.
(= (in-a-body $x) (seen (decons $x)))
!(collapse (in-a-body 1))
!(collapse (let $y (id 1) (decons $y)))
!(collapse (let $f implies ($f 1 2)))
!(collapse (map-atom (1 2) decons))

; With fewer operands the call is a partial application of the name.
!(implies true)
!(collapse ((implies true) false))
