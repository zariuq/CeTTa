; A call takes the first function type that fits, and an argument its first
; type that does. The types of a symbol are read as they were declared. The
; profile he-compat reads them as Rust HE's index lists them: where two part,
; a variable goes before anything else and otherwise the one declared first,
; and types that begin alike stay together.

(: a A)
(: b B)
(: c C)
(: m A)
(: m B)

; The same types in both orders, where one of them begins with a variable
(: open-last (-> A Number))
(: open-last (-> $t String))
(= (open-last $x) 5)
!(collapse (open-last a))
!(collapse (open-last b))
(: open-first (-> $t String))
(: open-first (-> A Number))
(= (open-first $x) 5)
!(collapse (open-first a))
!(collapse (open-first b))

; and where both begin alike
(: number-first (-> A Number))
(: number-first (-> A String))
(= (number-first $x) 5)
!(collapse (number-first a))
(: string-first (-> A String))
(: string-first (-> A Number))
(= (string-first $x) 5)
!(collapse (string-first a))

; They part at the second parameter
(: second (-> A A String))
(: second (-> A $t Number))
(= (second $x $y) 5)
!(collapse (second a a))
!(collapse (second a b))

; A type that does not fit brings the one that begins as it does with it
(: together (-> A C One))
(: together (-> B A String))
(: together (-> A A Number))
(= (together $x $y) 5)
!(collapse (together m a))
!(collapse (together a a))
!(collapse (together b a))
(: apart (-> B A String))
(: apart (-> A C One))
(: apart (-> A A Number))
(= (apart $x $y) 5)
!(collapse (apart m a))

; An argument's first type decides what the call returns
(: some (List A))
(: some (List $t))
(: first (-> (List $t) $t))
(= (first $x) b)
!(collapse (first some))
(: any (List $t))
(: any (List A))
!(collapse (first any))

; Whether an argument is evaluated is the chosen type's word
(: held (-> Atom Held))
(: held (-> $t Held))
!(collapse (held (+ 1 2)))
(: valued (-> $t Held))
(: valued (-> Atom Held))
!(collapse (valued (+ 1 2)))

; Constructors of several types below another one
(: Nil (List $t))
(: Cons (-> $t (List $t) (List $t)))
(: made (-> A Made))
(: made (-> $t (Of $t)))
(: count (-> (List $t) Number))
(= (count $x) 7)
!(collapse (count (Cons (made Nil) Nil)))
!(collapse (count (Cons (made a) Nil)))
!(collapse (count (Cons (made a) (Cons (made b) Nil))))
