; An argument that a function takes apart is computed on demand.  Whatever the
; code it reaches uses, its answers are the ones the same code gives elsewhere.
!(import! &self str)
!(import! &self json)
!(bind! &kb (new-space))
!(add-atom &kb (op plus f-plus))

(= (pick (found $x)) (present $x))
(= (pick ()) absent)

; operations of a library
(= (text $s) (if (== (str:concat $s "b") "ab") (found yes) ()))
!(pick (text "a"))
!(pick (text "b"))
(= (field $o) (found (json:get $o "a")))
!(pick (field (JsonObject ((JsonPair "a" 1)))))

; built-in operations, and a function named like one
(= (built) (found (format-args "{} {}" (1 2))))
!(pick (built))
(= (even $xs) (found (filter-atom $xs $x (== (% $x 2) 0))))
!(pick (even (1 2 3 4)))
(= (cast) (let $n (type-cast 1 Number &self) (found $n)))
!(pick (cast))
(= (run $a $b $c) (found (+ $a (+ $b $c))))
!(pick (run 1 2 3))

; several answers, an endless supply of them, and a definition made on the way
(= (words $s) (superpose ((found (str:concat $s "1")) (found (str:concat $s "2")))))
!(collapse (pick (words "x")))
(= (count $s) (found $s))
(= (count $s) (count (str:concat $s "a")))
!(once (pick (count "")))
(= (define) (let $w (add-atom &self (= (later $x) (found (+ $x 2)))) (later 1)))
!(pick (define))

; The same argument read before and after a write.
(= (twice $x) (let $a (pick $x) (let $w (add-atom &kb (note 1)) (pair $a (pick $x)))))
!(twice (text "a"))
