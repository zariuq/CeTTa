; A name means what it meant in the text that wrote it.
!(import-as! &self relay r)
!(import-as! &self boxes b)
(= (length $xs) mine)
(= (helper $x) (from-program $x))
(= (square $x) (* $x $x))
!(r:length (a b c))
!(length (a b c))
!(b:use 1)
!(helper 1)
!(use 1)

; Imported functions in new definitions: called, passed on, quoted.
(= (sizes $xs) (r:map r:length $xs))
(= (apply $f $x) ($f $x))
!(sizes ((a b) (c) ()))
!(r:map square (1 2 3))
!(apply r:length (a b))
!((r:compose square square) 3)
!(quote (r:length (a b)))
!(== (quote (r:length (a b))) (quote (r:length (a b))))

; The library's tags stay data although the program defines them, also in
; the functions it returns, in what it delays and in what it searches.
(= (box $x) (opened $x))
(= (tag $n $x) (retagged $n $x))
!(b:wrap 5)
!(b:unwrap (quote (box 5)))
!((b:wrapper) 5)
!(apply (b:wrapper) 5)
!(b:each (b:tagger 2) (5 6))
!(b:later 5)
!(b:both 5)
!(take (b:hidden 5) 1 99)
(= (forked $steps)
   (let* (($h (search (b:either))) ($page (take $h 1 $steps)) ($copy (work:fork $h)))
      (Both (take $copy 9) (take $h 9))))
!(forked 2)
!(forked 3)
; So they do although the program gives them a type or an order.
(: tin (-> String String))
(: couple (AbtSignature couple (Fields first second) Bind0))
(: (Strategy couple) (seq first))
!(couple (+ 1 1) (+ 1 2))
!(b:pair 5)
!(b:can 5)
; So does a prepared method.
(= (grow $n) (* $n 2))
!(let $m (method:prepare (b:adder)) ($m 5))
!(let $m (method:prepare (b:climber)) ($m 2))
!(let $m (method:prepare (fn n (+ 1 (grow n)))) ($m 5))
; What the program writes, or passes to the library, is the program's.
!(box 5)
!(b:each box (5 6))
!(b:wrap (box 5))
; So is a tag that the library passes as a function, unless the list of
; modules says that the library owns it.
(= (label $x) (mine $x))
(= (stamp $x) (mine $x))
!(b:labelled 5)
!(b:stamped 5)

; A space that the library names is not the one that the program calls so.
!(bind! &store (new-space))
!(add-atom &store (item mine))
!(b:put its)
!(b:stored)
!(match &store (item $x) $x)

; What the library's own directives build and add is the library's.
!(b:marked 5)
!(b:grade)
