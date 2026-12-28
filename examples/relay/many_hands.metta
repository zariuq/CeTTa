; Many hands. A house has a room in a room in a room, and in each of them
; hangs a lantern which is dark, then filled, then lit. Who has got how
; far matters to nobody who only counts the lights, and then it need not
; be searched either. When does it matter?
!(import! &self alike)
!(import! &self reach)

(= (rules)
   (quote ((step one) (native-binder lam) (context Room 0 body) (context Beside each)
     (rewrite fill (Dark $x) ~> (Filled $x))
     (rewrite light (Filled $x) ~> (Lit $x)))))
; A house of N rooms, (Room (r. (Beside (Dark r) (Room (r. ...))))).
(= (house $n $lantern)
   (let* (($rest (if (< $n 2) (quote (Wall)) (house (- $n 1) $lantern)))
          ($here (cons-atom $lantern (cons-atom r ())))
          ($body (cons-atom Beside (cons-atom $here (cons-atom $rest ()))))
          ($bound (cons-atom r. (cons-atom $body ()))))
     (cons-atom Room (cons-atom $bound ()))))
(= (never) (quote (Wall)))
; How many states a search goes through that finds nothing.
(= (states $rules $start) (- (size-atom (alike:search (alike:plan $rules $start) $start (never) 5000)) 1))

; Six lanterns can be in 729 states, and up to an exchange in 28.
!(let $h (house 6 Dark) (alike:given (alike:plan (rules) $h) $h))
!(map-atom (1 2 3 4 5 6) $n (states (rules) (house $n Dark)))
; The way through them is taken by the house itself, step by step.
!(let* (($start (house 2 Dark)) ($goal (house 2 Lit)) ($r (alike:search (alike:plan (rules) $start) $start $goal 100)))
   ((alike:check (rules) $start $goal $r) (alike:lift (rules) $start $r)))

; One is lit and one is dark. That the other one is lit instead, and this
; one dark, is the same to somebody who counts. For the house it never
; happens, since nothing goes out: here are the pairs that show it.
(= (first-lit) (quote (Room (r. (Beside (Lit r) (Room (s. (Beside (Dark s) (Wall)))))))))
(= (other-lit) (quote (Room (r. (Beside (Dark r) (Room (s. (Beside (Lit s) (Wall)))))))))
!(let $r (alike:search (alike:plan (rules) (first-lit)) (first-lit) (other-lit) 100) (size-atom (cdr-atom $r)))
!(let $r (alike:exact (alike:plan (rules) (first-lit)) (first-lit) (other-lit) 100)
   ((alike:check-exact (rules) (first-lit) (other-lit) $r) $r))

; With shutters. A lantern behind a shutter that has fallen stays as it is.
; So this one is not like the others any more, although it has the same
; rules and the shutter is still open now.
(= (shuttered)
   (union-atom (rules) (quote ((context Open 0) (rewrite fall (Open $x) ~> (Shut $x))))))
(= (window) (quote (Beside (Open (Dark a)) (Dark b))))
!(alike:given (alike:plan (shuttered) (window)) (window))
!(states (shuttered) (window))

; One ladder for three. The rule for members of the yard takes it and
; brings it back, so nobody is alone, and it still does not matter who
; stands on it. Two at once cannot be, and here every state has been seen.
(= (yard-rules)
   (quote ((step one) (native-binder lam) (collection Yard bag)
     (rewrite climb (Yard (Below $x) (Ladder) (@rest $r)) ~> (Yard (Above $x) (@rest $r)))
     (rewrite down (Yard (Above $x) (@rest $r)) ~> (Yard (Done $x) (Ladder) (@rest $r))))))
(= (yard) (quote (Yard (Below ann) (Below bo) (Below cy) (Ladder))))
(= (two-above) (quote (Yard (Above ann) (Above bo) (Below cy))))
!(let $r (alike:search (alike:plan (yard-rules) (yard)) (yard) (two-above) 100)
   ((reach:kind $r) (size-atom (cdr-atom $r)) (alike:check (yard-rules) (yard) (two-above) $r)))

; A street that grows. At its end is always a field, where the next house
; is built. A search through all streets has no end, and the evidence that
; none of them ends with a house is short.
(= (street-rules) (union-atom (rules) (quote ((rewrite build (Field) ~> (Beside (Dark a) (Field)))))))
(= (finished) (quote (Beside (Lit a) (Beside (Filled a) (Dark a)))))
(= (unfinished) (quote (Beside (Lit a) (Beside (Filled a) (Field)))))
(= (exact $goal) (alike:exact (alike:plan (street-rules) (quote (Field))) (quote (Field)) $goal 100))
!(reach:kind (alike:search (alike:plan (street-rules) (quote (Field))) (quote (Field)) (finished) 60))
!(let $r (exact (finished)) ((alike:check-exact (street-rules) (quote (Field)) (finished) $r) (size-atom (cdr-atom $r))))
!(let $r (exact (unfinished)) ((alike:check-exact (street-rules) (quote (Field)) (unfinished) $r) $r))

; What is not understood is refused, and not taken for harmless.
!(alike:search (alike:plan (union-atom (rules) (quote ((rewrite all $x ~> (Seen $x))))) (window)) (window) (never) 9)
