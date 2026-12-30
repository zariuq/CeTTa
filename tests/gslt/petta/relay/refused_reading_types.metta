; Types are no atoms of the program in Relay.
; refused: a program that reads its own equations or types has others in Relay
(: twice (-> Number Number))
(= (twice $x) (+ $x $x))
!(twice 4)
!(collapse (match &self (: $f (-> Number Number)) $f))
