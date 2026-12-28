; SpaceType bridge for new-state in extended HE, and mixed-head new-state
; with an overloaded operand.

(: f-sp (-> (StateMonad SpaceType) Bool))
(= (f-sp $s) True)
!(collapse (f-sp (new-state (new-space))))
!(collapse (let $s (new-state (new-space)) (f-sp $s)))

(: a Number)
(: a String)
(: f-str (-> (StateMonad String) Bool))
(= (f-str $s) True)
(: new-state Atom)
!(collapse (f-str (new-state a)))
