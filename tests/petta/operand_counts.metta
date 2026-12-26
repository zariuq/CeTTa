; A function with a declared number of operands is a partial application with
; fewer of them, and an error with more: also a function whose operation the
; evaluator does itself, on a state, on a name or for a new space.
!(bind! &box (new-state 1))
!(catch (get-state &box 2))
!(catch (change-state! &box 2 3))
!(catch (bind! &box (new-state 2) 3))
!(catch (new-space set))
!(get-state &box)

!(get-state)
!(change-state! &box)
!(bind! &box)
; A partial application takes its missing operands where it is called.
!(let $set (change-state! &box) ($set 5))
!(get-state &box)
!(let $read (get-state) ($read &box))
(= (setter $name) (change-state! $name))
(= (set-with $name $value) (let $set (setter $name) ($set $value)))
!(set-with &box 8)
!(get-state &box)

; In an equation the same.
(= (read-more $name) (catch (get-state $name 2)))
(= (write-more $name) (catch (change-state! $name 2 3)))
(= (space-of $kind) (catch (new-space $kind)))
!(read-more &box)
!(write-more &box)
!(space-of set)
!(get-state &box)

; A partial application evaluates the operands it has, once.
(= (counted $x) (let $_ (add-atom &self (seen $x)) $x))
!(change-state! (counted &box))
!(collapse (match &self (seen $x) $x))

; With the declared number they do what they did.
!(bind! &space (new-space))
!(add-atom &space (a 1))
!(collapse (match &space (a $x) $x))
!(change-state! &box (+ 4 5))
!(get-state &box)
