!(import! &self (library lib_tabling))

; Two calls in one component. The extra move to the terminal d makes
; b win and a lose, even when b is the first call.
(move a b)
(move b a)
(move b d)
(move x y)
(move y x)
(move k k)
(move z k)
(move z d)
!(tabled (wins $x))
(= (wins $x)
   (let $y (match &self (move $x $y) $y)
      (case (wins $y) ((Empty yes) ($_ (empty))))))
!(catch (collapse (wins b)))
!(catch (collapse (wins a)))
!(catch (collapse (wins d)))

; An undecided move cannot rule out an independent proof. Querying the
; unresolved component in the other order must start a fresh observation.
!(catch (collapse (wins z)))
!(catch (collapse (wins x)))
!(catch (collapse (wins y)))
!(catch (collapse (wins k)))
!(catch (collapse (wins b)))

; A total collection needs more than presence, as does a count of it.
!(tabled (all-wins $x))
(= (all-wins $x)
   (let $y (match &self (move $x $y) $y)
      (if (== (collapse (all-wins $y)) ()) yes (empty))))
!(catch (collapse (all-wins b)))
!(catch (collapse (all-wins a)))
!(catch (collapse (all-wins d)))
!(tabled (count-loop $x))
(= (count-loop $x) (length (collapse (count-loop $x))))
!(catch (count-loop a))

; A delayed arm is not a license to run an effect and undo it later.
!(tabled (self-test $x))
(= (self-test $x)
   (case (self-test $x) ((Empty (let $_ (add-atom &self bad) invented)))))
!(catch (collapse (self-test a)))
!(collapse (match &self bad bad))
(= (self-test a) proof)
!(catch (collapse (self-test a)))
!(collapse (match &self bad bad))

; An unconditional answer absorbs the same possible result propagated
; by a positive rule. It cannot absorb a different possible result.
!(tabled (derived $x))
(= (derived p) (case (derived p) ((Empty known))))
(= (derived q) known)
(= (derived q) (derived p))
(= (derived r) other)
(= (derived r) (derived p))
!(catch (collapse (derived q)))
!(catch (collapse (derived p)))
!(catch (collapse (derived r)))

; A producer's exception escapes as control and leaves no partial table.
; A caught exception or a written Error record can still be answer data.
!(tabled (sample $x))
(= (sample input) first-value)
(= (sample $x) (/ 1 0))
!(case (catch (collapse (sample input))) (((Error $why $ctx) (raised $why)) ($_ bad)))
!(case (catch (collapse (sample input))) (((Error $why $ctx) (retried $why)) ($_ bad)))
!(tabled (literal $x))
(= (literal $x) (Error $x data))
!(catch (collapse (literal value)))
