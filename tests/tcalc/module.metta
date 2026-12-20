; tcalc as a module of MeTTa (lib/tcalc.metta).  Each answer is what
; cetta --lang tcalc prints, as atoms.
!(import! &self tcalc)

; a program written in MeTTa: two rules race for one token
!(tcalc:outcomes ((step one) (token 1) (rule a (take (token $x)) (make (got a $x))) (rule b (take (token $x)) (make (got b $x)))) "")

; one step from a given state
!(tcalc:step ((rule a (take (token $x)) (make (got a $x)))) "step=one" ((token 1) (token 2)))

; Reading a server and recreating it give the same one-client result.
; Only the read lets both clients use the same server in a joint step.
!(tcalc:step ((rule serve (read (server $x)) (take (client $x)) (make)))
    "step=one" ((server a) (client a) (client a)))
!(tcalc:step ((rule serve (take (server $x) (client $x)) (make (server $x))))
    "step=one" ((server a) (client a) (client a)))
!(tcalc:step ((rule serve (read (server $x)) (take (client $x)) (make)))
    "step=bag" ((server a) (client a) (client a)))
!(tcalc:step ((rule serve (take (server $x) (client $x)) (make (server $x))))
    "step=bag" ((server a) (client a) (client a)))

; a program MeTTa builds keeps its variables apart: the let renames $x and
; $y, and they stay two variables of the rule
!(let $p ((pair 1 2) (rule second (read (pair $x $y)) (make (got $y)))) (tcalc:outcomes $p "step=one;store=set"))

; a state with an unknown: reading (slot a) decides it
!(tcalc:step ((rule pick (read (slot a)) (make (chosen a)))) "step=one;store=set" ((slot $u)))

; a state is atoms: (step one) here is an atom, not a declaration
!(tcalc:step ((rule a (take (t)) (make (u)))) "step=one" ((step one) (t)))

; in each outcome, the atoms a read of the pattern can select
!(tcalc:query ((step one) (store set) (slot $u) (rule pick-a (read (slot a)) (make (chosen a))) (rule pick-b (read (slot b)) (make (chosen b)))) "" (chosen $x))

; programs loaded from files in the three notations: the same race
!(let $p (tcalc:load "tests/tcalc/chr_token_race.chr") (tcalc:outcomes $p "step=one"))
!(let $p (tcalc:load "tests/tcalc/rho_token_race.rho") (tcalc:outcomes $p "step=one"))
!(tcalc:load "tests/tcalc/chr_simpagation.chr")

; refusals are Errors with the runner's message (caught here, since an
; Error at the top level ends the file)
!(case (tcalc:outcomes ((token 1)) "step=sideways") (((Error $s $m) (refused $m)) ($x $x)))
!(case (tcalc:load "tests/tcalc/refused_rho_new.rho") (((Error $s $m) (refused $m)) ($x $x)))
!(case (tcalc:step ((rule a (take (t)) (make (u)))) "step=one" token) (((Error $s $m) (refused $m)) ($x $x)))
!(case (tcalc:outcomes program "") (((Error $s $m) (refused $m)) ($x $x)))

; A request beyond the work counter must fail, and the next request can
; still use the largest representable allowance.
!(case (tcalc:outcomes ((step one) (token 1)) "budget=18446744073709551616")
    (((Error $s $m) refused) ($other $other)))
!(case (tcalc:outcomes ((step one) (token 1)) "budget=18446744073709551615")
    ((($interpretation (outcome (token $x)) $evidence) (accepted $x)) ($other $other)))

; The profile query uses the same parser and work counter.
!(tcalc:profile-budget "")
!(tcalc:profile-budget "budget=731;internal=presentation")
!(case (tcalc:profile-budget "budget=731,budget=2")
    (((Error $s $m) refused) ($other $other)))
!(tcalc:profile-budget "budget=18446744073709551615")
