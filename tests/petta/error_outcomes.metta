; An error is raised where it occurs.  catch makes it a value, the
; reference's error term; a dispatch decided at run time fails its own
; branch (swi_differences, entries 1-2); an Error written as data is a
; value.  The answers are SWI-PeTTa's.

; The list builtins raise type_error(list, X) for a non-list and
; instantiation_error for an unbound or partial list, in their predicate's
; context.
!(catch (length a))
!(catch (length "abc"))
!(catch (msort a))
!(catch (msort $x))
!(catch (sort a))
!(catch (sort $x))
!(catch (sort-atom $x))
!(sort-atom a)
!(catch (let $l (cons-atom 1 $t) (msort $l)))
!(catch (let $l (cons-atom 1 $t) (sort $l)))
!(sort ())
!(sort (3 1 2 1 3))
!(sort ((b 2) "hi" alpha 3 -1 1.5 () (a 1) "a" alpha 3))
!(catch (list_to_set 5))
!(catch (list_to_set $x))
!(size-atom a)

; sread and parse read a string, a symbol or a number, and raise a syntax
; error for text they cannot read.
!(catch (sread "(a b"))
!(catch (parse ")"))
!(catch (sread $x))
!(sread 5)
!(sread abc)

; Arithmetic raises is/2's errors.  SWI-PeTTa compiles each operation's
; arithmetic inline, so an error is/2 raises names the operation's clause,
; an unbound operand's included; an evaluable function's own error keeps
; its context.
!(catch (pow-math 0 -1))
!(catch (asin-math 2.0))
!(catch (sqrt-math -1.0))
!(catch (+ a 1))
!(catch (* $y 3))
!(catch (< $y 1))
!(catch (min foo 2))
!(catch (isnan-math $y))
!(catch (% 1.5 2))

; arith_arg/1 reads the operands first to last; is/2 then evaluates a
; function's arguments last to first, and a comparison its operands first
; to last.
!(catch (+ b a))
!(catch (min b a))
!(catch (max a (1 2)))
!(catch (< b a))
!(catch (< a (1 2)))
!(catch (log-math b a))

; min-atom and max-atom fold with num_min/3 and num_max/3, whose is/2 names
; their clause; one element is answered as it is.
!(catch (min-atom (1 a)))
!(catch (max-atom (a b)))
!(catch (min-atom (2 1 $y)))
!(catch (max-atom (1 "s")))
!(min-atom (a))

; random-int is random_between/3, whose must_be/2 raises with no context;
; random-float raises is/2's terms in its own clause.
!(catch (random-int $y 2))
!(catch (random-int 1 foo))
!(catch (random-int 1.5 2))
!(collapse (random-int 3 1))
!(catch (random-float foo 2))
!(catch (random-float $y 2))
!(catch (random-float 1 inf))
!(random-float 2 2)

; A raise leaves collapse and is caught outside it; caught inside, it is
; one of the collected values.
!(catch (collapse (sqrt-math -1.0)))
!(collapse (catch (sqrt-math -1.0)))

; A dispatch decided at run time fails the branch that raised.
(= (boom $x) (sqrt-math $x))
!(collapse (let $f boom ($f -1.0)))
!(let $f boom ($f 4.0))
!(map-atom (4.0 -1.0 9.0) sqrt-math)
!(collapse (map-atom (4.0 9.0) sqrt-math))

; foldall applies its step and runs its generator through reduce: a raising
; step leaves the state, and a raising generator ends it.
(edge a b)
(edge b c)
(edge b d)
!(foldall % (match &self (edge $x $y) 4) 23)
(= (explode $x) (superpose 1 2))
!(foldall + (match &self (edge $x $y) (explode $x)) 0)

; A value is not run again: an observer of a matched value that holds a
; call raises nothing.
(Rule (And (Rectangle $r) (CPU F (* $l $w) $a)))
!(match &self (Rule $t) (is-var $t))
!(match &self (Rule $t) (is-ground $t))
!(match &self (Rule $t) (is-expr $t))

; An Error written as data is a value, and the run goes on.
!(let $e (Error foo bar) $e)
!(+ 1 1)
