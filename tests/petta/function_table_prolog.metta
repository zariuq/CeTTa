; PeTTa's function table, fun/1, which a program edits through
; translatePredicate: retractall(fun(F)) makes F plain data from then on,
; its arguments evaluated, and assertz(fun(F)) makes it a function again.
; The table holds every name PeTTa treats as a function: the registered
; builtins, Predicate among them, and the functions the program defines.
(= (foo $x) (+ $x 1))

; A defined function and a registered builtin are in the table.
!(size-atom (collapse (translatePredicate (fun foo))))
!(size-atom (collapse (translatePredicate (fun car-atom))))
; A name that is no function is not.
!(size-atom (collapse (translatePredicate (fun not-a-function))))

; A defined function.
!(foo 1)
!(get-metatype foo)
!(let $_ (translatePredicate (retractall (Predicate (fun foo)))) done)
!(foo 1)
!(foo (+ 1 1))
!(get-metatype foo)
!(size-atom (collapse (translatePredicate (fun foo))))
!(let $_ (translatePredicate (assertz (Predicate (fun foo)))) done)
!(foo 1)

; Registered builtins.
!(+ 1 2)
!(let $_ (translatePredicate (retractall (Predicate (fun +)))) done)
!(+ 1 2)
!(get-metatype +)
!(let $_ (translatePredicate (assertz (Predicate (fun +)))) done)
!(+ 1 2)
!(car-atom (a b))
!(let $_ (translatePredicate (retractall (Predicate (fun car-atom)))) done)
!(car-atom (a b))

; Predicate, which builds a Prolog term while it is a function.
!(get-metatype Predicate)
!(let $_ (translatePredicate (retractall (Predicate (fun Predicate)))) done)
!(get-metatype Predicate)
!(collapse (Predicate IsFat))
!(size-atom (collapse (translatePredicate (fun Predicate))))

; A name the translator reads as its own syntax keeps its form; it leaves
; the table all the same.
!(let $_ (translatePredicate (retractall (Predicate (fun let)))) done)
!(let $x 1 (+ $x 1))
!(get-metatype let)
