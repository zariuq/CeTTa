; Control generated from declarations.  A GSLT module states its logic; a declaration says how it
; is run; the generator lowers the two to rules of an ordinary language, which the module compiler
; installs (lib/tcalc_gslt.metta, docs/tcalc.md section 11) and an observation runs
; (lib/tcalc_gslt_observe.metta).
;
;   !(import! &self "lib/tcalc_gslt_control.metta")
;   !(tcalc:control-generate PATH THEORY LIBRARY DECLARATION)
;       ; (tcalc:control-generated LANGUAGE CONTROL RULES CLAUSES), or a diagnostic
;   !(tcalc:control-observe OBSERVATION PATH THEORY LIBRARY DECLARATION SORT START)
;       ; (observed VERDICT ...), or a diagnostic
;   !(tcalc:control-observe-write OBSERVATION PATH THEORY LIBRARY DECLARATION SORT START OUT)
;       ; (tcalc:gslt-written OUT), or a diagnostic
;
; LANGUAGE is the generated language, CONTROL how its runs start and halt, RULES the names of its
; rules and CLAUSES the number of clauses the compiler installs for it.  A diagnostic is
; (tcalc:control-invalid REASON DETAIL) for the declaration, or the reader's or compiler's own
; diagnostic, unchanged.
;
; ---- (agenda (judgment J) (holds Y)) ----
; The rules whose left side applies J are inference clauses: each rewrites J(c) to the nullary Y,
; Y of J's sort, and its premises, in order, are J(p) ~> Y.  A premise's arguments may extend the
; conclusion's (a context "Assume"(a, g) in place of g); the extension is the premise's own, since
; every goal carries its arguments.  The clauses are lowered to an agenda machine over two new
; sorts, JGoals and JState, with constructors JEnd and JAgenda(goal, rest) of JGoals and JRun(goals)
; and JDone of JState:
;     clause L:  JRun(JAgenda(J(c), rest)) ~> JRun(JAgenda(J(p1), ... JAgenda(J(pn), rest)))
;     JFinish:   JRun(JEnd) ~> JDone
; The agenda-tail variable is chosen fresh against all names (free variables, rests, context and
; binder names) in each clause.  A run starts at JRun(JAgenda(GOAL, JEnd)) and halts at JDone,
; which no rule reads.  Declaration checks cover unknown or repeated declaration keys; undeclared J or Y; J equal
; to Y; non-nullary or differently sorted Y; no inference clauses for J; a clause whose right side
; is not Y; a premise that is not J(p) ~> Y; a premise mentioning a variable the conclusion does
; not bind; a clause with a binding declaration; or any colliding generated sort, constructor or
; rule name.
;
; ---- (evaluation (values V ...) (strict C I ...) ...) ----
; The module's rules are its redexes, at the root.  A strict declaration lists the positions of C's
; arguments that are evaluated, in order: position I is evaluated once each position before it in
; the list holds a value, a term headed by a constructor among the values.  Lowered:
;     each strict position I of C, for each choice of values at the positions before it:
;         if x ~> y then C(.., v.., x, ..) ~> C(.., v.., y, ..)
;     each rule whose left side applies C with a variable at a strict position: the variable
;         instantiated by each value of its sort, with fresh generated variable names
; If a demanded operand's sort has no declared values, the root rule cannot fire. Check its
; original clause before discarding it. The contextual rules can still evaluate the operand.
; On a potentially returning head, a concrete strict pattern must be headed by a value.
; Declaration checks cover unknown or repeated declaration keys; undeclared
; or duplicated value/strict constructors; a constructor declared both value and strict;
; repeated, out-of-range or binder-holding strict positions; a strict operand whose pattern head is
; not a declared value on a possibly returning head; a bare-variable rule bypassing strict
; evaluation; a value/strict constructor whose
; arguments are not terms or single binders; a module rule with a step premise; or any rule-name
; collision.
!(import! &self "tcalc_gslt_observe.metta")
!(import! &self "tcalc_gslt_strategy.metta")
!(import! &self "gslt/execution/control.metta")
!(import! &self "gslt/binding/fresh_names.metta")
!(import! &self "gslt/execution/evaluation.metta")
