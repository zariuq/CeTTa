; The clauses of a GSLT language's rules, as the transform compiler emits them: patterns as terms,
; matching (picking the elements of bags and sets), scope-correct instantiation (lifting a value
; to the depth of its use, splicing a rest, instantiating an explicit substitution), the requests
; of queries, the goals of premises, and the clause of each rule.  docs/tcalc.md, section 11.
; Imported by lib/tcalc_gslt.metta.
;
; A clause (clause RELATION INPUT OUTPUT GOALS) holds at each instance whose goals hold; a goal is
; (ask RELATION INPUT OUTPUT), (rel NAME REQUEST ARGUMENTS) (a relation's fact), or (neq A B).  Clause
; terms are tcalc terms with unknowns (var X): X a name of the rule, a fresh name, or a number.
!(import! &self "tcalc_gslt_declared.metta")
