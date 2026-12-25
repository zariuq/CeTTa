; Binding declarations read from binder names, and the forward and converse clauses read under them.
; See docs/tcalc.md, section 11. Imported by lib/tcalc_gslt.metta.
; The demand and direct compilers share the rule formations and lexical carrier choices.
;
; An equation's binder names give each metavariable its dependencies: the binders around its first
; occurrence on the matched side, by name, and at each occurrence the bound variables of those
; names there (CoreReduction.coreAt).  A declaration that gives every occurrence the capture spine
; of its dependencies is the capture convention, and an equation carries none
; (CoreDeclarations.canonicalDeclaration); any other is kept, as the restriction exchange
; nu x0. nu x1. P = nu x1. nu x0. P keeps one: P receives #0, #1 on the left and #1, #0 on the
; right.  An orientation read under its declaration holds each produced occurrence of a
; metavariable under a fresh name, the renaming of its value that the occurrence's arguments
; give (DeclaredTriples.declaredTriple), and its converse reads each value back as a preimage
; (declaredConverse).  A declaration is (spec DEPENDENCIES OCCURRENCES): DEPENDENCIES of
; (NAME SORTS), OCCURRENCES of (occurrence NAME SIDE PATH ARGUMENTS), SIDE left | right.
; Rule clauses and the declared binding sites use each other when closing a premise.
!(import! &self "tcalc_gslt_formation.metta")
!(import! &self "gslt/compilation/rule_clauses.metta")
!(import! &self "gslt/compilation/equation_sorts.metta")
!(import! &self "gslt/compilation/declarations.metta")
!(import! &self "gslt/compilation/rule_plans.metta")
