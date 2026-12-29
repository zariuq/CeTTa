; The module algebra of the .module format, as MeTTapedia elaborates a module (ModuleSource.Elaborate):
; a theory is a value, its declarations in order, each with its origin (the instance that introduced
; it and its name there); applying a theory makes a fresh instance, a join identifies the entries of
; one origin and refuses one origin declared two ways or one label naming two origins; Exports
; declare or rename a sort, Replacements re-spell a constructor, keeping its origin, with every
; reference following; imports name the theories of other module files.  The language of a value
; protects shared collection carriers and declares the algebra of a binary operation a collection
; constructor replaced. See docs/tcalc.md, section 11.
;
;   module    (gmodule IMPORTS NAME THEORIES ENTRY), import (gimport FILE QUALIFIER),
;             theory (gtheory NAME PARAMS BODY), param (gparam NAME PATH), ENTRY (gentry PATH ARGS) | noentry
;   expr      (eref NAME) (eapply PATH ARGS) (ejoin LEFT RIGHT) (eextend BASE BLOCKS) (elet NAME VALUE BODY),
;             BASE none | (some EXPR)
;   block     (btypes SORTS) (bterms RULES BARE GRAMMAR) (bequations EQUATIONS) (brewrites REWRITES)
;             (bexports EXPORTS) (breplacements REPLACEMENTS) (binductives FAMILIES) (layer:block PAIR NOTATION
;             TOLLS); sort declaration (sortdecl NAME CARRIER), export (export SORT TARGET), replacement (replacement OLD RULE)
;   value     (gvalue ITEMS EXPORTS INSTANCES BINARY NOTATION), item (item ORIGIN LABEL BODY),
;             ORIGIN (origin INST KIND NAME), LABEL (lbl KIND NAME), KIND sort | term | equation |
;             rewrite | grammar, BODY (dsort NAME CARRIER) (dterm RULE) (dequation EQUATION)
;             (drewrite REWRITE) (dgrammar LEXICAL), a lexical rule of labelled BNF
;   family    (ifamily NAME PARAMS INDICES SORT CONSTRUCTORS), constructor (iconstructor NAME FIELDS
;             RESULT), binder (NAME TERM), TERM (iname NAME) (iapp F A) (iarrow D C)
;   closure   (gclosure CANONICAL PARAMS BODY MODULE COUNT), PARAMS of (pt NAME THEORY CLOSURE): the
;             theories it sees are the first COUNT of
;             its module's, kept by path in the environment (genv ((modscope PATH THEORIES) ...)),
;             each theory (scoped PATH CLOSURE)
!(import! &self "tcalc_gslt_read.metta")
