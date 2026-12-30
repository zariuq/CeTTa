; A GSLT module (.module format) read into its language definition, for the transform compiler
; of lib/tcalc_gslt.metta.  docs/tcalc.md, section 11.
;
;   !(import! &self "lib/tcalc_gslt_read.metta")
;   !(gslt:read-module "Rho.module")      ; (gslt:language LANGUAGE) or (gslt:refused REASON DETAIL)
;
; The file is parsed by CeTTa's LBNF reader with the grammar of the .module format,
; langdef/parsers/module_v1.cf, and its tree is read declaration by declaration as the format writes it: a
; binder's name binds its occurrences by index (^x.p, ^.p, #n), [r/#0]p is an explicit
; substitution, {.., ...rest} a bag with a rest, #{..} a set, [..] a vector, and a labelled BNF rule
; L . C ::= ... has the parameters argument:0, argument:1, ... of its categories.  The grammar also
; reads the lexical rules of labelled BNF inside Terms (comment, token, separator, terminator,
; coercions, layout; a list category [C] is a vector of C, the levels coercions declares are C) and
; an Inductives block (indexed families, their sorts carrying their data; lib/tcalc_gslt_module.metta).
; The module is
; elaborated as its module algebra says (lib/tcalc_gslt_module.metta): the theories of its imports
; under their qualifiers, theories applied to arguments, joined, extended, let-bound, Exports and
; Replacements; its language is its entry `theory T(ARGS)`, or its only theory, or the theory
; named.  Then, as elaboration reads the declarations: a name written (One) is the nullary constructor One
; where the theory declares one; a collection constructor that shares its carrier with another is
; represented by its application (wrapped) unless it is declared bare; the equations of a binary
; operation a collection constructor replaced become that constructor's algebra; an application of
; a bare collection constructor to a collection is that collection; a metavariable filling an
; abstraction slot is eta-long, under the binders of the slot's telescope; an application of an
; abstraction is the substitution it denotes ((subst ^x.b a) is [a/#0]b, a chain nested
; substitutions), and an open application retains its function and arguments; a collection
; literal takes the kind of the position it fills; the sorts constructors use and nothing declares
; are declared; the relations premises query get the argument sorts their uses give them
; (LanguageSortInference.inferLanguageSignatures); and every equation and rule has the sorts its
; positions give its variables, a declared sort kept (SchemaSortInference.inferTypeContext).  The
; data:
;
;   pattern   (bvar N) (fvar NAME) (apply LABEL ARGS) (lambda BINDER BODY) (mlambda K NAMES BODY)
;             (subst BODY VALUE) (coll KIND ELEMENTS REST), KIND vec | bag | set,
;             BINDER and REST none | (some NAME)
;   type      (tbase SORT) (tarrow D C) (tmulti B) (tcoll KIND E); SORT a name, or for an indexed
;             family (apply FAMILY DATA) or (fvar NAME), a variable of the constructor's telescope
;   parameter (psimple NAME TYPE) (pabs BINDER NAME TYPE) (pmulti NAMES NAME TYPE)
;   rule      (grule LABEL CATEGORY PARAMS ALGEBRA REPRESENTATION),
;             ALGEBRA none | (algebra FLATTEN UNIT) | (indexed NAMES TYPES RESULT), REPRESENTATION
;             bare | wrapped; an indexed constructor's telescope, each type and the result over the
;             names before it
;   premise   (fresh NAME TERM) (step SOURCE TARGET) (query RELATION ARGS) (allof COLL PARAM BODY);
;             gslt/formation/conditions.metta reads two more relations, (absence J) and (condition:comparison SIGN SORT)
;   declaration (equation NAME CONTEXT PREMISES LEFT RIGHT BINDINGS)
;             (rewrite NAME CONTEXT PREMISES LEFT RIGHT BINDINGS), CONTEXT of (NAME TYPE)
;   language  (language NAME TYPES TERMS EQUATIONS REWRITES)
; Lists are (LCons x xs) and LNil.  What the reading does not have is refused with its reason: a
; module that does not parse, a telescope with a repeated or shadowing name, a
; module elaboration refuses (an unknown name or theory, an argument that is no instance of its
; parameter's theory, colliding declarations, a replacement that changes typing or adds laws), and a
; declaration whose variables, or a relation whose arguments, have no unique sort (a variable at two sorts,
; at no position that determines one, or read two ways).  In a language of indexed families a label
; no constructor declares is an operation, whose type is not in the module: its arguments determine
; no sort, and a variable only operations hold has none.
; Module applications and parameter inference both consult declaration formation.
!(import! &self "tcalc_gslt_ident.metta")
!(import! &self system)
!(import! &self fs)
!(import! &self "tcalc_gslt_str_map.metta")
!(import! &self "gslt/syntax/sequences.metta")
!(import! &self "gslt/syntax/fields.metta")
!(import! &self "gslt/syntax/diagnostics.metta")
!(import! &self "gslt/binding/patterns.metta")
!(import! &self "gslt/presentation/notation.metta")
!(import! &self "gslt/presentation/priorities.metta")
!(import! &self "gslt/presentation/module_tree.metta")
!(import! &self "gslt/presentation/clause_names.metta")
!(import! &self "gslt/presentation/theories.metta")
!(import! &self "gslt/presentation/extensions.metta")
!(import! &self "gslt/presentation/layers.metta")
!(import! &self "gslt/presentation/applications.metta")
!(import! &self "gslt/presentation/imports.metta")
!(import! &self "gslt/binding/unification.metta")
!(import! &self "gslt/formation/conditions.metta")
!(import! &self "gslt/formation/parameters.metta")
!(import! &self "gslt/formation/undeclared_names.metta")
!(import! &self "gslt/formation/names_below_binders.metta")
!(import! &self "gslt/formation/handed_on.metta")
!(import! &self "gslt/presentation/formals.metta")
!(import! &self "gslt/syntax/grammar.metta")
!(import! &self "gslt/syntax/constructor_lines.metta")
!(import! &self "gslt/syntax/clauses.metta")
!(import! &self "gslt/syntax/nullary_heads.metta")
!(import! &self "gslt/binding/sites.metta")
!(import! &self "gslt/presentation/term_index.metta")
!(import! &self "gslt/binding/substitution.metta")
!(import! &self "gslt/binding/printing.metta")
!(import! &self "gslt/binding/abstraction.metta")
!(import! &self "gslt/formation/signatures.metta")
!(import! &self "gslt/presentation/profile_data.metta")
!(import! &self "gslt/presentation/reader.metta")
!(import! &self "gslt/presentation/concrete_grammar.metta")
!(import! &self "gslt/presentation/concrete_terms.metta")
!(import! &self "gslt/presentation/concrete_rules.metta")
