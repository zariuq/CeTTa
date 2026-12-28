; A GSLT module compiled to a transform program, run by tcalc.  docs/tcalc.md, section 11.
;
;   !(import! &self "lib/tcalc_gslt.metta")
;   !(tcalc:gslt-write "Rho.module" "" LNil run "rho.tcalc")       ; (tcalc:gslt-written "rho.tcalc")
;   !(tcalc:gslt-reach-write "Rho.module" "" LNil "Proc" START 2 TARGETS LNil "reach.tcalc")
; THEORY "" reads the module's entry theory; SUPPLY lists the labels the data relation draws on;
; terms are written in the module's notation; a refusal is (tcalc:gslt-refused REASON DETAIL).
; Each writer has a -with form taking a list of policies first, (typing T) and (search S): typing
; check-open (the default on a language of simple sorts), check-when-scoped (the default with an
; indexed family), unify or check; search raw (default), canonical, skip-internal, raw-classes or
; coverage, a search by representatives refused where the module's checks fail
; (tcalc:gslt-checks; lib/tcalc_gslt_clauses.metta; docs/tcalc.md). RELATIONS supplies facts.
; Modules issuing rigid names run via lib/tcalc_gslt_transform.metta.
;
; The module is read by lib/tcalc_gslt_read.metta and compiled as MeTTapedia's uniform compiler
; compiles a language (EquationRules.clausesOf and compile, on its canonical presentation, binder
; names erased): moded clauses for its rules (a left side matched, bags and sets by picking their
; elements, premises as goals, the right side instantiated scope-correctly), for collections,
; scopes, lowering and abstraction, quantified premises, data over a supply and the moves of a
; run, and, when it has equations or laws, each equation's orientations at the sorts where they
; are typed with their converses, congruence at typed places, the laws of bags, sets and
; collection algebras, typing by its policy, object terms and renamings.  The clauses are
; read by the demand transformation (DemandTransformation.runRules): an entry, two rules per
; question and an exit per clause, over the atoms (demand R x), (answer R x y) and the stage atoms
; of each clause; every rule only reads and makes, so over a set store under step every a run
; from given demands reaches one store.  A run moves along `move` from (current x); the commit
; takes the current atom.  For reachability the commit reads instead, with a count of moves left:
; (reach N x) holds for every term within N moves of the start, or under a representative search
; for the representatives of their classes.
;
; Refused with the reason, by class: what the reader refuses (lib/tcalc_gslt_read.metta), and
; what the compiler refuses by name: premises of a shape it does not read (premises), a right
; side with binder names (binderNames), a rest of a right side that cannot be spliced
; (restOfResult), a binding declaration the clauses do not read (declaredBinding), an equation no
; side of which determines its sort (equationSort), typed at no sort its sides determine
; (equationUntyped), or each of whose typed orientations leaves a variable unbound
; (equationUnbound).
; Demand clauses, seed terms and the execution policy share one rule vocabulary.
!(import! &self "tcalc_gslt_declared.metta")
!(import! &self "gslt/compilation/clause_families.metta")
!(import! &self fs)
!(import! &self "gslt/execution/transform.metta")
!(import! &self "gslt/compilation/demand.metta")
!(import! &self "gslt/compilation/demand_rules.metta")
!(import! &self "gslt/compilation/render.metta")
!(import! &self "gslt/compilation/programs.metta")
!(import! &self "gslt/compilation/seeds.metta")
!(import! &self "gslt/compilation/static.metta")
