; An observation of a GSLT module's runs: one declaration with parameters, written over the query
; writer's program, its atoms and halt, and answered by a run.  docs/tcalc.md, section 11
; (Observations).
;
;   !(import! &self "lib/tcalc_gslt_observe.metta")
;   !(tcalc:gslt-observe (observe (target (term "Two"))) "Clock.module" "" LNil "Time" "One" LNil)
;       ; (observed yes)
;   !(tcalc:gslt-observe-write OBSERVATION PATH THEORY SUPPLY SORT START RELATIONS OUT)
;
; An observation is (observe ENTRY ...), each entry (PARAMETER VALUE).  A parameter not given takes
; its default, the point the query writer and (halt T) stand at:
;   target       (term "T"), (class "T"), (pattern "P"), branching or normal-form, any number of them
;   ltl          a formula over targets instead: (eventually A), (always A), (until A B), (then A B),
;                or (not F) of one of them, read along each run by a monitor automaton
;   combine      all (each target) or any (one of them)
;   modality     may (some run), invariant (no run: the targets are the violations), must (every
;                maximal run), or (bounded N) (may, within N moves); default may
;   arrow        =>* (zero moves or more), =>+ (one or more), =>1 (one), =>! (to a normal form);
;                default =>*
;   depth        N moves explored; default: no bound
;   fuel         K units of work for the run; default 1000000, and asked where the search is raw
;                by default
;   cardinality  first, (k N) or all witnesses; default first
;   returned     verdict, witness, path or count; default verdict
;   search       raw or canonical; default canonical where the module's checks admit it
;                (tcalc:gslt-checks), raw otherwise
; The answer is (observed VERDICT) or (observed VERDICT DETAIL), VERDICT yes, no or unknown, unknown
; when a bound, of depth or fuel, stops the run before the answer is determined; a malformed observation
; gives (tcalc:gslt-invalid REASON DETAIL). Other interpretations keep the original request.  The program's first line says the
; search it was written under and why.
;
; An answer is returned on a prefix of the exploration when it is allowed for every completion of
; that prefix.  Atoms that, once made, stay (a target reached, k of them, a violation, a cycle that
; avoids a target, a monitor's good or bad prefix) end the run by halt; an answer that needs the
; whole exploration (no, for may; yes, for invariant and must; all witnesses; a count; a normal form,
; which is the absence of any move; a formula's verdict on a run that ends or cycles before its
; monitor decides) is read at the run's end, and is unknown when a bound ended it first.
!(import! &self "tcalc_gslt.metta")
!(import! &self "gslt/execution/run_observations.metta")
