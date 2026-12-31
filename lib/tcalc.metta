; The transform calculus, tcalc, as a module of MeTTa: (import! &self tcalc).
; tcalc is a moving target, a family of transform steps that differ in a few
; choices; every answer starts with the interpretation it was computed under.
; A program can be a single sectioned expression, for example
; (tcalc (space set (x)) (transforms (a (take (x)) (make (y))))),
; an expression of its forms as a .tcalc file writes them,
; ((step one) (token 1) (transform a (take (token $x)) (make (got a $x)))),
; or the same forms as text.
; A profile is a string of axis settings, as --profile takes it; "" for none.
; A variable in an atom is an unknown of the state; an unknown in an answer is
; the variable $uN. A malformed program returns the reader diagnostic.
; See docs/tcalc.md, section 9.

; The program of a file, in tcalc's own, f1r3lang or CHR notation (by suffix).
(: tcalc:load (-> %Undefined% Atom))
(: __cetta_lib_tcalc_load (-> Atom Atom))
(= (tcalc:load $path)
   (function (chain (eval (__cetta_lib_tcalc_load $path)) $result (return $result))))

; A run, as cetta --lang tcalc prints it: per interpretation its line, then
; (outcome ATOM ...) per outcome, (ambiguous ...) and (explored ...).
(: tcalc:outcomes (-> Atom %Undefined% Atom))
(: __cetta_lib_tcalc_outcomes (-> Atom Atom Atom))
(= (tcalc:outcomes $program $profile)
   (function (chain (eval (__cetta_lib_tcalc_outcomes $program $profile)) $result (return $result))))

; Explore with the atoms of STATE added to the program's initial atoms. Repeated
; questions can share the parsed rules. Each starts a new search and budget.
(: tcalc:outcomes-with (-> Atom %Undefined% Atom Atom))
(: __cetta_lib_tcalc_outcomes_with (-> Atom Atom Atom Atom))
(= (tcalc:outcomes-with $program $profile $state)
   (function (chain (eval (__cetta_lib_tcalc_outcomes_with $program $profile $state)) $result (return $result))))

; Q-DAG transports closed, scoped values between readers. Unpacking a
; term checks the wire structure and the requested display bound only.
; The receiving program still has to check the claim.
(: tcalc:pack (-> Atom Atom))
(: __cetta_lib_tcalc_pack (-> Atom Atom))
(= (tcalc:pack $value)
   (function (chain (eval (__cetta_lib_tcalc_pack $value)) $result (return $result))))
(: tcalc:unpack (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_tcalc_unpack (-> Atom Atom Atom))
(= (tcalc:unpack $data $limit)
   (function (chain (eval (__cetta_lib_tcalc_unpack $data $limit)) $result (return $result))))

; Ask the host for a checked order on the elaborated program. The normal
; runner handles other observations and any undecided case. A worker
; count of one still permits elimination of redundant execution orders.
(: tcalc:planned-outcomes (-> Atom %Undefined% Number Atom))
(: __cetta_lib_tcalc_planned_outcomes (-> Atom Atom Atom Atom))
(= (tcalc:planned-outcomes $program $profile $workers)
   (function (chain (eval (__cetta_lib_tcalc_planned_outcomes $program $profile $workers)) $result (return $result))))

; Compile a regular token expression read by the language-definition
; library, or compare the complete words of two such expressions.
(: tcalc:token-automaton (-> Atom Atom))
(: __cetta_lib_tcalc_token_automaton (-> Atom Atom))
(= (tcalc:token-automaton $pattern)
   (function (chain (eval (__cetta_lib_tcalc_token_automaton $pattern)) $result (return $result))))

(: tcalc:token-inclusion (-> Atom Atom Atom))
(: __cetta_lib_tcalc_token_inclusion (-> Atom Atom Atom))
(= (tcalc:token-inclusion $left $right)
   (function (chain (eval (__cetta_lib_tcalc_token_inclusion $left $right)) $result (return $result))))

; Work available with this profile and no program override.
(: tcalc:profile-budget (-> %Undefined% Number))
(: __cetta_lib_tcalc_profile_budget (-> Atom Atom))
(= (tcalc:profile-budget $profile)
   (function (chain (eval (__cetta_lib_tcalc_profile_budget $profile)) $limit (return $limit))))

; One step from a state, an expression of atoms: per interpretation its line,
; then (successor ATOM ...) per state reached and (stepped ...).
(: tcalc:step (-> Atom %Undefined% Atom Atom))
(: __cetta_lib_tcalc_step (-> Atom Atom Atom Atom))
(= (tcalc:step $program $profile $state)
   (function (chain (eval (__cetta_lib_tcalc_step $program $profile $state)) $result (return $result))))

; In each outcome, the atoms a read of the pattern can select: per
; interpretation its line, then (answers (outcome ATOM ...) ATOM ...).
(: tcalc:query (-> Atom %Undefined% Atom Atom))
(: __cetta_lib_tcalc_query (-> Atom Atom Atom Atom))
(= (tcalc:query $program $profile $pattern)
   (function (chain (eval (__cetta_lib_tcalc_query $program $profile $pattern)) $result (return $result))))

; The permutation that puts canonical terms in carrier order. OPEN counts
; common outer abstractions to open before comparing their bodies.
(: tcalc:collection-order (-> Atom %Undefined% Atom))
(: __cetta_lib_tcalc_collection_order (-> Atom Atom Atom))
(= (tcalc:collection-order $members $open)
   (function (chain (eval (__cetta_lib_tcalc_collection_order $members $open)) $order (return $order))))

; Each typed rule occurrence and its alpha class in the admitted program.
(: tcalc:rule-classes (-> Atom Atom))
(: __cetta_lib_tcalc_rule_classes (-> Atom Atom))
(= (tcalc:rule-classes $program)
   (function (chain (eval (__cetta_lib_tcalc_rule_classes $program)) $classes (return $classes))))

; Evaluate CALL in SPACE through demand-driven tcalc rules guarded by per-head
; version counters, preserving exact MeTTa answer multiplicities and returning
; each answer directly. Undefined heads stay data and definitions outside the
; compiled fragment run on the interpreter.
(: tcalc:space-eval (-> %Undefined% Atom Atom))
(: __cetta_lib_tcalc_space_eval (-> Atom Atom Atom))
(= (tcalc:space-eval $space $call)
   (function (chain (eval (__cetta_lib_tcalc_space_eval $space $call)) $result (return $result))))

; Inspect the compiled program rooted at HEAD. If there is no image the
; application remains intact and can be evaluated after the space changes.
(: tcalc:space-program (-> %Undefined% Atom Atom))
(: __cetta_lib_tcalc_space_program (-> Atom Atom Atom))
(= (tcalc:space-program $space $head)
   (function (chain (eval (__cetta_lib_tcalc_space_program $space $head)) $result (return $result))))

; Inspect the per-head version-guarded cache for a space and head symbol:
; returns (tcalc-cache-stats (compiles N) (hits M) (deps (h1 h2 ...))).
(: tcalc:space-cache-stats (-> %Undefined% Atom Atom))
(: __cetta_lib_tcalc_space_cache_stats (-> Atom Atom Atom))
(= (tcalc:space-cache-stats $space $head)
   (function (chain (eval (__cetta_lib_tcalc_space_cache_stats $space $head)) $result (return $result))))

; A session is a program that is read once and answers one operation after the
; other. Its arguments are not evaluated. An error is an Error and changes
; nothing. A VERDICT is checked, invalid, undecided, incomplete (the budget of
; the program ran out) or needs-obligations (it holds here, but not at all
; values of its names). See docs/tcalc.md, section 9.
(: tcalc:open (-> Atom %Undefined% Atom))
(: __cetta_lib_tcalc_open (-> Atom Atom Atom))
(= (tcalc:open $program $profile)
   (function (chain (eval (__cetta_lib_tcalc_open $program $profile)) $session (return $session))))

; Dense rows for a session's input reader. These are source forms, outside
; the logical store. (put N FORM) answers stored or external, (at N) answers
; (row FORM) or external. A reader keeps external forms itself.
; An optional (scan TEXT)... (finish) before row zero indexes decimal uses.
; (keep N) adds a root. (cut LINE) and then (more) until () enumerate
; last-use candidates in the new rows. Only the reader can release them.
(: tcalc:input (-> %Undefined% Atom Atom))
(: __cetta_lib_tcalc_input (-> Atom Atom Atom))
(= (tcalc:input $session $operation)
   (function (chain (eval (__cetta_lib_tcalc_input $session $operation)) $result (return $result))))

; More entries at the end of a table, the first with this number: (terms TABLE NEXT).
; (of TABLE NUMBER) stands for an entry in all that this session reads later.
; (instantiate TABLE FIRST COUNT BODY) supplies the loose indices of
; BODY from COUNT closed values in binding order. It reads only the
; slots it uses. Missing, released and open arguments cannot supply a
; referenced index. An inner abstraction keeps its bound variables.
(: tcalc:terms (-> %Undefined% Atom Atom Atom Atom))
(: __cetta_lib_tcalc_terms (-> Atom Atom Atom Atom Atom))
(= (tcalc:terms $session $table $first $entries)
   (function (chain (eval (__cetta_lib_tcalc_terms $session $table $first $entries)) $result (return $result))))

; These entries of the table, (N ...), stand for nothing from now on: (released TABLE).
; Their numbers stay taken, and what was made with the entries stays as it is.
(: tcalc:release (-> %Undefined% Atom Atom Atom))
(: __cetta_lib_tcalc_release (-> Atom Atom Atom Atom))
(= (tcalc:release $session $table $numbers)
   (function (chain (eval (__cetta_lib_tcalc_release $session $table $numbers)) $result (return $result))))

; A line is a judgment under a label, or (sequent CONTEXT JUDGMENT) with names
; and hypotheses. A derivation cites it as the inference (line LABEL VALUE ...).
; This one is taken as it stands, and questions are answered with it: (given LABEL).
(: tcalc:given (-> %Undefined% Atom Atom Atom))
(: __cetta_lib_tcalc_given (-> Atom Atom Atom Atom))
(= (tcalc:given $session $label $statement)
   (function (chain (eval (__cetta_lib_tcalc_given $session $label $statement)) $result (return $result))))

; A constructor that the program does not have, with all that is said about it:
; (extended HEAD). It is written as in a program, (telescope HEAD TYPE) or
; (result-sort HEAD SORT), and a statement as for tcalc:given. Each has the
; constructor in the inputs of its judgment, and is the line (said HEAD N) with
; its number from one.
(: tcalc:extend (-> %Undefined% Atom Atom Atom))
(: __cetta_lib_tcalc_extend (-> Atom Atom Atom Atom))
(= (tcalc:extend $session $constructor $statements)
   (function (chain (eval (__cetta_lib_tcalc_extend $session $constructor $statements)) $result (return $result))))

; The last sequent of a derivation becomes a line if it holds at all values of
; its names: (lemma LABEL VERDICT).
(: tcalc:lemma (-> %Undefined% Atom Atom Atom))
(: __cetta_lib_tcalc_lemma (-> Atom Atom Atom Atom))
(= (tcalc:lemma $session $label $derivation)
   (function (chain (eval (__cetta_lib_tcalc_lemma $session $label $derivation)) $result (return $result))))

; Whether a derivation ends with exactly this judgment, without names and
; hypotheses: (proof VERDICT).
(: tcalc:prove (-> %Undefined% Atom Atom Atom))
(: __cetta_lib_tcalc_prove (-> Atom Atom Atom Atom))
(= (tcalc:prove $session $judgment $derivation)
   (function (chain (eval (__cetta_lib_tcalc_prove $session $judgment $derivation)) $result (return $result))))

; What terms, lemma or prove answers to the text of somebody else. The text is
; one form: (terms TABLE FIRST ENTRY ...) for this table, (lemma LABEL
; DERIVATION), or a derivation of this judgment, () where none is expected.
(: tcalc:submit (-> %Undefined% Atom Atom %Undefined% Atom))
(: __cetta_lib_tcalc_submit (-> Atom Atom Atom Atom Atom))
(= (tcalc:submit $session $table $judgment $text)
   (function (chain (eval (__cetta_lib_tcalc_submit $session $table $judgment $text)) $result (return $result))))

; What the line with this label says: (line LABEL STATEMENT), none for no line.
(: tcalc:line (-> %Undefined% Atom Atom))
(: __cetta_lib_tcalc_line (-> Atom Atom Atom))
(= (tcalc:line $session $label)
   (function (chain (eval (__cetta_lib_tcalc_line $session $label)) $result (return $result))))

; The answers to a question, without their proofs:
; (asked VERDICT (terms TABLE FIRST ENTRY ...) ANSWER ...), where the VERDICT is
; answered, refused, incomplete or undecided. The question is a judgment, or
; (sequent CONTEXT JUDGMENT), with all arguments or with its inputs alone. An
; ANSWER has a PART for each output that the question leaves open: the number of
; an entry of this table, which gets the new ones, or (of TABLE NUMBER).
(: tcalc:ask (-> %Undefined% Atom Atom Atom))
(: __cetta_lib_tcalc_ask (-> Atom Atom Atom Atom))
(= (tcalc:ask $session $table $question)
   (function (chain (eval (__cetta_lib_tcalc_ask $session $table $question)) $result (return $result))))

; Why a question is refused: (refusals VERDICT (terms TABLE FIRST ENTRY ...) QUESTION ...),
; with every question that is refused when this one is asked, once. No inference
; derives an answer to any of them. Each is (J PART ...) with its inputs alone,
; or (sequent (context ...) (J PART ...)).
(: tcalc:refusals (-> %Undefined% Atom Atom Atom))
(: __cetta_lib_tcalc_refusals (-> Atom Atom Atom Atom))
(= (tcalc:refusals $session $table $question)
   (function (chain (eval (__cetta_lib_tcalc_refusals $session $table $question)) $result (return $result))))

; A command in the same form: (fired VERDICT (terms TABLE FIRST ENTRY ...) PART ...)
; with a PART for each atom that it has published.
(: tcalc:fire (-> %Undefined% Atom Atom Atom))
(: __cetta_lib_tcalc_fire (-> Atom Atom Atom Atom))
(= (tcalc:fire $session $table $command)
   (function (chain (eval (__cetta_lib_tcalc_fire $session $table $command)) $result (return $result))))

; The answers to one question or command of the program.
; In an unfiltered Transform session, (observe HEAD (INPUT ...)) runs
; on these extra inputs for this call alone. Each (projection ATOM ...)
; row contains all occurrences headed by HEAD in one terminal state.
; An empty row is still a row. Check the explored result for completion
; and cycles before drawing conclusions from missing results.
;
; The session forms (ask TABLE GOAL), (refusals TABLE GOAL) and
; (ask-command TABLE COMMAND) may end in an additional (budget N).
; The search then has at most the smaller of N and the session budget.
; A single ask or ask-command may use (budget N in-order) to give
; first-answer inferences their turns in source order without their
; individual allowances. It shares no first answers with other calls.
; This leaves the session setting and the input formation step unchanged.
; An incomplete attempt at a command has published no facts.
(: tcalc:command (-> %Undefined% Atom Atom))
(: __cetta_lib_tcalc_command (-> Atom Atom Atom))
(= (tcalc:command $session $form)
   (function (chain (eval (__cetta_lib_tcalc_command $session $form)) $result (return $result))))

; The atoms that its store holds now.
(: tcalc:facts (-> %Undefined% Atom))
(: __cetta_lib_tcalc_facts (-> Atom Atom))
(= (tcalc:facts $session)
   (function (chain (eval (__cetta_lib_tcalc_facts $session)) $result (return $result))))

; Run a list of Transform session commands against a program using the shared
; parallel-prefix wave engine with explicit thread count (>= 1). Mutating
; commands (terms, release, given, extend, lemma, ask, refusals, fire) run
; serially as prefix barriers; read-only commands (proof, line, query, derive,
; form-judgment, derive-sequent, form-sequent, form-term, read-judgment,
; read-sequent) execute in parallel waves with exact 1-thread answer parity.
(: tcalc:batch (-> Atom %Undefined% Atom %Undefined% Atom))
(: __cetta_lib_tcalc_batch (-> Atom Atom Atom Atom Atom))
(= (tcalc:batch $program $profile $commands $threads)
   (function (chain (eval (__cetta_lib_tcalc_batch $program $profile $commands $threads)) $result (return $result))))

; Live guest sessions and the three ways to issue checked operations on their handles.
(: __cetta_lib_tcalc_guest_open (-> Atom Atom))
(= (mg:tcalc)
   (function (chain (eval (__cetta_lib_tcalc_guest_open hotg)) $result (return $result))))
(= (dk:tcalc)
   (function (chain (eval (__cetta_lib_tcalc_guest_open dedukti)) $result (return $result))))
(: __cetta_lib_tcalc_guest_view (-> Atom Atom Atom))
(: tcalc:view (-> %Undefined% %Undefined% Atom))
(= (tcalc:view $origin $style)
   (function (chain (eval (__cetta_lib_tcalc_guest_view $origin $style)) $result (return $result))))
(: __cetta_lib_tcalc_guest_node (-> Atom Atom Atom Atom))
(: tcalc:node (-> %Undefined% Atom Atom Atom))
(= (tcalc:node $origin $operation $operands)
   (function (chain (eval (__cetta_lib_tcalc_guest_node $origin $operation $operands)) $result (return $result))))
(: __cetta_lib_tcalc_guest_infer (-> Atom Atom Atom Atom))
(: tcalc:infer (-> %Undefined% Atom Atom Atom))
(= (tcalc:infer $origin $operation $operands)
   (function (chain (eval (__cetta_lib_tcalc_guest_infer $origin $operation $operands)) $result (return $result))))
(: __cetta_lib_tcalc_guest_declare (-> Atom Atom Atom Atom))
(: tcalc:declare (-> %Undefined% Atom Atom Atom))
(= (tcalc:declare $origin $operation $operands)
   (function (chain (eval (__cetta_lib_tcalc_guest_declare $origin $operation $operands)) $result (return $result))))
(: __cetta_lib_tcalc_guest_inspect (-> Atom Atom Atom Atom))
(: tcalc:inspect (-> %Undefined% Atom Atom Atom))
(= (tcalc:inspect $origin $operation $operands)
   (function (chain (eval (__cetta_lib_tcalc_guest_inspect $origin $operation $operands)) $result (return $result))))
(: __cetta_lib_tcalc_guest_same (-> Atom Atom Atom))
(: tcalc:same (-> %Undefined% %Undefined% Atom))
(= (tcalc:same $a $b)
   (function (chain (eval (__cetta_lib_tcalc_guest_same $a $b)) $result (return $result))))
(: __cetta_lib_tcalc_guest_reg_set (-> Atom Atom Atom Atom))
(: tcalc:reg-set (-> %Undefined% %Undefined% %Undefined% Atom))
(= (tcalc:reg-set $flat $index $value)
   (function (chain (eval (__cetta_lib_tcalc_guest_reg_set $flat $index $value)) $result (return $result))))
(: __cetta_lib_tcalc_guest_reg_get (-> Atom Atom Atom))
(: tcalc:reg-get (-> %Undefined% %Undefined% Atom))
(= (tcalc:reg-get $flat $index)
   (function (chain (eval (__cetta_lib_tcalc_guest_reg_get $flat $index)) $result (return $result))))
(: __cetta_lib_tcalc_guest_reg_infer (-> Atom Atom Atom Atom Atom))
(: tcalc:reg-infer (-> %Undefined% %Undefined% Atom Atom Atom))
(= (tcalc:reg-infer $flat $destination $operation $registers)
   (function (chain (eval (__cetta_lib_tcalc_guest_reg_infer $flat $destination $operation $registers)) $result (return $result))))
(: __cetta_lib_tcalc_guest_begin (-> Atom Atom Atom))
(: tcalc:begin (-> %Undefined% Atom Atom))
(= (tcalc:begin $frames $operation)
   (function (chain (eval (__cetta_lib_tcalc_guest_begin $frames $operation)) $result (return $result))))
(: __cetta_lib_tcalc_guest_cite (-> Atom Atom Atom))
(: tcalc:cite (-> %Undefined% %Undefined% Atom))
(= (tcalc:cite $frames $operand)
   (function (chain (eval (__cetta_lib_tcalc_guest_cite $frames $operand)) $result (return $result))))
(: __cetta_lib_tcalc_guest_return (-> Atom Atom))
(: tcalc:return (-> %Undefined% Atom))
(= (tcalc:return $frames)
   (function (chain (eval (__cetta_lib_tcalc_guest_return $frames)) $result (return $result))))
(: __cetta_lib_tcalc_guest_cancel (-> Atom Atom))
(: tcalc:cancel (-> %Undefined% Atom))
(= (tcalc:cancel $frames)
   (function (chain (eval (__cetta_lib_tcalc_guest_cancel $frames)) $result (return $result))))

; A kernel of region words, as text (langdef/tcalc/RegionWords.module), made ready to
; run once. KINDS says how it stops, Turns or Whole, and then the kind of its answer and of
; each argument, Whole or Term. A call of it has the list of arguments and answers (Answer
; VALUE), or (Rest (VALUE ...)): whoever asks goes on with these arguments, or (Turn (VALUE
; ...)): it is worth coming back after one turn. (tcalc:term-word TERM) is the number that
; stands for a name, a truth value or a number inside of a kernel.
(: __cetta_lib_tcalc_kernel (-> Atom Atom Atom))
(: tcalc:kernel (-> %Undefined% %Undefined% Atom))
(= (tcalc:kernel $text $kinds)
   (function (chain (eval (__cetta_lib_tcalc_kernel $text $kinds)) $result (return $result))))
; (tcalc:kernel-holds KERNEL NAME TRUTH now): somebody has looked whether the kernel, which
; the one equation of the function NAME calls, stands for the equations of the program.
; After the next change of them a call is answered (Stale (VALUE ...) SINCE), to look again
; and say it with SINCE in place of now; or the language goes on.
(: __cetta_lib_tcalc_kernel_holds (-> Atom Atom Atom Atom Atom))
(: tcalc:kernel-holds (-> %Undefined% Atom %Undefined% Atom Atom))
(= (tcalc:kernel-holds $kernel $function $holds $since)
   (function (chain (eval (__cetta_lib_tcalc_kernel_holds $kernel $function $holds $since)) $result (return $result))))
(: __cetta_lib_tcalc_term_word (-> Atom Atom))
(: tcalc:term-word (-> Atom Atom))
(= (tcalc:term-word $term)
   (function (chain (eval (__cetta_lib_tcalc_term_word $term)) $result (return $result))))
(: __cetta_lib_tcalc_kernel_call (-> Atom Atom Atom))
(: tcalc:kernel-call (-> %Undefined% %Undefined% Atom))
(= (tcalc:kernel-call $kernel $arguments)
   (function (chain (eval (__cetta_lib_tcalc_kernel_call $kernel $arguments)) $result (return $result))))
