; Compositional execution rules shared by the evaluator and its
; accelerators.  Native artifacts are compiled from these presentations;
; the general evaluator remains the semantic fallback outside a generated
; program's admitted fragment.

; An effect is a set of what evaluating a term may do: read a space or
; another changing store (relational-query), and change the world, a space, a
; state, the token registry, a file or a stream (world-write).  Joining is
; union.
(gslt relational-may-effect
  (sort Effect)
  (value pure)
  (value relational-query)
  (value world-write)
  (op join-effect 2)
  (law join-pure-left
    (= (join-effect pure $effect) $effect))
  (law join-pure-right
    (= (join-effect $effect pure) $effect))
  (law join-idempotent
    (= (join-effect $effect $effect) $effect))
  (law join-commutative
    (= (join-effect $left $right) (join-effect $right $left)))
  (law join-associative
    (= (join-effect (join-effect $a $b) $c)
       (join-effect $a (join-effect $b $c))))
  (rule atom-effect
    (= (effect $atom) pure))
  ; An expression whose head names nothing still has its elements
  ; evaluated, in HE and in PeTTa: their calls count.
  (rule inert-expression-effect
    (= (effect (InertExpr $head $children))
       (fold join-effect pure (map effect $children))))
  (rule opaque-head-expression-effect
    (= (effect (OpaqueHeadExpr $head $children))
       (head-effect $head)))
  (rule active-expression-effect
    (= (effect (ActiveExpr $head $children))
       (join-effect
         (head-effect $head)
         (fold join-effect pure (map effect $children)))))
  ; A matched operand is compared with a pattern, and its instruction
  ; never evaluates it.  A binding may carry part of it to an evaluated
  ; position, where that part is evaluated: the calls in it count, and its
  ; structure is not a call.  A space that meets a pattern other than a
  ; variable is queried; the value the operand holds when it is matched
  ; decides that, so an accelerator leaves such a match to the canonical
  ; evaluator.
  (rule matched-operand-effect
    (= (effect (MatchedOperand $syntax))
       (effect (calls-in $syntax))))
  ; A pattern-pair operand is a list of (pattern value) pairs: a pattern is
  ; matched and never evaluated, and a value is evaluated where its pattern
  ; matches, so the values' calls count and the patterns' do not.
  (rule pattern-pair-operand-effect
    (= (effect (PatternPairs $pairs))
       (fold join-effect pure (map effect (pair-values $pairs)))))
  ; A call of a macro definition evaluates its expansion: the arguments the
  ; definition evaluates before the call, and its body with the arguments it
  ; takes as written substituted, run where its syntax decides it.
  (rule macro-call-effect
    (= (effect (MacroCall $call))
       (join-effect (effect (evaluated-arguments $call))
                    (effect (expansion $call)))))
  (law matched-space-is-queried-canonically
    (implies (holds-space $value)
             (= (match-execution $value $pattern) canonical-evaluator)))
  (rule defined-head-effect
    (= (head-effect $space $head $revision)
       (least-fixed-point
         (equation-dependencies $space $head $revision))))
  (law revision-pins-defined-head-effect
    (implies
      (= (analysis-revision $analysis) (space-revision $space))
      (= (head-effect $analysis $head)
         (head-effect $space $head (space-revision $space)))))
  (law uncertain-head-is-conservative
    (= (head-effect uncertain)
       (join-effect relational-query world-write)))
  (law inert-symbol-is-pure
    (= (head-effect inert-symbol) pure))
  (law relational-coverage
    (implies (may-run-relational $expression)
             (= (join-effect (effect $expression) relational-query)
                (effect $expression))))
  (law world-write-coverage
    (implies (may-write-world $expression)
             (= (join-effect (effect $expression) world-write)
                (effect $expression)))))

(gslt streamed-solution-disposition
  (sort Disposition)
  (value contribute)
  (value additive-zero)
  (value transport-fault)
  (value consumer-stop)
  (rule malformed-solution
    (= (classify-solution malformed $cycle-state) transport-fault))
  (rule cyclic-solution
    (= (classify-solution decoded cyclic) additive-zero))
  (rule valid-solution
    (= (classify-solution decoded acyclic) contribute))
  (rule stopped-consumer
    (= (after-consumer contribute stop) consumer-stop)))

(gslt observation-profile
  (sort Visibility)
  (value erase)
  (value emit)
  (rule default-progress
    (= (observe default progress) erase))
  (rule diagnostic-progress
    (= (observe diagnostic progress) emit))
  (rule default-determinate-rule-use
    (= (observe default determinate-rule-use) erase))
  (rule diagnostic-determinate-rule-use
    (= (observe diagnostic determinate-rule-use) emit)))

; Placement and progress are separate from effects.  A known-pure call still
; needs a progress contract before it may occupy a responsive worker slot;
; conversely a yielding control form may remain coordinator-owned.  Unknown
; calls are never inferred to be local or bounded.
(gslt native-service-admission
  (sort PlacementAdvice)
  (placement local)
  (placement coordinator)
  (placement unresolved)
  (sort ProgressAdvice)
  (progress bounded)
  (progress yielding)
  (progress isolated)
  (progress unresolved-progress)
  (rule bounded-local
    (= (inline-service local bounded) admitted))
  (rule yielding-local
    (= (inline-service local yielding) admitted))
  (law isolated-needs-boundary
    (= (inline-service coordinator isolated) refused))
  (law unresolved-is-refused
    (= (inline-service unresolved unresolved-progress) refused)))

(gslt resource-lifetime
  (sort State)
  (state uninitialized)
  (state live $epoch)
  (state freed $epoch)
  ; These declarations compile into the Atom constructor's compositional
  ; resource summaries and into the consumers' leaf classifiers.  Resource
  ; discovery is therefore an image of the presentation, not a duplicated
  ; recursive checklist in each evaluator.
  (identity-bearing-grounded-kind space)
  (identity-bearing-grounded-kind state)
  (identity-bearing-grounded-kind capture)
  (identity-bearing-grounded-kind foreign)
  (identity-bearing-grounded-kind bindings)
  (thread-local-resource-symbol capture)
  (transition initialize uninitialized (live $epoch))
  (transition cleanup (live $epoch) (freed $epoch))
  (transition arena-reset (live $epoch) (live (succ $epoch)))
  (transition arena-free (live $epoch) (freed (succ $epoch)))
  (transition arena-reuse (freed $epoch) (live $epoch))
  (law reset-invalidates
    (= (allocation-valid-after arena-reset) False))
  (law free-invalidates
    (= (allocation-valid-after arena-free) False))
  (law resource-summary-composes
    (= (contains-thread-local-resource (Expr $children))
       (any contains-thread-local-resource $children)))
  (law identity-grounded-implies-thread-local
    (implies
      (identity-bearing-grounded-kind $kind)
      (thread-local-resource-kind $kind))))

(gslt determinate-equation-continuation
  (sort Evidence)
  (value singleton-head)
  (value flat-linear-lhs)
  (value range-restricted-rhs)
  (value revision-current)
  (value ground-call)
  (value register-guard)
  (value register-base)
  (value register-tail)
  (value register-recursive)
  (value call-policy-supported)
  (law unsupported-call-policy-falls-back
    (implies
      (not (call-policy-supported $call))
      (= (equation-execution $equation $call) canonical-evaluator)))
  (rule prepared-tail
    (implies
      (all-evidence singleton-head flat-linear-lhs
                    range-restricted-rhs revision-current ground-call
                    call-policy-supported)
      (= (equation-execution $equation $call) prepared-tail)))
  (rule prepared-register-step
    (implies
      (all-evidence singleton-head flat-linear-lhs
                    range-restricted-rhs revision-current ground-call
                    call-policy-supported
                    register-guard register-base register-tail)
      (= (equation-execution $equation $call) prepared-register-step)))
  (rule prepared-register-recursion
    (implies
      (all-evidence singleton-head flat-linear-lhs
                    range-restricted-rhs revision-current ground-call
                    call-policy-supported
                    register-recursive)
      (= (equation-execution $equation $call)
         prepared-register-recursion))))

(gslt total-expression-normalization
  (sort Evidence)
  (value exact-integer-leaf)
  (value total-integer-head)
  (rule exact-integer
    (implies
      (all-evidence exact-integer-leaf total-integer-head)
      (= (normalize-before-delay $expression) value)))
  (law total-normalization-is-unobservable
    (= (effects (normalize-before-delay $expression)) pure)))

(gslt value-allocation
  (sort AllocationClass)
  (value arena-owned-leaf)
  (value implicit-shared)
  (numeric-leaf-kind integer)
  (numeric-leaf-kind float)
  (numeric-leaf-kind big-integer)
  (numeric-leaf-kind rational)
  (rule transient-numeric-leaf
    (= (allocation-class (numeric-leaf $kind)) arena-owned-leaf))
  (rule published-value
    (= (allocation-class (publish $value)) implicit-shared))
  (law arena-owned-leaf-is-not-ambiently-interned
    (= (implicit-intern (numeric-leaf $kind)) False)))

(gslt register-expression-execution
  (sort ResultKind)
  (value exact-integer)
  (value boolean)
  (sort OperandDiscipline)
  (operand-discipline exact-integer-operands)
  (operand-discipline typed-structural-operands)
  (instruction integer-add)
  (instruction integer-subtract)
  (instruction integer-multiply)
  (instruction atom-equal)
  (instruction integer-equal)
  (instruction integer-less)
  (instruction integer-greater)
  (instruction integer-less-equal)
  (instruction integer-greater-equal)
  (instruction integer-remainder)
  (instruction integer-floor-modulo)
  (instruction-discipline integer-add exact-integer-operands)
  (instruction-discipline integer-subtract exact-integer-operands)
  (instruction-discipline integer-multiply exact-integer-operands)
  (instruction-discipline atom-equal typed-structural-operands)
  (instruction-discipline integer-equal exact-integer-operands)
  (instruction-discipline integer-less exact-integer-operands)
  (instruction-discipline integer-greater exact-integer-operands)
  (instruction-discipline integer-less-equal exact-integer-operands)
  (instruction-discipline integer-greater-equal exact-integer-operands)
  (instruction-discipline integer-remainder exact-integer-operands)
  (instruction-discipline integer-floor-modulo exact-integer-operands)
  (rule register-expression
    (implies
      (= (register-head-program $head) ($instruction $result-kind))
      (= (execute-register-expression ($head $arguments)) $result-kind)))
  (law register-expression-is-pure
    (= (effects (execute-register-expression $expression)) pure))
  (law register-applicability-is-preserved
    (implies
      (not (operand-discipline-satisfied $instruction $arguments))
      (= (register-execution $instruction $arguments)
         canonical-evaluator)))
  (law transient-applicability-does-not-publish-operands
    (= (publication-set
         (operand-discipline-satisfied $instruction
                                       (nursery-values $arguments)))
       ())))

(gslt prepared-pure-intrinsic-execution
  ; This is an extensible positive capability list, not a claim that every
  ; evaluator builtin is safe to stage.  A direct grounded dispatch reuses
  ; the canonical operation implementation.  Structural instructions name
  ; only their successful value case; every fault or zero-result case falls
  ; back to the canonical evaluator.
  (sort Instruction)
  (instruction grounded-dispatch)
  (instruction deconstruct-nonempty-expression)
  (instruction construct-expression-cons)
  (instruction concatenate-expressions)
  ; Invoke an explicitly listed, effect-free native through the same library
  ; dispatcher as the canonical evaluator.  Only a completed value, or an
  ; atomic expression result whose evaluation is the identity, belongs to
  ; this instruction.  Every failure, choice, suspension, or executable
  ; expression result abandons the speculative program and is replayed by
  ; the canonical evaluator.
  (instruction library-value-dispatch)
  ; Computed truths use the caller's Boolean constructor. A value projection
  ; keeps its original carrier instead of reinterpreting data as a truth.
  (instruction boolean-dispatch)
  ; One of the two evaluated operands, selected by the exact numeric order of
  ; what they stand for: PeTTa's min and max.  Operands that are not numbers
  ; replay canonically.
  (instruction comparison-select)
  (sort OperandDiscipline)
  (operand-discipline strict-all)
  ; A sequential connective demands its first operand.  When that value is
  ; the head's absorbing value it is the answer, and the second operand is
  ; never demanded.  Any other value demands the second operand, and the
  ; instruction runs on both values as a strict one does.
  (operand-discipline short-circuit)
  (rule intrinsic-is-pure
    (= (effects (prepared-pure-intrinsic $instruction $arguments)) pure))
  (law failed-intrinsic-replays-canonically
    (implies
      (not (intrinsic-applicable $instruction $arguments))
      (= (intrinsic-execution $instruction $arguments)
         canonical-evaluator)))
  (law absorbed-operand-is-not-demanded
    (implies
      (= (short-circuit-absorbing $head) $first)
      (= (intrinsic-execution short-circuit ($head $first $second))
         $first)))
  (law open-connective-is-strict
    (implies
      (not (= (short-circuit-absorbing $head) $first))
      (= (intrinsic-execution short-circuit ($head $first $second))
         (intrinsic-execution strict-all ($head $first $second))))))

(gslt execution-control-plans
  (sort Operation)
  (value sequence)
  (value branch)
  (value sequence-many)
  (value force)
  (value return-scope)
  (value ordered-choice)
  (value failure)
  (value scoped-commit)
  (value handle)
  (value return-value)
  (value construct)
  (value invoke)
  (value sequence-first)
  (value sequence-last)
  (value collect)
  (value match-branches)
  (value dispatch)
  (value first-success)
  ; These operations are selected by dialect elaboration of an occurrence,
  ; without giving its value or constructor head new source-call authority.
  (implicit-operation return-value)
  (implicit-operation construct)
  (implicit-operation invoke)
  ; A nonempty series runs every argument in source order and exposes the
  ; selected result. The zero-argument spelling is logical failure.
  (variadic-form petta prog1 sequence-first)
  (variadic-form petta progn sequence-last)
  ; The elaborator selects the legal order; every lowering keeps the body
  ; after the producer and its binding computation.
  (sequence-order source-first source first last)
  (sequence-order binder-first first source last)
  ; Preparation is a selected subsequence of these execution stages. The
  ; backend pushes the stages in reverse order onto its continuation stack.
  (preparation-step install-type 0)
  (preparation-step compute 1)
  (preparation-step check-return 2)
  (preparation-step check-type 3)
  (preparation-step bind 4)
  ; A ready invocation names its body and the source arguments prepared
  ; before entry. Source authority and live declaration demand are separate.
  (invocation-operation host)
  (invocation-operation predicate-value)
  (invocation-operation relational-member)
  (invocation-operation list-unary)
  (invocation-operation list-set)
  (invocation-operation read-term)
  (invocation-operation extension)
  (invocation-operation predicate-call)
  (invocation-head repr 1 host 0 1)
  (invocation-head member 2 relational-member 0 2)
  (invocation-head car-atom 1 list-unary 0 1)
  (invocation-head cdr-atom 1 list-unary 0 1)
  (invocation-head decons-atom 1 list-unary 0 1)
  (invocation-head decons 1 list-unary 0 1)
  (invocation-head last 1 list-unary 0 1)
  (invocation-head reverse 1 list-unary 0 1)
  (invocation-head msort 1 list-unary 0 1)
  (invocation-head sort 1 list-unary 0 1)
  (invocation-head sort 3 list-unary 0 3)
  (invocation-head sort-atom 1 list-unary 0 1)
  (invocation-form petta predicate 1 predicate-value 0 1)
  (invocation-form petta list-to-set 1 list-set 0 1)
  (invocation-form petta alpha-unique 1 list-set 0 1)
  (invocation-form petta exclude-item 2 list-set 0 2)
  (invocation-form petta sread 1 read-term 0 1)
  (invocation-form petta import-prolog-function 1 extension 0 1)
  (invocation-form petta call-predicate 1 predicate-call 0 1)
  (invocation-form petta asserta-predicate 1 predicate-call 0 1)
  (invocation-form petta assertz-predicate 1 predicate-call 0 1)
  (invocation-form petta retract-predicate 1 predicate-call 0 1)
  ; Coordinates address arguments, excluding the head. A plan describes
  ; source layout; source authority and evaluation strategy remain separate.
  ; The final field names an optional lowering to the admitted fold fragment.
  (source-head let 3 sequence (operands 1 0 2) (fold bind))
  (source-head chain 3 sequence (operands 0 1 2) (fold none))
  (source-head if 2 branch (operands 0 1 absent) (fold none))
  (source-head if 3 branch (operands 0 1 2) (fold branch))
  (source-head let* 2 sequence-many (operands 0 absent 1) (fold bind-sequence))
  (source-head eval 1 force (operands 0 absent absent) (fold evaluate))
  (source-head function 1 return-scope (operands 0 absent absent) (fold evaluate))
  (source-head superpose 1 ordered-choice (operands 0 absent absent) (fold none))
  (source-head collapse 1 collect (operands 0 absent absent) (fold none))
  (source-head once 1 first-success (operands 0 absent absent) (fold none))
  (source-head case 2 match-branches (operands 0 1 absent) (fold none))
  (source-head empty 0 failure (operands absent absent absent) (fold none))
  (dialect-form petta cut 0 scoped-commit (operands absent absent absent) (fold none))
  (dialect-form petta catch 1 handle (operands 0 absent absent) (fold none))
  ; Dispatch prepares a written application's operands and enters its head;
  ; a held application already supplies values. Force interprets code instead.
  (dialect-form petta reduce 1 dispatch (operands 0 absent absent) (fold none))
  ; Declarative basis modules for the 18 op-codes. Each language-level op-code
  ; names the small module, theory, primary judgment, and constructor that state
  ; what holds. A language matching the definition up to names admits the op-code;
  ; a language that changes it runs by its equations.
  (operation-basis sequence "langdef/basis/Sequence.module" "Sequence" "value" "Bind")
  (operation-basis branch "langdef/basis/Branch.module" "Branch" "value" "If")
  (operation-basis sequence-many "langdef/basis/SequenceMany.module" "SequenceMany" "value" "LetStar")
  (operation-basis force "langdef/basis/Force.module" "Force" "value" "Eval")
  (operation-basis return-scope "langdef/basis/ReturnScope.module" "ReturnScope" "value" "Function")
  (operation-basis ordered-choice "langdef/basis/OrderedChoice.module" "OrderedChoice" "value" "Superpose")
  (operation-basis failure "langdef/basis/Failure.module" "Failure" "value" "Empty")
  (operation-basis handle "langdef/basis/Handle.module" "Handle" "eval" "Catch")
  (operation-basis return-value "langdef/basis/ReturnValue.module" "ReturnValue" "value" "Lit")
  (operation-basis construct "langdef/basis/Construct.module" "Construct" "value" "Data")
  (operation-basis invoke "langdef/basis/Invoke.module" "Invoke" "value" "Call")
  (operation-basis sequence-first "langdef/basis/SequenceFirst.module" "SequenceFirst" "value" "Prog1")
  (operation-basis sequence-last "langdef/basis/SequenceLast.module" "SequenceLast" "value" "Progn")
  (operation-basis collect "langdef/basis/Collect.module" "Collect" "value" "Collapse")
  (operation-basis match-branches "langdef/basis/MatchBranches.module" "MatchBranches" "value" "Case")
  (operation-basis dispatch "langdef/basis/Dispatch.module" "Dispatch" "value" "ReduceApp")
  (operation-basis first-success "langdef/basis/FirstSuccess.module" "FirstSuccess" "value" "Once")
  ; Dialect and arity variants expressed purely as differences of definitions.
  (operation-basis-variant branch "petta-2" "langdef/basis/Branch.module" "BranchOnly" "value" "IfOnly")
  (operation-basis-variant branch "he" "langdef/basis/Branch.module" "BranchHE" "value" "If")
  (operation-basis-variant sequence "he" "langdef/basis/Sequence.module" "SequenceHE" "value" "Bind")
  (operation-basis-variant sequence-many "he" "langdef/basis/SequenceMany.module" "SequenceManyHE" "value" "LetStar")
  (operation-basis-variant force "he" "langdef/basis/Force.module" "ForceHE" "value" "Eval")
  (operation-basis-variant handle "he" "langdef/basis/Handle.module" "HandleHE" "eval" "Catch")
  (operation-basis-variant match-branches "he" "langdef/basis/MatchBranches.module" "MatchBranchesHE" "value" "Case")
  (operation-basis-variant invoke "he" "langdef/basis/Invoke.module" "InvokeHE" "value" "Call")
  (operation-basis-variant invoke "held" "langdef/basis/Invoke.module" "InvokeHeld" "value" "CallHeld")
  (operation-basis-variant dispatch "held" "langdef/basis/Dispatch.module" "DispatchHeld" "value" "ReduceHeld")
  ; `scoped-commit` (`cut`) has no declarative module in an order-free bag language.
  (operation-non-language scoped-commit
    "cut is an order-dependent search-pruning directive that discards untried alternatives in a fixed backtracking tree; it is no part of any order-free bag language"))

(gslt determinate-fold-continuation
  (sort Control)
  (value bind)
  (value branch)
  (value evaluate)
  (value bind-sequence)
  (sort OperandRole)
  (operand-role evaluated)
  (operand-role pattern)
  (operand-role pattern-pairs)
  (control-operands bind pattern evaluated evaluated)
  (control-operands branch evaluated evaluated evaluated)
  (control-operands evaluate evaluated)
  (control-operands bind-sequence pattern-pairs evaluated)
  (state (fold-frame $items $index $accumulator bind-step))
  (state (fold-frame $items $index $accumulator evaluate-step))
  (state (fold-frame $items $index $accumulator evacuate-carry))
  (state (fold-frame $items $index $accumulator advance))
  (rule bind-current-step
    (= (step (fold-frame $items $index $accumulator bind-step))
       (fold-frame $items $index $accumulator evaluate-step)))
  (rule evaluate-current-step
    (= (step (fold-frame $items $index $accumulator evaluate-step))
       (fold-frame $items $index $next-accumulator evacuate-carry)))
  (rule evacuate-only-carry
    (= (step (fold-frame $items $index $next-accumulator evacuate-carry))
       (fold-frame $items $index $next-accumulator advance)))
  (rule advance-current-step
    (= (step (fold-frame $items $index $accumulator advance))
       (fold-frame $items (succ $index) $accumulator bind-step)))
  (law carry-is-the-moving-root
    (= (moving-roots (fold-frame $items $index $accumulator $phase))
       ($accumulator)))
  (law prepared-observation-equivalence
    (= (bag-observe (prepared-fold $fold))
       (bag-observe (ordinary-fold $fold))))
  (law pure-multi-result-may-replay
    (implies
      (= (effects $step) pure)
      (= (bag-observe (decline-after-probe $step))
         (bag-observe (ordinary-step $step)))))
  (law effectful-step-never-replays
    (implies
      (not (= (effects $step) pure))
      (= (fold-execution $step) ordinary-fold)))
  (law unused-item-preserves-demand
    (= (demand (prepared-fold $step) $item)
       (demand (ordinary-fold $step) $item)))
  (law pattern-operands-are-not-evaluation-contexts
    (= (effects (control-operand pattern $syntax)) pure))
  (law bind-sequence-is-nested-binds
    (= (bind-sequence (cons-atom ($pattern $value) $rest) $body)
       (bind $pattern $value (bind-sequence $rest $body))))
  (law empty-bind-sequence-is-its-body
    (= (bind-sequence () $body) $body))
  (law pattern-pairs-evaluate-only-their-values
    (= (effects (control-operand pattern-pairs
                  (cons-atom ($pattern $value) $rest)))
       (join (effects $value)
             (effects (control-operand pattern-pairs $rest)))))
  (law empty-pattern-pairs-are-pure
    (= (effects (control-operand pattern-pairs ())) pure)))

(gslt determinate-pure-call-continuation
  (sort CallMode)
  (value eager)
  (value call-by-need)
  (pattern-kind variable)
  (pattern-kind atom)
  (pattern-kind expression)
  (selection-judgment apart)
  (state (call-frame $head $arguments select-equation))
  (state (call-frame $head $arguments demand-argument))
  (state (call-frame $head $arguments execute-body))
  (state (call-frame $head $arguments return-value))
  (state (bind-frame $pattern $value $slots match-pattern))
  (state (bind-frame $pattern $value $slots execute-body))
  (rule eager-argument
    (implies
      (= (call-mode $composition) eager)
      (= (next-call-phase $call) demand-argument)))
  (rule demand-from-pattern
    (implies
      (= (call-mode $composition) call-by-need)
      (= (next-call-phase $call) select-equation)))
  (rule eager-constructor-congruence
    (implies
      (= (call-mode $composition) eager)
      (= (constructor-children $value)
         (map evaluate (constructor-children $value)))))
  (rule need-constructor-whnf
    (implies
      (= (call-mode $composition) call-by-need)
      (= (constructor-children $value)
         (map suspend (constructor-children $value)))))
  (rule unique-equation
    (implies
      (all-evidence revision-current ground-call
                    pure-head unique-match)
      (= (next-call-phase $call) execute-body)))
  (rule patterns-apart-in-what-they-show
    (implies
      (whnf-disjoint $left $right)
      (= (selection-judgment $left $right) apart)))
  (rule patterns-apart-below-a-shared-constructor
    (implies
      (all-evidence
        (= (constructor $left) (constructor $right))
        (= (selection-judgment (child $left $position) (child $right $position)) apart))
      (= (selection-judgment $left $right) apart)))
  (rule apart-patterns
    (implies
      (= (selection-judgment $left $right) apart)
      (= (same-match $left $right) False)))
  (rule unresolved-pattern-overlap
    (implies
      (not (= (selection-judgment $left $right) apart))
      (= (call-execution $call) canonical-evaluator)))
  (rule ambiguous-or-unsupported
    (implies
      (not (all-evidence revision-current ground-call
                         pure-head unique-match))
      (= (call-execution $call) canonical-evaluator)))
  (rule eager-zero-or-fault
    (implies
      (all-evidence (= (call-mode $composition) eager)
                    (zero-or-fault $evaluated-argument))
      (= (call-execution $call) canonical-evaluator)))
  (rule structural-bind
    (implies
      (= (pattern-match $pattern $value $slots)
         (matched $next-slots))
      (= (step (bind-frame $pattern $value $slots match-pattern))
         (bind-frame $pattern $value $next-slots execute-body))))
  (rule bind-mismatch-fails-closed
    (implies
      (= (pattern-match $pattern $value $slots) mismatch)
      (= (bind-execution $pattern $value $slots)
         canonical-evaluator)))
  (rule determinate-tail-reentry
    (implies
      (all-evidence revision-current pure-head unique-match tail-position)
      (= (step (call-frame $head $arguments execute-body))
         (tail-reenter $head $arguments))))
  (law repeated-bind-variable-is-coreferential
    (= (pattern-match (pair $x $x) (pair $left $right) $slots)
       (if (= $left $right)
           (matched (bind-slot $slots $x $left))
           mismatch)))
  (law visible-bind-variable-is-rigid
    (= (pattern-match (pair $outer $fresh) (pair $left $right)
                      (bind-slot $slots $outer $expected))
       (if (= $left $expected)
           (matched (bind-slot $slots $fresh $right))
           mismatch)))
  (law unused-argument-preserves-demand
    (= (demand (prepared-call call-by-need $call) $argument)
       (demand (ordinary-call $call) $argument)))
  (law need-update-path-compression
    (= (evacuate (update-cell $suspension (value $result)))
       (evacuate $result)))
  (law eager-congruence-preserves-inert-head
    (= (head (eager-congruence (constructor $head $children)))
       $head))
  (law closed-call-observation-equivalence
    (= (bag-observe (prepared-call $mode $call))
       (bag-observe (ordinary-call $call)))))

(gslt evaluator-root-frames
  ; The evaluator's C-stack root frames, as generated traversal programs.
  ; Each frame kind declares its fields with field kinds; the generator
  ; emits the evacuation arm per kind.  The collector core defines what a
  ; field kind MEANS (one visitor macro per field kind) and stays
  ; language-ignorant.  A declared field with an unknown field kind is a
  ; generation error; a generated arm with no core visitor macro is a
  ; compile error: completeness is inherited, never checked at runtime.
  (sort FrameKind)
  (root-field-kind strong-atom-slot)
  (root-field-kind strong-atom-span)
  (root-field-kind logical-bindings)
  (root-field-kind outcome-set)
  (root-field-kind variant-instance)
  ; An ephemeron map traces a value exactly when its key was reached by the
  ; strong-root traversal.  Conditional values may expose further keys, so
  ; the generated arm invokes a least-fixed-point visitor.
  (root-field-kind ephemeron-atom-map)
  (frame-kind lexical
    (field atom_io strong-atom-slot)
    (field env logical-bindings)
    (field etype_io strong-atom-slot))
  (frame-kind outcome_set
    (field outcomes outcome-set))
  ; A suspended evaluator consumer retains the values it derived before the
  ; nested call, the nested result bag, and any already-published parent bag.
  ; Consumers with no derived Atom pointers use an empty live-atoms span.
  (frame-kind outcome_continuation
    (field live_atoms strong-atom-span)
    (field child_outcomes outcome-set)
    (field parent_outcomes outcome-set))
  ; Binding evaluation may retry the same input without preserving logical
  ; substitutions when its first relational call produces no occurrence.
  ; The input is therefore live across that first call and must move with it.
  (frame-kind evaluation_retry
    (field input strong-atom-slot))
  ; Type discovery may recursively evaluate the subject.  Both sides of the
  ; judgment remain live until that discovery returns.
  (frame-kind type_cast_continuation
    (field subject strong-atom-slot)
    (field expected_type strong-atom-slot))
  ; A multi-result let retains the source bag and the caller prefix while one
  ; branch body runs.  Once enumeration begins, its fresh binder identities
  ; are shared witnesses across alternatives and cannot be regenerated.
  ; The prefix is read again when the child's outcomes are merged, so it is
  ; likewise an owned logical root rather than a transient argument.
  (frame-kind let_branch_continuation
    (field canonical strong-atom-slot)
    (field pattern strong-atom-slot)
    (field source strong-atom-slot)
    (field scoped_body strong-atom-slot)
    (field fresh strong-atom-span)
    (field prefix logical-bindings)
    (field source_outcomes outcome-set)
    (field parent_outcomes outcome-set))
  ; A multi-result case retains the source occurrence bag and the lexical
  ; environment while one selected branch runs.  The selected branch has a
  ; separately projected environment: both views must move, because the
  ; lexical view is reused for later source occurrences while the branch view
  ; governs the current continuation.
  (frame-kind case_branch_continuation
    (field live_atoms strong-atom-span)
    (field lexical_env logical-bindings)
    (field branch_env logical-bindings)
    (field source_outcomes outcome-set)
    (field parent_outcomes outcome-set))
  ; A certified static superposition walker retains only its unvisited
  ; occurrences.  Cursor-backed and effectful producers require richer
  ; frames and are deliberately not inhabitants of this root shape.
  (frame-kind static_branch_walk
    (field pending strong-atom-span))
  (frame-kind function_args
    (field orig_arg strong-atom-slot)
    (field arg_type strong-atom-slot)
    (field env logical-bindings)
    (field arg_os outcome-set)
    (field merged logical-bindings)
    (field active logical-bindings)
    (field child logical-bindings))
  (frame-kind function_args_machine
    (field op strong-atom-slot)
    (field orig_args strong-atom-span)
    (field arg_types strong-atom-span)
    (field prefix strong-atom-span)
    (field outcomes outcome-set))
  ; The typed dispatcher retains more than the argument machine itself while
  ; a head or argument is evaluated: overload and return-type arrays,
  ; accumulated errors, prior function results, and the caller's published
  ; outcomes.  This frame makes that complete continuation explicit before
  ; its lexical evaluator frame may be marked as precisely suspended.
  (frame-kind typed_application_continuation
    (field live_atoms strong-atom-span)
    (field overload_types strong-atom-span)
    (field return_contracts strong-atom-span)
    (field applicability_errors strong-atom-span)
    (field argument_types strong-atom-span)
    (field function_results outcome-set)
    (field heads outcome-set)
    (field parent_outcomes outcome-set))
  ; The synchronous structural observer remains a lawful fallback when the
  ; managed Prime stack cannot own its caller's result set.  Its recursive
  ; calls may cross collection points, so the source, partially rebuilt
  ; constructor, branch environment, and both result bags form one exact
  ; continuation rather than an opaque native-stack region.
  (frame-kind observation_normalization
    (field source strong-atom-slot)
    (field value strong-atom-slot)
    (field children strong-atom-span)
    (field env logical-bindings)
    (field child_outcomes outcome-set)
    (field parent_outcomes outcome-set))
  ; Tuple interpretation is an explicit Cartesian-product machine.  Its
  ; frames carry both logical substitutions and delayed variant witnesses;
  ; both are part of the continuation and must move with the arena.
  (frame-kind tuple_frame
    (field env logical-bindings)
    (field sub outcome-set)
    (field merged logical-bindings)
    (field active logical-bindings)
    (field prefix_variant variant-instance)
    (field active_variant variant-instance))
  (frame-kind tuple_machine
    (field continuation_atoms strong-atom-span)
    (field orig_elems strong-atom-span)
    (field prefix strong-atom-span)
    (field env logical-bindings)
    (field outcomes outcome-set)
    (field parent_outcomes outcome-set))
  (frame-kind prime_task
    (field atom strong-atom-slot)
    (field etype strong-atom-slot)
    (field dynamic_env logical-bindings)
    (field seed_env logical-bindings)
    (field target outcome-set))
  (frame-kind prime_frame
    (field atom strong-atom-slot)
    (field etype strong-atom-slot)
    (field strict_source strong-atom-slot)
    (field then_branch strong-atom-slot)
    (field else_branch strong-atom-slot)
    (field weight_subject strong-atom-slot)
    (field weight_algebra strong-atom-slot)
    (field weight_trace strong-atom-slot)
    (field ref strong-atom-slot)
    (field normalization_children strong-atom-span)
    (field env logical-bindings)
    (field child outcome-set)
    (field force_pending outcome-set)
    (field equation_roots strong-atom-span)
    (field equation_work outcome-set)
    (field equation_current outcome-set)
    (field equation_raw outcome-set)
    (field equation_residuals outcome-set)
    (field equation_publication outcome-set)
    (field equation_worlds outcome-set)
    (field target outcome-set))
  (frame-kind prime_driver
    (field root_target outcome-set))
  (frame-kind prepared_pure_machine
    (field values strong-atom-span)
    (field live_slots strong-atom-span)
    (field runtime_frames strong-atom-span)
    (field thunk_updates ephemeron-atom-map))
  (law continuation-environment-trimming
    (= (moving-roots
         (prepared-pure-frame $continuations $values $slots))
       (union $values
              (slots-live-in $continuations $slots))))
  ; The following results specify which roots this component must visit.
  ;   StoreReachability.omitted_root_loses_cell — omitting a class loses a
  ;     live cell (the mandatory negative fixture, via the skip-arm hook);
  ;   StoreCollectionAdvanced.local_reach_complete — evacuation from
  ;     complete typed roots is exact;
  ;   StoreReachability.evacuate_reach_iff — renaming preserves
  ;     reachability on the live graph.
  (law arms-are-load-bearing
    (implies (skip-arm $kind)
             (exists $program (not (exact $program))))))

(composition cetta-execution-contracts
  (components relational-may-effect streamed-solution-disposition
              observation-profile native-service-admission resource-lifetime
              determinate-equation-continuation
              total-expression-normalization
              value-allocation
              register-expression-execution
              prepared-pure-intrinsic-execution
              execution-control-plans
              determinate-fold-continuation
              determinate-pure-call-continuation
              evaluator-root-frames))

(interpretation cetta-native-execution (of cetta-execution-contracts)
  (query-default pure)
  ; The default is conservative.  These rows cover the fixed native heads
  ; which the retained worker/service boundary can classify independently of
  ; a user program.  Constructors and revision-pinned user equations use the
  ; category rules below rather than an ever-growing spelling list.
  (native-call-default unresolved unresolved-progress)
  (native-call-constructor local bounded 1)
  (native-call-user-equation local yielding)
  (native-call-head decons-atom local bounded 1)
  (native-call-head cons-atom local bounded 1)
  (native-call-head car-atom local bounded 1)
  (native-call-head cdr-atom local bounded 1)
  (native-call-head get-metatype local bounded 1)
  (native-call-head context-space local bounded 1)
  (native-call-head select coordinator yielding)
  (native-call-head readln! coordinator isolated)
  ; These handlers retain the existing Rho run and value-observation cursors.
  ; The prepared atomic shortcut must request their owned service instead.
  (native-call-head __cetta_lib_rhometta_run_canonical coordinator yielding)
  (native-call-head __cetta_lib_rhometta_values coordinator yielding)
  ; Pure results do not bound input traversal, lazy preparation or blocking.
  (native-call-head __cetta_lib_json_capabilities_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_parse_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_to_legacy_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_from_inspection_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_parse coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_project_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_stringify_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_stringify coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_members_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_get_all_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_get_first_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_get_last_v1 coordinator unresolved-progress)
  (native-call-head __cetta_lib_json_object_get coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_spawn coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_poll coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_wait coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_status coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_cancel coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_close coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_await coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_run coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_write coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_read coordinator unresolved-progress)
  (native-call-head __cetta_lib_proc_close_input coordinator unresolved-progress)
  (native-call-head exec:saturate coordinator unresolved-progress)
  (query-head match relational-query)
  (query-head get-atoms relational-query)
  (query-head mork:match relational-query)
  (query-head get-type relational-query)
  (query-head get-type-space relational-query)
  (query-head add-atom world-write)
  (query-head add-atom-nodup world-write)
  (query-head exec:saturate world-write)
  (query-head add-atoms world-write)
  (query-head add-reduct world-write)
  (query-head remove-atom world-write)
  (query-head mork:add-atom world-write)
  (query-head mork:add-atoms world-write)
  (query-head mork:remove-atom world-write)
  (query-head bind! world-write)
  (query-head new-space world-write)
  (query-head new-state world-write)
  (query-head change-state! world-write)
  (query-head println! world-write)
  (query-head readln! world-write)
  (query-head flush-output! world-write)
  (query-head trace! world-write)
  (query-head print-alternatives! world-write)
  (query-head import! world-write)
  (query-head include world-write)
  (query-head register-module! world-write)
  (query-head mod-space! world-write)
  (query-head git-import! world-write)
  (query-head git-module! world-write)
  (query-head print-mods! world-write)
  (query-head module-inventory! world-write)
  (query-head pragma! world-write)
  (query-head space-set-backend! world-write)
  (query-head space-set-match-backend! world-write)
  (query-head reset-runtime-stats! world-write)
  (query-head step! world-write)
  (query-head transaction world-write)
  (query-head get-state relational-query)
  (query-head space-push world-write)
  (query-head space-pop world-write)
  (query-head space-truncate world-write)
  (query-head space-get relational-query)
  (query-head space-len relational-query)
  (query-head space-peek relational-query)
  (query-head size relational-query)
  (query-head count-atoms relational-query)
  (query-head _minimal-space-contains-exact relational-query)
  (query-head _minimal-space-revision relational-query)
  (query-head runtime-stats! relational-query)
  (query-head __cetta_lib_system_exit_with_code world-write)
  (query-head __cetta_lib_system_write world-write)
  (query-head __cetta_lib_system_cwd relational-query)
  (query-head __cetta_lib_system_monotonic_ns relational-query)
  (query-head __cetta_lib_proc_spawn world-write)
  (query-head __cetta_lib_postings_prepare world-write)
  (query-head __cetta_lib_postings_own world-write)
  (query-head __cetta_lib_postings_counts relational-query)
  (query-head __cetta_lib_postings_sources_current relational-query)
  (query-head __cetta_lib_postings_inspect relational-query)
  (query-head __cetta_lib_postings_close world-write)
  (query-head tensor:from-values relational-query)
  (query-head tensor:from-json relational-query)
  (query-head __cetta_lib_list_group_sums relational-query)
  (query-head __cetta_lib_list_group_sums_blocks relational-query)
  (query-head __cetta_lib_list_factorize relational-query)
  (query-head tensor:from-coo relational-query)
  (query-head tensor:from-coordinates relational-query)
  (query-head tensor:inspect relational-query)
  (query-head tensor:entries relational-query)
  (query-head tensor:gather relational-query)
  (query-head tensor:gather-rows relational-query)
  (query-head tensor:where relational-query)
  (query-head tensor:merge relational-query)
  (query-head tensor:zip-map relational-query)
  (query-head __cetta_lib_tensor_try_zip_map relational-query)
  (query-head tensor:shape relational-query)
  (query-head tensor:dtype relational-query)
  (query-head tensor:layout relational-query)
  (query-head tensor:at relational-query)
  (query-head tensor:copy relational-query)
  (query-head tensor:convert relational-query)
  (query-head tensor:cast relational-query)
  (query-head tensor:promote relational-query)
  (query-head tensor:view relational-query)
  (query-head tensor:reshape relational-query)
  (query-head tensor:sum relational-query)
  (query-head tensor:matvec relational-query)
  (query-head tensor:top-k relational-query)
  (query-head tensor:encode relational-query)
  (query-head tensor:decode relational-query)
  (query-head tensor:builder world-write)
  (query-head tensor:put world-write)
  (query-head tensor:freeze world-write)
  (query-head tensor:freeze-log world-write)
  (query-head tensor:close world-write)
  (query-head tensor:all-finite relational-query)
  (query-head tensor:normalize relational-query)
  (query-head tensor:cosine-index world-write)
  (query-head tensor:cosine-scores relational-query)
  (query-head tensor:cosine-retrieve relational-query)
  (query-head tensor:index-source relational-query)
  (query-head tensor:screen-index relational-query)
  (query-head tensor:screen relational-query)
  (query-head tensor:screen-candidates relational-query)
  (query-head tensor:screen-info relational-query)
  (query-head tensor:rerank relational-query)
  (query-head __cetta_lib_proc_poll world-write)
  (query-head __cetta_lib_proc_wait world-write)
  (query-head __cetta_lib_proc_status relational-query)
  (query-head __cetta_lib_proc_cancel world-write)
  (query-head __cetta_lib_proc_close world-write)
  (query-head __cetta_lib_proc_abort_signal world-write)
  (query-head __cetta_lib_proc_await world-write)
  (query-head __cetta_lib_proc_run world-write)
  (query-head __cetta_lib_proc_write world-write)
  (query-head __cetta_lib_proc_read world-write)
  (query-head __cetta_lib_proc_close_input world-write)
  (query-head __cetta_lib_prolog_query world-write)
  (query-head __cetta_lib_fs_exists relational-query)
  (query-head __cetta_lib_fs_canonical_path relational-query)
  (query-head __cetta_lib_fs_try_canonical_path relational-query)
  (query-head __cetta_lib_fs_try_canonical_from_file relational-query)
  (query-head __cetta_lib_fs_try_canonical_under relational-query)
  (query-head __cetta_lib_fs_read_text relational-query)
  (query-head __cetta_lib_tensor_file_info relational-query)
  (query-head __cetta_lib_tensor_load relational-query)
  (query-head __cetta_lib_tensor_map relational-query)
  (query-head __cetta_lib_tensor_load_all relational-query)
  (query-head __cetta_lib_tensor_map_all relational-query)
  (query-head __cetta_lib_tensor_save_npy world-write)
  (query-head __cetta_lib_tensor_save_safetensors world-write)
  (query-head __cetta_lib_fs_write world-write)
  (query-head __cetta_lib_fs_rename world-write)
  (query-head __cetta_lib_fs_append_text world-write)
  (query-head __cetta_lib_fs_read_lines relational-query)
  (query-head __cetta_lib_fs_metadata relational-query)
  (query-head __cetta_lib_fs_walk_open world-write)
  (query-head __cetta_lib_fs_walk_current relational-query)
  (query-head __cetta_lib_fs_walk_step world-write)
  (query-head __cetta_lib_fs_walk_metadata relational-query)
  (query-head __cetta_lib_fs_open_directory world-write)
  (query-head __cetta_lib_fs_next_entry world-write)
  (query-head __cetta_lib_fs_open_read world-write)
  (query-head __cetta_lib_fs_read_chunk world-write)
  (query-head __cetta_lib_fs_seek world-write)
  (query-head __cetta_lib_fs_read_until world-write)
  (query-head __cetta_lib_fs_with_open_read world-write)
  (query-head __cetta_lib_fs_close world-write)
  (query-head __cetta_lib_fs_open_write world-write)
  (query-head __cetta_lib_fs_write_all world-write)
  (query-head __cetta_lib_fs_sync world-write)
  (query-head __cetta_lib_fs_lock world-write)
  (query-head __cetta_lib_fs_unlock world-write)
  (query-head __cetta_lib_fs_make_directories world-write)
  (query-head __cetta_lib_fs_resolve_path relational-query)
  (query-head __cetta_lib_tar world-write)
  (query-head __cetta_lib_fs_set_mode world-write)
  (query-head __cetta_lib_fs_remove world-write)
  (query-head __cetta_lib_fs_access relational-query)
  (query-head __cetta_lib_chroma_info relational-query)
  (query-head __cetta_lib_chroma_open world-write)
  (query-head __cetta_lib_chroma_request world-write)
  (query-head __cetta_lib_chroma_close world-write)
  (query-head __cetta_lib_io_submit world-write)
  (query-head __cetta_lib_io_poll world-write)
  (query-head __cetta_lib_io_http_read relational-query)
  (query-head __cetta_lib_io_cancel world-write)
  (query-head __cetta_lib_mork_space_new world-write)
  (query-head __cetta_lib_mork_space_include world-write)
  (query-head __cetta_lib_mork_space_open_act world-write)
  (query-head __cetta_lib_mork_space_dump_act world-write)
  (query-head __cetta_lib_mork_space_import_act world-write)
  (query-head __cetta_lib_mork_space_step world-write)
  (query-head __cetta_lib_mork_space_add_atoms world-write)
  (query-head __cetta_lib_mork_space_add_stream world-write)
  (query-head __cetta_lib_mork_space_add_atom world-write)
  (query-head __cetta_lib_mork_space_remove_atom world-write)
  (query-head __cetta_lib_mork_space_atoms relational-query)
  (query-head __cetta_lib_mork_space_size relational-query)
  (query-head __cetta_lib_mork_space_count_atoms relational-query)
  (query-head __cetta_lib_mork_space_match relational-query)
  (query-head __cetta_lib_mork_clone world-write)
  (query-head __cetta_lib_mork_join world-write)
  (query-head __cetta_lib_mork_meet world-write)
  (query-head __cetta_lib_mork_subtract world-write)
  (query-head __cetta_lib_mork_restrict world-write)
  (query-head __cetta_lib_mork_zipper_new world-write)
  (query-head __cetta_lib_mork_zipper_close world-write)
  (query-head __cetta_lib_mork_zipper_path_exists relational-query)
  (query-head __cetta_lib_mork_zipper_is_val relational-query)
  (query-head __cetta_lib_mork_zipper_child_count relational-query)
  (query-head __cetta_lib_mork_zipper_path_bytes relational-query)
  (query-head __cetta_lib_mork_zipper_child_bytes relational-query)
  (query-head __cetta_lib_mork_zipper_val_count relational-query)
  (query-head __cetta_lib_mork_zipper_depth relational-query)
  (query-head __cetta_lib_mork_zipper_reset world-write)
  (query-head __cetta_lib_mork_zipper_ascend world-write)
  (query-head __cetta_lib_mork_zipper_descend_byte world-write)
  (query-head __cetta_lib_mork_zipper_descend_index world-write)
  (query-head __cetta_lib_mork_zipper_descend_first world-write)
  (query-head __cetta_lib_mork_zipper_descend_last world-write)
  (query-head __cetta_lib_mork_zipper_descend_until world-write)
  (query-head __cetta_lib_mork_zipper_descend_until_max_bytes world-write)
  (query-head __cetta_lib_mork_zipper_ascend_until world-write)
  (query-head __cetta_lib_mork_zipper_ascend_until_branch world-write)
  (query-head __cetta_lib_mork_zipper_next_sibling_byte world-write)
  (query-head __cetta_lib_mork_zipper_prev_sibling_byte world-write)
  (query-head __cetta_lib_mork_zipper_next_step world-write)
  (query-head __cetta_lib_mork_zipper_next_val world-write)
  (query-head __cetta_lib_mork_zipper_fork world-write)
  (query-head __cetta_lib_mork_zipper_make_map world-write)
  (query-head __cetta_lib_mork_zipper_make_snapshot_map world-write)
  (query-head __cetta_lib_mork_product_zipper_new world-write)
  (query-head __cetta_lib_mork_product_zipper_close world-write)
  (query-head __cetta_lib_mork_product_zipper_path_exists relational-query)
  (query-head __cetta_lib_mork_product_zipper_is_val relational-query)
  (query-head __cetta_lib_mork_product_zipper_child_count relational-query)
  (query-head __cetta_lib_mork_product_zipper_path_bytes relational-query)
  (query-head __cetta_lib_mork_product_zipper_child_bytes relational-query)
  (query-head __cetta_lib_mork_product_zipper_val_count relational-query)
  (query-head __cetta_lib_mork_product_zipper_depth relational-query)
  (query-head __cetta_lib_mork_product_zipper_factor_count relational-query)
  (query-head __cetta_lib_mork_product_zipper_focus_factor relational-query)
  (query-head __cetta_lib_mork_product_zipper_path_indices relational-query)
  (query-head __cetta_lib_mork_product_zipper_reset world-write)
  (query-head __cetta_lib_mork_product_zipper_ascend world-write)
  (query-head __cetta_lib_mork_product_zipper_descend_byte world-write)
  (query-head __cetta_lib_mork_product_zipper_descend_index world-write)
  (query-head __cetta_lib_mork_product_zipper_descend_first world-write)
  (query-head __cetta_lib_mork_product_zipper_descend_last world-write)
  (query-head __cetta_lib_mork_product_zipper_descend_until world-write)
  (query-head __cetta_lib_mork_product_zipper_descend_until_max_bytes world-write)
  (query-head __cetta_lib_mork_product_zipper_ascend_until world-write)
  (query-head __cetta_lib_mork_product_zipper_ascend_until_branch world-write)
  (query-head __cetta_lib_mork_product_zipper_next_sibling_byte world-write)
  (query-head __cetta_lib_mork_product_zipper_prev_sibling_byte world-write)
  (query-head __cetta_lib_mork_product_zipper_next_step world-write)
  (query-head __cetta_lib_mork_product_zipper_next_val world-write)
  (query-head __cetta_lib_mork_overlay_zipper_new world-write)
  (query-head __cetta_lib_mork_overlay_zipper_close world-write)
  (query-head __cetta_lib_mork_overlay_zipper_path_exists relational-query)
  (query-head __cetta_lib_mork_overlay_zipper_is_val relational-query)
  (query-head __cetta_lib_mork_overlay_zipper_child_count relational-query)
  (query-head __cetta_lib_mork_overlay_zipper_path_bytes relational-query)
  (query-head __cetta_lib_mork_overlay_zipper_child_bytes relational-query)
  (query-head __cetta_lib_mork_overlay_zipper_depth relational-query)
  (query-head __cetta_lib_mork_overlay_zipper_reset world-write)
  (query-head __cetta_lib_mork_overlay_zipper_ascend world-write)
  (query-head __cetta_lib_mork_overlay_zipper_descend_byte world-write)
  (query-head __cetta_lib_mork_overlay_zipper_descend_index world-write)
  (query-head __cetta_lib_mork_overlay_zipper_descend_first world-write)
  (query-head __cetta_lib_mork_overlay_zipper_descend_last world-write)
  (query-head __cetta_lib_mork_overlay_zipper_descend_until world-write)
  (query-head __cetta_lib_mork_overlay_zipper_descend_until_max_bytes world-write)
  (query-head __cetta_lib_mork_overlay_zipper_ascend_until world-write)
  (query-head __cetta_lib_mork_overlay_zipper_ascend_until_branch world-write)
  (query-head __cetta_lib_mork_overlay_zipper_next_sibling_byte world-write)
  (query-head __cetta_lib_mork_overlay_zipper_prev_sibling_byte world-write)
  (query-head __cetta_lib_mork_overlay_zipper_next_step world-write)
  (query-head __cetta_lib_mm2_program_new world-write)
  (query-head __cetta_lib_mm2_program_clear world-write)
  (query-head __cetta_lib_mm2_program_add world-write)
  (query-head __cetta_lib_mm2_load_file world-write)
  (query-head __cetta_lib_mm2_program_size relational-query)
  (query-head __cetta_lib_mm2_program_atoms relational-query)
  (query-head __cetta_lib_mm2_context_new world-write)
  (query-head __cetta_lib_mm2_context_clear world-write)
  (query-head __cetta_lib_mm2_context_load_program world-write)
  (query-head __cetta_lib_mm2_context_add world-write)
  (query-head __cetta_lib_mm2_context_remove world-write)
  (query-head __cetta_lib_mm2_context_run world-write)
  (query-head __cetta_lib_mm2_context_step world-write)
  (query-head __cetta_lib_mm2_context_size relational-query)
  (query-head __cetta_lib_mm2_context_atoms relational-query)
  (query-fold join-effect)
  (user-head-analysis revision-keyed least-fixed-point)
  (user-head-uncertain relational-query world-write)
  (user-head-inert pure)
  (inert-expression-children evaluated)
  (opaque-expression-head quote)
  (opaque-expression-head :)
  (opaque-expression-head ->)
  (matched-operands he unify 4 0 1)
  (matched-operands he decons-atom 1 0)
  (matched-operands he cons-atom 2 0 1)
  (matched-operands he Error 2 0 1)
  (pattern-pair-operands all case 2 1)
  (pattern-pair-operands all switch 2 1)
  (pattern-pair-operands all switch-minimal 2 1)
  (pull-admission pure)
  (solution malformed transport-fault)
  (solution cyclic additive-zero)
  (solution valid contribute)
  (observation match-chain-progress default erase)
  (observation match-chain-progress diagnostic emit)
  (observation determinate-rule-use default erase)
  (observation determinate-rule-use diagnostic emit)
  (environment diagnostic CETTA_MATCH_CHAIN_TRACE)
  (environment diagnostic-interval CETTA_MATCH_CHAIN_TRACE_INTERVAL)
  (lifetime arena-reset invalidate)
  (lifetime arena-free invalidate)
  (prepared-equation-requires singleton-head flat-linear-lhs
                              range-restricted-rhs revision-current
                              call-policy-supported)
  (prepared-call-requires ground-call)
  (prepared-register-step-requires register-guard register-base register-tail)
  (prepared-register-recursion-requires register-recursive)
  (prepared-register-limit 16)
  (total-integer-head + 2)
  (total-integer-head - 2)
  (total-integer-head * 2)
  (grounded-allocation integer arena-owned-leaf)
  (grounded-allocation float arena-owned-leaf)
  (grounded-allocation big-integer arena-owned-leaf)
  (grounded-allocation rational arena-owned-leaf)
  (register-head + 2 exact-integer integer-add)
  (register-head - 2 exact-integer integer-subtract)
  (register-head * 2 exact-integer integer-multiply)
  (register-head == 2 boolean atom-equal)
  (register-head < 2 boolean integer-less)
  (register-head > 2 boolean integer-greater)
  (register-head <= 2 boolean integer-less-equal)
  (register-head >= 2 boolean integer-greater-equal)
  (register-head numeric-eq 2 boolean integer-equal)
  ; These heads have both an exact register interpretation and a general
  ; pure value interpretation. A register refusal may use the intrinsic on
  ; the already evaluated operands. Its result is not an exact-integer claim;
  ; errors and nonvalues still leave the enclosing speculative execution.
  (prepared-pure-intrinsic-head
    + 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    - 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    * 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    < 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    > 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    <= 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    >= 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    numeric-eq 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    / 2 strict-all grounded-dispatch)
  ; HE and PeTTa evaluate both operands of a connective.  Prime's
  ; connectives demand their second operand only when the first leaves the
  ; value open: False decides and, True decides or.
  (prepared-pure-intrinsic-head
    min 2 strict-all comparison-select (dialects petta))
  (prepared-pure-intrinsic-head
    max 2 strict-all comparison-select (dialects petta))
  (prepared-pure-intrinsic-head
    and 2 strict-all boolean-dispatch (dialects he petta))
  (prepared-pure-intrinsic-head
    and 2 short-circuit boolean-dispatch (dialects prime))
  (prepared-pure-intrinsic-head
    or 2 strict-all boolean-dispatch (dialects he petta))
  (prepared-pure-intrinsic-head
    or 2 short-circuit boolean-dispatch (dialects prime))
  (short-circuit-absorbing and 2 False)
  (short-circuit-absorbing or 2 True)
  (prepared-pure-intrinsic-head
    not 1 strict-all boolean-dispatch)
  (prepared-pure-intrinsic-head
    abs-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    pow-math 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    sqrt-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    log-math 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    trunc-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    ceil-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    floor-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    round-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    sin-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    asin-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    cos-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    acos-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    tan-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    atan-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    isnan-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    isinf-math 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_quot 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_rem 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_div 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_mod 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_floor_div 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_floor_mod 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_exp 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_ln 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_min 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_max 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_math_clamp 3 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    car-atom 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    cdr-atom 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    size-atom 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    index-atom 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    unique-atom 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    intersection-atom 2 strict-all grounded-dispatch (dialects petta))
  (prepared-pure-intrinsic-head
    remove-all-atom 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    sort-atom 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    sort-numbers-atom 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    retain-top-k-keyed-atom 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    unkey-atom 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    range-atom 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    range-atom 2 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_list_range 1 strict-all grounded-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_list_range 2 strict-all grounded-dispatch)
  ; A constructor returns completed sequence data. Its payload positions are
  ; held, not strict scalar operands; the strict-all prepared IR must decline
  ; repeat until it has an instruction with this operand discipline.
  (sequence-value-constructor-head range-atom (arities 1 2) 0)
  (sequence-value-constructor-head __cetta_lib_list_range (arities 1 2) 0)
  (sequence-value-constructor-head repeat-atom (arities 2) 2)
  (sequence-value-constructor-head __cetta_lib_list_repeat (arities 2) 2)
  (prepared-pure-intrinsic-head
    decons-atom 1 strict-all deconstruct-nonempty-expression)
  (prepared-pure-intrinsic-head
    cons-atom 2 strict-all construct-expression-cons)
  (prepared-pure-intrinsic-head
    union-atom 2 strict-all concatenate-expressions)
  ; JSON codecs and projections are pure value operations.  Naming each
  ; native head and arity is the positive admission certificate: importing a
  ; different extension does not make it eligible for prepared execution.
  (prepared-pure-intrinsic-head
    __cetta_lib_json_parse_v1 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_parse_v1 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_to_legacy_v1 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_from_inspection_v1 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_parse 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_parse 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_project_v1 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_stringify_v1 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_stringify_v1 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_stringify 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_stringify 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_members_v1 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_members_v1 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_get_all_v1 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_get_all_v1 3 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_get_first_v1 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_get_first_v1 3 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_get_last_v1 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_get_last_v1 3 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_json_object_get 2 strict-all library-value-dispatch)
  ; lib/str's table is entirely deterministic and effect-free.  The native
  ; selector remains an evaluated operand and the canonical dispatcher still
  ; validates the selector and arity; only atomic results are accepted from
  ; its expression-returning interface.  The value interface may return a
  ; structured completed value.
  (prepared-pure-intrinsic-head
    __cetta_lib_str 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_str 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_str 3 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_str 4 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_str_value 2 strict-all library-value-dispatch)
  ; An outcome event is an immutable capsule, so reading its channel or
  ; payload, and comparing two events, are functions of the operands.  A
  ; constructor seals a fresh capsule: equal compares channel and payload,
  ; never capsule identity, and an abandoned attempt's capsule is
  ; unreachable.  The dispatcher still refuses an undeclared session on
  ; every call.  Capture and invoke evaluate code and are not listed.
  (prepared-pure-intrinsic-head
    __cetta_lib_outcome_kind 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_outcome_payload 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_outcome_equal 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_outcome_value 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_outcome_raised 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_outcome_incomplete 1 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_outcome_rechannel 2 strict-all library-value-dispatch)
  (prepared-pure-intrinsic-head
    __cetta_lib_outcome_pack 1 strict-all library-value-dispatch)
  (owned-local Bindings bindings_init bindings_free))

(fixtures relational-admission
  (defined-wrapper generated-relational-wrapper)
  (wrapper root $relation)
  (wrapper let (let $answer $relation $answer))
  (wrapper superpose (superpose ($relation)))
  (wrapper if (if True $relation no-result))
  (wrapper pure (joined $name $key)))

(fixtures determinate-fold-semantics
  (definition
    (= (generated-fold-count $accumulator $item)
       (+ $accumulator 1)))
  ; A variable in value position is an atom and therefore pure by
  ; atom-effect.  Only a variable in operator position is uncertain.
  (definition
    (= (generated-fold-return-item $ignored $value) $value))
  (definition
    (= (generated-fold-box-number $value)
       (GeneratedFoldNumber (+ $value 1))))
  (definition
    (= (generated-fold-unbox-number (GeneratedFoldNumber $value))
       $value))
  (definition
    (= (generated-fold-dynamic-number $value)
       (let $boxed (generated-fold-box-number $value)
         (generated-fold-unbox-number $boxed))))
  (pure-fold-case pure-sum admitted 3
    (foldl-atom (1 2 3) 0 $accumulator $item
      (eval (+ $accumulator $item)))
    6)
  (pure-fold-case empty-input admitted 0
    (foldl-atom () 11 $accumulator $item
      (eval (+ $accumulator $item)))
    11)
  (pure-fold-case pure-variable-result admitted 2
    (foldl-atom (4 5) 0 $accumulator $item
      (eval (generated-fold-return-item $accumulator $item)))
    5)
  ; The constructor keeps arithmetic quoted until a pattern extracts it into
  ; eval position.  This pins the explicit dynamic-register continuation.
  (pure-fold-case demanded-register-value admitted 2
    (foldl-atom (1 2) 0 $accumulator $item
      (eval
        (+ $accumulator
           (generated-fold-dynamic-number $item))))
    5)
  ; Tagged arithmetic promotes to the generated GMP arm without changing the
  ; exact result.
  (pure-fold-case tagged-overflow-promotes admitted 1
    (foldl-atom (1) 9223372036854775807 $accumulator $item
      (eval (+ $accumulator $item)))
    9223372036854775808)
  ; Structural equality is an Atom program, not numeric equality.  Both
  ; outcomes keep the generated instruction honest.
  (pure-fold-case structural-equality-true admitted 1
    (foldl-atom (same) False $accumulator $item
      (eval (== $item same)))
    True)
  (pure-fold-case structural-equality-false admitted 1
    (foldl-atom (other) True $accumulator $item
      (eval (== $item same)))
    False)
  (fold-case nondeterministic-step fallback 0
    (collapse
      (foldl-atom (1 2) 0 $accumulator $item
        (superpose
          ((+ $accumulator $item)
           (+ $accumulator (* 10 $item))))))
    (3 21 12 30))
  (fold-case effectful-step fallback 0
    (foldl-atom (1 2 3) 0 $accumulator $item
      (let $ignored
        (add-atom &self (generated-fold-seen $item))
        (eval (+ $accumulator $item))))
    6)
  (observation-case effect-occurs-once
    (collapse
      (match &self (generated-fold-seen $item) $item))
    (1 2 3))
  (prime-fold-case unused-faulting-item admitted 1
    (foldl-atom (sentinel (== 1 "unused-fault")) 7
      $accumulator $item
      (eval (generated-fold-count $accumulator $item)))
    9)
  (petta-fold-case failed-step fallback 0
    (collapse
      (foldl-atom (a b) () $accumulator $item (empty)))
    ()))
