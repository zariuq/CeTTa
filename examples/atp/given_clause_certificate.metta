; Certificates of the given-clause prover's refutations
; (examples/atp/given_clause.metta), in the trace language of
; examples/atp/tptp_resolution/first_order_resolution_trace_v1.metta, for
; problems read from TPTP files by given_clause_tptp.metta.
;
; Only the prover's store is read: (step N RULE PARENTS) and (clause N C),
; back from the empty clause gc:run reports, which the store holds as
; (empty-clause N).  Each step of the proof is done again on fresh copies of
; its parents, the way the checker (tptp_resolution/trace_check.metta)
; recomputes it: the parameters the rule chose (the literals, the
; orientation, the position) are found by trying each, a try holds when its
; conclusion is the prover's clause up to renaming and the order of literals,
; and each parent's instance is read off its copy after the unification.  A
; derived clause is written in the order the checker computes it, and its
; variables are named in its own derived scope, X0, X1, ... in order of first
; occurrence; a variable of a parent's instance that the conclusion lacks is
; named U0, U1, ... in the same scope.  An input clause of the prover is the
; problem clause it is a variant of.  The search leaves the clauses and terms
; it finds in the prover's form; a writer then writes them as terms of the
; trace language (the writer section below).
;
;   (gcc:certify FILE LIBRARY POLICY FUEL)
;       (Certified PROBLEM CERTIFICATE), or (NoCertificate WHY).  The
;       certificate's inputs are the problem's clauses as written, so there is
;       no certificate when interpreting the problem's truth values or
;       constants changes its clause list, and the reason names which:
;         (TruthValuesChangeClause OCCURRENCE)  a literal of that clause is
;             $true or $false, or the negation of one: a true literal drops
;             the clause, a false one is dropped from it;
;         InterpretedConstantsChangeClauses  $distinct, or two distinct
;             objects or two integers of different value, whose disequations
;             the prover is given.
;       One interpreted constant, or several that are all the same, changes
;       nothing, and its problem is certified.  The other reasons are
;       (NoProblem ANSWER) for a file not read, (ProblemRefused WHY) for a
;       problem the prover cannot read (a rational or real number),
;       (InputNotReadClauseForClause OCCURRENCE) for a clause not read back
;       as written, (ProverRefused WHY), (NotRefuted VERDICT),
;       (InputNotInProblem NUMBERS), (StepNotRedone RULE PARENTS CLAUSE) and
;       (UnknownRule RULE PARENTS).
;   (gcc:certify-problem PROBLEM POLICY FUEL)  the same for a problem read.
;   (gcc:certify-by WRITER FILE LIBRARY POLICY FUEL), and
;   (gcc:certify-problem-by WRITER PROBLEM POLICY FUEL)  the same, the terms
;       written by WRITER: optimized (here), or derived, from the language
;       definition (given_clause_certificate_derived.metta).

!(import! &self ./given_clause_tptp.metta)

; ------------------------------------------------------------ the problem --
(= (gcc:certify $file $library $policy $fuel) (gcc:certify-by optimized $file $library $policy $fuel))
(= (gcc:certify-problem $problem $policy $fuel) (gcc:certify-problem-by optimized $problem $policy $fuel))
(= (gcc:certify-by $writer $file $library $policy $fuel)
   (case (gct:problem $file $library)
     (((fo-resolution:problem $source $clauses)
        (gcc:certify-problem-by $writer (fo-resolution:problem $source $clauses) $policy $fuel))
      ($other (NoCertificate (NoProblem $other))))))

; The prover is given the problem's clauses as written, and only when
; interpreting their truth values and constants leaves the clause list as it
; is: the truth values as given_clause_tptp reads them (gct:literal-truth),
; the constants as it interprets them (gct:interpreted).
(= (gcc:certify-problem-by $writer (fo-resolution:problem $source $clauses) $policy $fuel)
   (let $read (gct:clause-list $clauses)
     (let $interpreted (gct:interpreted $read)
       (if (gcc:refused? $interpreted)
           (let $why (gcc:why $interpreted) (NoCertificate (ProblemRefused $why)))
           (case (gcc:truth-changes $clauses)
             (((Changes $occurrence) (NoCertificate (TruthValuesChangeClause $occurrence)))
              (None
                (if (gcc:variants $interpreted $read)
                    (gcc:certify-as-written $writer $source $clauses $policy $fuel)
                    (NoCertificate InterpretedConstantsChangeClauses)))))))))
(= (gcc:certify-as-written $writer $source $clauses $policy $fuel)
   (let $inputs (gcc:inputs $writer $clauses)
     (if (gcc:failed? $inputs) $inputs
         (let $plain (gcc:input-forms $inputs)
           (case (gc:start-with $policy $plain)
             (((Refused $why) (NoCertificate (ProverRefused $why)))
              ($kb (case (gc:run $kb $fuel)
                     (((refuted ($empty)) (gcc:written $writer (gcc:certificate $kb $inputs $source $empty
                                             (fo-resolution:problem $source $clauses))))
                      ((refuted ($empty $more)) (gcc:written $writer (gcc:certificate $kb $inputs $source $empty
                                             (fo-resolution:problem $source $clauses))))
                      ($verdict (NoCertificate (NotRefuted $verdict))))))))))))
; The first clause with a literal that is $true or $false, or its negation.
(= (gcc:truth-changes (fo-resolution:clauses-nil)) None)
(= (gcc:truth-changes (fo-resolution:clauses-cons (fo-resolution:clause $occurrence $name $role $literals) $rest))
   (if (gcc:some-truth $literals) (Changes $occurrence) (gcc:truth-changes $rest)))
(= (gcc:some-truth (fo-resolution:literals-nil)) False)
(= (gcc:some-truth (fo-resolution:literals-cons $literal $rest))
   (if (== (gct:literal-truth $literal) open) (gcc:some-truth $rest) True))
(= (gcc:refused? $value)
   (if (== (get-metatype $value) Expression)
       (if (== $value ()) False (== (car-atom $value) Refused))
       False))
(= (gcc:why (Refused $why)) $why)
(= (gcc:failed? $value)
   (if (== (get-metatype $value) Expression)
       (if (== $value ()) False (== (car-atom $value) NoCertificate))
       False))

; Each input clause: (Input OCCURRENCE NAMED-FORM), its literals in the
; prover's form with each variable the ground (gcc:var IDENTITY).
(= (gcc:inputs $writer (fo-resolution:clauses-nil)) ())
(= (gcc:inputs $writer (fo-resolution:clauses-cons (fo-resolution:clause $occurrence $name $role $literals) $rest))
   (let $more (gcc:inputs $writer $rest)
     (if (gcc:failed? $more) $more
         (let $env (gcc:ground-env (gct:literal-variables $literals ()))
           (let $named (gct:literals $literals $env)
             (if (== (gcc:write-literals $writer $named) $literals)
                 (cons-atom (Input $occurrence $named) $more)
                 (NoCertificate (InputNotReadClauseForClause $occurrence))))))))
(= (gcc:ground-env $env)
   (if (== $env ()) ()
       (let ((Var $id $v) $rest) (decons-atom $env)
         (let $v (gcc:var $id) (let $more (gcc:ground-env $rest) (cons-atom (Var $id $v) $more))))))
(= (gcc:input-forms $inputs)
   (if (== $inputs ()) ()
       (let ((Input $occurrence $named) $rest) (decons-atom $inputs)
         (let $open (gcc:opened $named) (let $more (gcc:input-forms $rest) (cons-atom $open $more))))))

; A named form opened: each (gcc:var ID) a fresh MeTTa variable, with the list
; (ID VARIABLE) of them, as (Opened FORM ENV).
(= (gcc:open $term $env)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) (Opened () $env)
           (if (== (car-atom $term) gcc:var)
               (gcc:open-marked $term $env)
               (gcc:open-all $term $env)))
       (Opened $term $env)))
(= (gcc:open-marked (gcc:var $id) $env) (gcc:open-var $id $env))
(= (gcc:open-var $id $env)
   (case (gcc:lookup $id $env)
     (((Found $v) (Opened $v $env))
      (Missing (let $entry (gcc:fresh $id)
                 (let ($k $v) $entry (let $env2 (cons-atom $entry $env) (Opened $v $env2))))))))
(= (gcc:fresh $id) ($id $fresh))
(= (gcc:open-all $terms $env)
   (if (== $terms ()) (Opened () $env)
       (let ($first $rest) (decons-atom $terms)
         (let (Opened $a $env1) (gcc:open $first $env)
           (let (Opened $b $env2) (gcc:open-all $rest $env1)
             (let $c (cons-atom $a $b) (Opened $c $env2)))))))
(= (gcc:lookup $key $env)
   (if (== $env ()) Missing
       (let (($k $v) $rest) (decons-atom $env)
         (if (== $k $key) (Found $v) (gcc:lookup $key $rest)))))
(= (gcc:opened $named) (let (Opened $form $env) (gcc:open $named ()) $form))

; ------------------------------------------------------------- the proof --
(= (gcc:certificate $kb $inputs $source $empty $problem)
   (let $numbers (gcc:sorted (gcc:ancestors $kb ($empty) ()))
     (let $space (new-space)
       (let $u (gcc:place-inputs $kb $space $inputs)
         (case (gcc:placed $space $kb $numbers)
           (((Steps $steps)
              (let $last (match $space (index $empty $id) $id)
                (Certified $problem (fo-proof:certificate $source (gcc:steps-list $steps) $last))))
            ($why $why)))))))
; Every input clause of the proof is a clause of the problem.
(= (gcc:placed $space $kb $numbers)
   (let $missing (collapse (let $n (gcc:choose $numbers)
                             (match $kb (step $n input ())
                               (if (== (collapse (match $space (index $n $id) $id)) ()) $n (empty)))))
     (if (== $missing ()) (gcc:steps $kb $space $numbers 0 ())
         (NoCertificate (InputNotInProblem $missing)))))
(= (gcc:ancestors $kb $todo $seen)
   (if (== $todo ()) $seen
       (let ($n $rest) (decons-atom $todo)
         (if (gcc:member $n $seen) (gcc:ancestors $kb $rest $seen)
             (let $parents (match $kb (step $n $rule $ps) $ps)
               (let $todo2 (gcc:concat $parents $rest)
                 (gcc:ancestors $kb $todo2 (cons-atom $n $seen))))))))
(= (gcc:member $x $xs)
   (if (== $xs ()) False (let ($y $ys) (decons-atom $xs) (if (== $x $y) True (gcc:member $x $ys)))))
(= (gcc:concat $xs $ys)
   (if (== $xs ()) $ys (let ($x $rest) (decons-atom $xs) (let $zs (gcc:concat $rest $ys) (cons-atom $x $zs)))))
(= (gcc:sorted $xs)
   (if (== $xs ()) ()
       (let $m (gcc:minimum $xs) (let $rest (gcc:remove $m $xs) (let $tail (gcc:sorted $rest) (cons-atom $m $tail))))))
(= (gcc:minimum $xs)
   (let ($x $rest) (decons-atom $xs) (if (== $rest ()) $x (let $m (gcc:minimum $rest) (if (< $m $x) $m $x)))))
(= (gcc:remove $x $xs)
   (let ($y $ys) (decons-atom $xs) (if (== $x $y) $ys (let $zs (gcc:remove $x $ys) (cons-atom $y $zs)))))

; An input clause of the prover is the problem clause it is a variant of.
(= (gcc:place-inputs $kb $space $inputs)
   (let $ns (collapse (match $kb (step $n input ()) $n))
     (gcc:place-each $kb $space $ns $inputs)))
(= (gcc:place-each $kb $space $ns $inputs)
   (if (== $ns ()) done
       (let ($n $rest) (decons-atom $ns)
         (let $clause (match $kb (clause $n $c) $c)
           (let $u (gcc:place-one $space $n $clause $inputs) (gcc:place-each $kb $space $rest $inputs))))))
(= (gcc:place-one $space $n $clause $inputs)
   (if (== $inputs ()) (add-atom $space (unplaced $n))
       (let ((Input $occurrence $named) $rest) (decons-atom $inputs)
         (if (gcc:same-clause (gcc:opened $named) $clause)
             (let $u (add-atom $space (named $n $named))
               (add-atom $space (index $n (fo-proof:input-clause $occurrence))))
             (gcc:place-one $space $n $clause $rest)))))

; Each derived clause of the proof, in order: (Steps STEPS-REVERSED).
(= (gcc:steps $kb $space $numbers $k $done)
   (if (== $numbers ()) (Steps $done)
       (let ($n $rest) (decons-atom $numbers)
         (if (== (collapse (match $space (index $n $id) $id)) ())
             (let ($rule $parents) (match $kb (step $n $rule $ps) ($rule $ps))
               (let $clause (match $kb (clause $n $c) $c)
                 (case (gcc:redo $space $rule $parents $clause $k)
                   (((Redone $step $named)
                      (let $u1 (add-atom $space (named $n $named))
                        (let $u2 (add-atom $space (index $n (fo-proof:derived-clause $k)))
                          (gcc:steps $kb $space $rest (+ $k 1) (cons-atom $step $done)))))
                    ($why $why)))))
             (gcc:steps $kb $space $rest $k $done)))))
(= (gcc:steps-list $reversed)
   (gcc:steps-onto $reversed (fo-proof:steps-nil)))
(= (gcc:steps-onto $reversed $list)
   (if (== $reversed ()) $list
       (let ($s $rest) (decons-atom $reversed) (gcc:steps-onto $rest (fo-proof:steps-cons $s $list)))))

; ------------------------------------------------------- a step again --
; Fresh copies of the parents, the rule's parameters tried, the first whose
; conclusion is the prover's clause (a variant) taken.
(= (gcc:parent-copy $space $p)
   (let $named (match $space (named $p $stored) $stored)
     (let $id (match $space (index $p $i) $i)
       (let (Opened $form $env) (gcc:open $named ()) (Copy $id $form $env)))))
(= (gcc:redo $space $rule $parents $clause $k)
   (if (gcc:member $rule (resolution superposition factoring equality-resolution equality-factoring))
       (let $found (collapse (gcc:try $space $rule $parents $clause $k))
         (if (== $found ()) (NoCertificate (StepNotRedone $rule $parents $clause))
             (car-atom $found)))
       (NoCertificate (UnknownRule $rule $parents))))
(= (gcc:try $space resolution ($a $b) $clause $k)
   (let (Copy $ia $fa $ea) (gcc:parent-copy $space $a)
     (let (Copy $ib $fb $eb) (gcc:parent-copy $space $b)
       (let $i (gcc:choose (gcc:indices $fa))
         (let $j (gcc:choose (gcc:indices $fb))
           (let (($sa $atom) ($sb $atom2)) ((gcc:nth $i $fa) (gcc:nth $j $fb))
             (if (gcc:opposite $sa $sb)
                 (let $atom $atom2
                   (gcc:conclude $clause $k (gcc:concat (gcc:drop $i $fa) (gcc:drop $j $fb))
                     (Resolution $ia $i $ea $ib $j $eb)))
                 (empty))))))))
(= (gcc:try $space factoring ($a) $clause $k)
   (let (Copy $ia $fa $ea) (gcc:parent-copy $space $a)
     (let $i (gcc:choose (gcc:indices $fa))
       (let $j (gcc:choose (gcc:indices $fa))
         (if (== $i $j) (empty)
             (let $l (gcc:nth $i $fa)
               (let $m (gcc:nth $j $fa)
                 (let $l $m
                   (let $rest (gcc:drop-two $i $j $fa)
                     (gcc:conclude $clause $k (cons-atom $l $rest) (Factoring $ia $i $ea $j)))))))))))
(= (gcc:try $space equality-resolution ($a) $clause $k)
   (let (Copy $ia $fa $ea) (gcc:parent-copy $space $a)
     (let $i (gcc:choose (gcc:indices $fa))
       (let (neg (eq $s $t)) (gcc:nth $i $fa)
         (let $s $t
           (gcc:conclude $clause $k (gcc:drop $i $fa) (EqualityResolution $ia $i $ea)))))))
(= (gcc:try $space equality-factoring ($a) $clause $k)
   (let (Copy $ia $fa $ea) (gcc:parent-copy $space $a)
     (let $i (gcc:choose (gcc:indices $fa))
       (let $j (gcc:choose (gcc:indices $fa))
         (if (== $i $j) (empty)
             (let (pos (eq $x1 $y1)) (gcc:nth $i $fa)
               (let (pos (eq $x2 $y2)) (gcc:nth $j $fa)
                 (let $o1 (superpose (left right))
                   (let $o2 (superpose (left right))
                     (let ($s $t) (gcc:oriented $o1 $x1 $y1)
                       (let ($s2 $u) (gcc:oriented $o2 $x2 $y2)
                         (let $s $s2
                           (let $rest (gcc:drop-two $i $j $fa)
                             (let $tail (cons-atom (pos (eq $s $u)) $rest)
                               (gcc:conclude $clause $k (cons-atom (neg (eq $t $u)) $tail)
                                 (EqualityFactoring $ia $i $ea $o1 $j $o2))))))))))))))))
(= (gcc:try $space superposition ($a $b) $clause $k)
   (let (Copy $ia $fa $ea) (gcc:parent-copy $space $a)
     (let (Copy $ib $fb $eb) (gcc:parent-copy $space $b)
       (let $i (gcc:choose (gcc:indices $fa))
         (let (pos (eq $x $y)) (gcc:nth $i $fa)
           (let $o (superpose (left right))
             (let ($l $r) (gcc:oriented $o $x $y)
               (let $j (gcc:choose (gcc:indices $fb))
                 (let $target (gcc:nth $j $fb)
                   (let (Place $position $sub) (gcc:choose (gcc:places $target))
                     (let $sub $l
                       (let $rewritten (gcc:replace $target $position $r)
                         (let $rest (gcc:concat (gcc:drop $i $fa) (gcc:drop $j $fb))
                           (gcc:conclude $clause $k (cons-atom $rewritten $rest)
                             (Superposition $ia $i $ea $o $ib $j $eb $position)))))))))))))))
; Two terms equal up to renaming their variables (=alpha takes its
; arguments unevaluated in the he lanes: they are evaluated here first).
(= (gcc:variants $a $b) (=alpha $a $b))
; A clause as written is the clause KEPT by the prover when the prover's own
; form of it (gc:clause) has the same literals, up to renaming and order.
(= (gcc:same-clause $written $kept)
   (let $mine (gc:clause $written)
     (if (gcc:variants $mine $kept) True
         (if (== (size-atom $mine) (size-atom $kept))
             (let $hits (collapse (let $p (gcc:permutation $mine) (if (gcc:variants $p $kept) hit (empty))))
               (if (== $hits ()) False True))
             False))))
(= (gcc:permutation $xs)
   (if (== $xs ()) ()
       (let (Pick $x $rest) (gcc:pick $xs) (let $p (gcc:permutation $rest) (cons-atom $x $p)))))
(= (gcc:pick $xs) (let ($x $rest) (decons-atom $xs) (Pick $x $rest)))
(= (gcc:pick $xs)
   (let ($y $ys) (decons-atom $xs)
     (if (== $ys ()) (empty)
         (let (Pick $x $rest) (gcc:pick $ys) (let $kept (cons-atom $y $rest) (Pick $x $kept))))))

; One element of a list, as alternatives.
(= (gcc:choose $list) (superpose $list))
(= (gcc:oriented left $x $y) ($x $y))
(= (gcc:oriented right $x $y) ($y $x))
(= (gcc:opposite pos neg) True)
(= (gcc:opposite neg pos) True)
(= (gcc:opposite pos pos) False)
(= (gcc:opposite neg neg) False)

; The conclusion must be the prover's clause; then it and the parents'
; instances are named, the conclusion's variables in its own scope first.
(= (gcc:conclude $clause $k $recomputed $parameters)
   (if (gcc:same-clause $recomputed $clause)
       (let (Named $named $names) (gcc:name $recomputed (fo-proof:derived-scope $k) "X" ())
         (let $step (gcc:step-of $parameters $k $named $names) (Redone $step $named)))
       (empty)))

; Names: each variable met for the first time is (gcc:var (variable-id SCOPE
; (variable-name PREFIX++i))); NAMES is the list (VARIABLE NAMED).
(= (gcc:name $term $scope $prefix $names)
   (if (== (get-metatype $term) Variable)
       (case (gcc:lookup-var $term $names)
         (((Found $v) (Named $v $names))
          (Missing
            (let $count (size-atom $names)
              (let $text (str:concat $prefix (str:number->string $count))
                (let $v (gcc:var (fo-resolution:variable-id $scope (fo-resolution:variable-name $text)))
                  (let $names2 (gcc:concat $names (($term $v))) (Named $v $names2))))))))
       (if (== (get-metatype $term) Expression)
           (if (== $term ()) (Named () $names)
               (let ($first $rest) (decons-atom $term)
                 (let (Named $a $n1) (gcc:name $first $scope $prefix $names)
                   (let (Named $b $n2) (gcc:name $rest $scope $prefix $n1)
                     (let $c (cons-atom $a $b) (Named $c $n2))))))
           (Named $term $names))))
(= (gcc:lookup-var $v $names)
   (if (== $names ()) Missing
       (let (($k $n) $rest) (decons-atom $names) (if (== $k $v) (Found $n) (gcc:lookup-var $v $rest)))))

; A parent's instance: one binding for each of its variables, its term named
; with the conclusion's names (any other variable in the scope, as U).
(= (gcc:substitution $env $k $names)
   (if (== $env ()) (Sub (fo-proof:bindings-nil) $names)
       (let (($id $v) $rest) (decons-atom $env)
         (let (Named $t $n1) (gcc:name $v (fo-proof:derived-scope $k) "U" $names)
           (let (Sub $bindings $n2) (gcc:substitution $rest $k $n1)
             (Sub (fo-proof:bindings-cons (fo-proof:binding $id (gcc:named-term $t)) $bindings) $n2))))))
(= (gcc:parent $id $index $env $k $names)
   (let (Sub $bindings $n2) (gcc:substitution $env $k $names)
     (Parent (fo-proof:parent $id $index (fo-proof:substitution $bindings)) $n2)))
(= (gcc:step-of (Resolution $ia $i $ea $ib $j $eb) $k $named $names)
   (let (Parent $left $n1) (gcc:parent $ia $i $ea $k $names)
     (let (Parent $right $n2) (gcc:parent $ib $j $eb $k $n1)
       (fo-proof:step (fo-proof:derived-clause $k) $left $right (gcc:named-literals $named)))))
(= (gcc:step-of (Factoring $ia $i $ea $j) $k $named $names)
   (let (Parent $p $n1) (gcc:parent $ia $i $ea $k $names)
     (fo-proof:factoring (fo-proof:derived-clause $k) $p $j (gcc:named-literals $named))))
(= (gcc:step-of (EqualityResolution $ia $i $ea) $k $named $names)
   (let (Parent $p $n1) (gcc:parent $ia $i $ea $k $names)
     (fo-proof:equality-resolution (fo-proof:derived-clause $k) $p (gcc:named-literals $named))))
(= (gcc:step-of (EqualityFactoring $ia $i $ea $o1 $j $o2) $k $named $names)
   (let (Parent $p $n1) (gcc:parent $ia $i $ea $k $names)
     (fo-proof:equality-factoring (fo-proof:derived-clause $k) $p (gcc:orientation $o1) $j
       (gcc:orientation $o2) (gcc:named-literals $named))))
(= (gcc:step-of (Superposition $ia $i $ea $o $ib $j $eb $position) $k $named $names)
   (let (Parent $from $n1) (gcc:parent $ia $i $ea $k $names)
     (let (Parent $into $n2) (gcc:parent $ib $j $eb $k $n1)
       (fo-proof:superposition (fo-proof:derived-clause $k) $from (gcc:orientation $o) $into
         (gcc:position-written $position) (gcc:named-literals $named)))))
(= (gcc:orientation left) (fo-proof:left-to-right))
(= (gcc:orientation right) (fo-proof:right-to-left))
(= (gcc:position-written $p)
   (if (== $p ()) (fo-proof:position-nil)
       (let ($i $rest) (decons-atom $p) (fo-proof:position-cons $i (gcc:position-written $rest)))))

; ---------------------------------------------------- literal positions --
(= (gcc:indices $xs) (gcc:indices-from 0 $xs))
(= (gcc:indices-from $i $xs)
   (if (== $xs ()) () (let ($x $rest) (decons-atom $xs) (let $more (gcc:indices-from (+ $i 1) $rest) (cons-atom $i $more)))))
(= (gcc:nth $i $xs) (let ($x $rest) (decons-atom $xs) (if (== $i 0) $x (gcc:nth (- $i 1) $rest))))
(= (gcc:drop $i $xs) (let ($x $rest) (decons-atom $xs) (if (== $i 0) $rest (let $more (gcc:drop (- $i 1) $rest) (cons-atom $x $more)))))
(= (gcc:drop-two $i $j $xs) (if (< $i $j) (gcc:drop $i (gcc:drop $j $xs)) (gcc:drop $j (gcc:drop $i $xs))))
; The places of a literal: (Place POSITION SUBTERM) for each subterm of its
; atom's arguments that is not a variable; a position starts at an argument.
(= (gcc:arguments $atom)
   (if (== (get-metatype $atom) Expression) (cdr-atom $atom) ()))
(= (gcc:places ($sign $atom)) (gcc:places-in (gcc:arguments $atom) () 0))
(= (gcc:places-in $terms $prefix $i)
   (if (== $terms ()) ()
       (let ($t $rest) (decons-atom $terms)
         (let $here (gcc:append-index $prefix $i)
           (gcc:concat (gcc:places-of $t $here) (gcc:places-in $rest $prefix (+ $i 1)))))))
(= (gcc:places-of $t $position)
   (if (== (get-metatype $t) Variable) ()
       (let $inner (if (gcc:application? $t) (gcc:places-in (cdr-atom $t) $position 0) ())
         (cons-atom (Place $position $t) $inner))))
(= (gcc:application? $t)
   (if (== (get-metatype $t) Expression)
       (if (== $t ()) False (if (== (car-atom $t) tptp-number) False (if (== (car-atom $t) tptp-distinct) False True)))
       False))
(= (gcc:append-index $prefix $i) (gcc:concat $prefix ($i)))
(= (gcc:replace ($sign $atom) $position $r)
   (let ($i $rest) (decons-atom $position)
     (let ($head $args) (decons-atom $atom)
       (let $args2 (gcc:replace-arg $args $i $rest $r)
         (let $atom2 (cons-atom $head $args2) ($sign $atom2))))))
(= (gcc:replace-arg $args $i $rest $r)
   (let ($a $more) (decons-atom $args)
     (if (== $i 0)
         (let $a2 (gcc:replace-term $a $rest $r) (cons-atom $a2 $more))
         (let $more2 (gcc:replace-arg $more (- $i 1) $rest $r) (cons-atom $a $more2)))))
(= (gcc:replace-term $t $position $r)
   (if (== $position ()) $r
       (let ($i $rest) (decons-atom $position)
         (let ($head $args) (decons-atom $t)
           (let $args2 (gcc:replace-arg $args $i $rest $r) (cons-atom $head $args2))))))

; ------------------------------------------------------------ the writer --
; The search leaves each conclusion as (gcc:named-literals NAMED) and each
; binding's term as (gcc:named-term NAMED); WRITER writes them as terms of the
; trace language.  The writer optimized is the one below, one equation per
; constructor; the writer derived (given_clause_certificate_derived.metta)
; is the inverse of the fold the language definition gives.
(= (gcc:written $writer $result)
   (case $result
     (((Certified $problem $certificate)
        (let $written (gcc:write-all $writer $certificate) (Certified $problem $written)))
      ($why $why))))
(= (gcc:write-all $writer $x)
   (if (== (get-metatype $x) Expression)
       (if (== $x ()) ()
           (let ($head $rest) (decons-atom $x)
             (if (== $head gcc:named-literals) (gcc:write-literals $writer (car-atom $rest))
                 (if (== $head gcc:named-term) (gcc:write-term $writer (car-atom $rest))
                     (let $a (gcc:write-all $writer $head)
                       (let $b (gcc:write-all $writer $rest) (cons-atom $a $b)))))))
       $x))
(= (gcc:write-literals optimized $named) (gcc:literals-written $named))
(= (gcc:write-term optimized $term) (gcc:term-written $term))

; ------------------------------------------ the prover's form, as written --
(= (gcc:literals-written $literals)
   (if (== $literals ()) (fo-resolution:literals-nil)
       (let ($l $rest) (decons-atom $literals)
         (fo-resolution:literals-cons (gcc:literal-written $l) (gcc:literals-written $rest)))))
(= (gcc:literal-written (pos $atom)) (fo-resolution:literal-positive (gcc:atom-written $atom)))
(= (gcc:literal-written (neg $atom)) (fo-resolution:literal-negative (gcc:atom-written $atom)))
(= (gcc:atom-written $atom)
   (if (== (get-metatype $atom) Expression)
       (let ($head $args) (decons-atom $atom)
         (if (== $head eq)
             (let ($l $r) $args (fo-resolution:atom-equality (gcc:term-written $l) (gcc:term-written $r)))
             (fo-resolution:atom-predicate (gcc:symbol-written $head) (gcc:terms-written $args))))
       (fo-resolution:atom-predicate (gcc:symbol-written $atom) (fo-resolution:terms-nil))))
(= (gcc:terms-written $terms)
   (if (== $terms ()) (fo-resolution:terms-nil)
       (let ($t $rest) (decons-atom $terms)
         (fo-resolution:terms-cons (gcc:term-written $t) (gcc:terms-written $rest)))))
(= (gcc:term-written $t)
   (if (== (get-metatype $t) Expression)
       (let ($head $args) (decons-atom $t)
         (if (== $head gcc:var) (fo-resolution:term-variable (car-atom $args))
             (if (== $head tptp-number) (fo-resolution:term-number (fo-resolution:number-integer) (car-atom $args))
                 (if (== $head tptp-distinct) (fo-resolution:term-distinct (car-atom $args))
                     (fo-resolution:term-function (gcc:symbol-written $head) (gcc:terms-written $args))))))
       (fo-resolution:term-function (gcc:symbol-written $t) (fo-resolution:terms-nil))))
; A name is a symbol with a kind's prefix; any other atom is no name.
(= (gcc:symbol-written $s)
   (if (== (get-metatype $s) Symbol)
       (gcc:symbol-of (str:symbol->string $s)
         (("tptp-lower:" (fo-resolution:symbol-lower)) ("tptp-quoted:" (fo-resolution:symbol-quoted))
          ("tptp-defined:" (fo-resolution:symbol-defined)) ("tptp-system:" (fo-resolution:symbol-system))
          ("tptp-skolem:" (fo-resolution:symbol-skolem)) ("tptp-definition:" (fo-resolution:symbol-definition))))
       (NotWritten "SymbolName" $s)))
(= (gcc:symbol-of $spelling $kinds)
   (if (== $kinds ()) (NotWritten "SymbolName" $spelling)
       (let (($prefix $kind) $rest) (decons-atom $kinds)
         (if (str:starts-with $spelling $prefix)
             (let $text (str:codepoint-slice $spelling (str:codepoint-count $prefix) (str:codepoint-count $spelling))
               (fo-resolution:symbol-name $kind $text))
             (gcc:symbol-of $spelling $rest)))))
