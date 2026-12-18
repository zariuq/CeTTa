; TPTP problems for the given-clause prover of given_clause.metta.
;
; lib_tptp reads a TPTP file, follows its includes and clausifies its fof
; formulas: a conjecture is negated, then each formula is normalized,
; prenexed, Skolemized and its subformulas named.  Its result is the checked
; resolution input.  This file turns each clause of that input into the
; prover's form: literals (pos ATOM) and (neg ATOM), MeTTa variables, and
; (eq S T) for an equation.
;
; A TPTP name becomes the MeTTa symbol spelled by a prefix that says its kind
; and then the name's exact text, made by str:string->symbol: it never goes
; through a reader and is never evaluated, so distinct names give distinct
; symbols, whatever characters they hold.  The prefixes (tptp-lower:,
; tptp-quoted:, tptp-defined:, tptp-system:, tptp-skolem:, tptp-definition:)
; and the heads tptp-number and tptp-distinct are reserved for this data: no
; function of the program may be named in them (tests/atp/tptp_names.metta
; checks the names of its problems against the loaded program), so the prover
; finds no equation for a name and a clause stays data.  A number or a distinct object is the
; head over its text.  $true and $false mean what they mean in TPTP: a clause
; with a true literal ($true, ~$false) is left out of the problem, and a false
; literal ($false, ~$true) is left out of its clause.
;
; TPTP interprets distinct objects and numbers: two of them with different
; values are unequal.  For the ones a problem holds, the pairwise disequations
; are added as unit clauses.  A distinct object is its text; an integer is its
; value, written canonically (+1 and 1 are one number); a rational or real
; number is refused, (Refused (UninterpretedNumber KIND TEXT)), since equality
; by value (1/2 = 2/4) is arithmetic this reader does not do.  $distinct(T...)
; says its arguments are pairwise unequal: a positive literal splits its clause
; into one clause per pair, with Ti != Tj in its place; a negative one becomes
; the equations Ti = Tj of every pair.
;
;   (gct:clauses FILE)               the problem's clauses in the prover's form
;   (gct:clauses-in FILE ROOT)       the same, with ROOT the TPTP directory for includes
;   (gct:prove FILE STRATEGY FUEL)   (refuted STEPS), saturated or out-of-fuel
;   (gct:problem-clauses TERM)       the clauses of a resolution input term, or
;                                    (Refused WHY) where the language refuses it

!(import! &self ../../lib/lib_tptp.metta)
!(import! &self str)
!(import! &self ./given_clause.metta)

(= (gct:problem $file $library)
   (let $environment
        (tptp:load-compact-include-environment-with-reader
          (tptp:open-reader strict) tagged $file $library)
     (case (tptp:include-environment->clausified-resolution-input $environment)
       (((TPTP:ClausifiedResolutionInputV1 $problem $record) $problem)
        ($other (NoProblem $other))))))

(= (gct:clauses $file) (gct:clauses-in-library $file TPTP:NoLibraryRoot))
(= (gct:clauses-in $file $root) (gct:clauses-in-library $file (TPTP:LibraryRoot $root)))
(= (gct:clauses-in-library $file $library)
   (case (gct:problem $file $library)
     (((fo-resolution:problem $source $clauses) (gct:interpreted (gct:clause-list $clauses)))
      ($other $other))))

; A term is read only once the resolution input language admits it.
(= (gct:problem-clauses $problem)
   (case (tptp:admit-stage resolution-input
           "langdef/logic/first_order_resolution_input_v1.metta" "Problem" $problem)
     (((TPTP:StageValue resolution-input (fo-resolution:problem $source $clauses))
        (gct:interpreted (gct:clause-list $clauses)))
      ($refusal (Refused $refusal)))))

(= (gct:prove $file $strategy $fuel)
   (case (gct:clauses $file)
     (((NoProblem $why) (NoProblem $why))
      ((Refused $why) (Refused $why))
      ($clauses (gc:prove $strategy $clauses $fuel)))))

; ---------------------------------------------------------------- clauses --
(= (gct:clause-list (fo-resolution:clauses-nil)) ())
(= (gct:clause-list (fo-resolution:clauses-cons $clause $rest))
   (let $more (gct:clause-list $rest)
     (case (gct:clause $clause)
       ((gct:true-clause $more)
        ($first (cons-atom $first $more))))))

; Each variable of a clause gets one fresh MeTTa variable.  A clause with a
; true literal is true, and stands for nothing the prover needs.
(= (gct:clause (fo-resolution:clause $occurrence $name $role $literals))
   (if (gct:some-literal-true $literals) gct:true-clause
       (let $names (gct:literal-variables $literals ())
         (gct:literals $literals $names))))

; ------------------------------------------------------------ $true, $false --
; A literal's truth when its atom is $true or $false: true, false or open.
(= (gct:literal-truth $literal)
   (case $literal
     (((fo-resolution:literal-positive (fo-resolution:atom-predicate
          (fo-resolution:symbol-name (fo-resolution:symbol-defined) $word) (fo-resolution:terms-nil)))
        (gct:word-truth $word))
      ((fo-resolution:literal-negative (fo-resolution:atom-predicate
          (fo-resolution:symbol-name (fo-resolution:symbol-defined) $word) (fo-resolution:terms-nil)))
        (gct:negated (gct:word-truth $word)))
      ($other open))))
(= (gct:word-truth $word) (if (== $word "true") true (if (== $word "false") false open)))
(= (gct:negated $truth) (case $truth ((true false) (false true) ($open open))))
(= (gct:some-literal-true (fo-resolution:literals-nil)) False)
(= (gct:some-literal-true (fo-resolution:literals-cons $literal $rest))
   (if (== (gct:literal-truth $literal) true) True (gct:some-literal-true $rest)))

; ------------------------------------------------------ variable names --
(= (gct:fresh $id) (Var $id $variable))
(= (gct:known $id $names)
   (if (== $names ()) no
       (let ($entry $rest) (decons-atom $names)
         (if (== (gct:id-of $entry) $id) yes (gct:known $id $rest)))))
(= (gct:id-of (Var $id $variable)) $id)
(= (gct:variable $id $names)
   (let ($entry $rest) (decons-atom $names)
     (let (Var $entry-id $variable) $entry
       (if (== $entry-id $id) $variable (gct:variable $id $rest)))))

(= (gct:literal-variables (fo-resolution:literals-nil) $names) $names)
(= (gct:literal-variables (fo-resolution:literals-cons $literal $rest) $names)
   (let $after (gct:atom-variables (gct:atom-of $literal) $names)
     (gct:literal-variables $rest $after)))
(= (gct:atom-of (fo-resolution:literal-positive $atom)) $atom)
(= (gct:atom-of (fo-resolution:literal-negative $atom)) $atom)
(= (gct:atom-variables (fo-resolution:atom-predicate $symbol $terms) $names)
   (gct:term-list-variables $terms $names))
(= (gct:atom-variables (fo-resolution:atom-equality $left $right) $names)
   (let $after (gct:term-variables $left $names) (gct:term-variables $right $after)))
(= (gct:term-list-variables (fo-resolution:terms-nil) $names) $names)
(= (gct:term-list-variables (fo-resolution:terms-cons $term $rest) $names)
   (let $after (gct:term-variables $term $names) (gct:term-list-variables $rest $after)))
(= (gct:term-variables (fo-resolution:term-variable $id) $names)
   (if (== (gct:known $id $names) yes) $names
       (let $entry (gct:fresh $id) (cons-atom $entry $names))))
(= (gct:term-variables (fo-resolution:term-function $symbol $terms) $names)
   (gct:term-list-variables $terms $names))
(= (gct:term-variables (fo-resolution:term-number $kind $text) $names) $names)
(= (gct:term-variables (fo-resolution:term-distinct $text) $names) $names)

; --------------------------------------------------------------- terms --
(= (gct:literals (fo-resolution:literals-nil) $names) ())
(= (gct:literals (fo-resolution:literals-cons $literal $rest) $names)
   (let $more (gct:literals $rest $names)
     (if (== (gct:literal-truth $literal) false) $more
         (let $first (gct:literal $literal $names) (cons-atom $first $more)))))
(= (gct:literal (fo-resolution:literal-positive $atom) $names)
   (let $a (gct:atom $atom $names) (pos $a)))
(= (gct:literal (fo-resolution:literal-negative $atom) $names)
   (let $a (gct:atom $atom $names) (neg $a)))
(= (gct:atom (fo-resolution:atom-equality $left $right) $names)
   (let $l (gct:term $left $names) (let $r (gct:term $right $names) (eq $l $r))))
(= (gct:atom (fo-resolution:atom-predicate $symbol $terms) $names)
   (gct:application $symbol $terms $names))
(= (gct:term (fo-resolution:term-variable $id) $names) (gct:variable $id $names))
(= (gct:term (fo-resolution:term-function $symbol $terms) $names)
   (gct:application $symbol $terms $names))
(= (gct:term (fo-resolution:term-number $kind $text) $names) (gct:number $kind $text))
(= (gct:number (fo-resolution:number-integer) $text)
   (let $value (str:string->number $text) (let $canonical (str:number->string $value) (tptp-number $canonical))))
(= (gct:number (fo-resolution:number-rational) $text) (Refused (UninterpretedNumber rational $text)))
(= (gct:number (fo-resolution:number-real) $text) (Refused (UninterpretedNumber real $text)))
(= (gct:term (fo-resolution:term-distinct $text) $names) (tptp-distinct $text))

; A constant is its symbol; an application is the symbol followed by its arguments.
(= (gct:application $symbol (fo-resolution:terms-nil) $names) (gct:symbol $symbol))
(= (gct:application $symbol (fo-resolution:terms-cons $term $rest) $names)
   (let $head (gct:symbol $symbol)
     (let $arguments (gct:terms (fo-resolution:terms-cons $term $rest) $names)
       (cons-atom $head $arguments))))
(= (gct:terms (fo-resolution:terms-nil) $names) ())
(= (gct:terms (fo-resolution:terms-cons $term $rest) $names)
   (let $first (gct:term $term $names)
     (let $more (gct:terms $rest $names) (cons-atom $first $more))))

(= (gct:symbol (fo-resolution:symbol-name $kind $text))
   (str:string->symbol (str:concat (gct:prefix $kind) $text)))
(= (gct:prefix (fo-resolution:symbol-lower)) "tptp-lower:")
(= (gct:prefix (fo-resolution:symbol-skolem)) "tptp-skolem:")
(= (gct:prefix (fo-resolution:symbol-definition)) "tptp-definition:")
(= (gct:prefix (fo-resolution:symbol-defined)) "tptp-defined:")
(= (gct:prefix (fo-resolution:symbol-system)) "tptp-system:")
(= (gct:prefix (fo-resolution:symbol-quoted)) "tptp-quoted:")

; ------------------------------------------------ interpreted constants --
(= (gct:interpreted $clauses)
   (let $expanded (gct:expand-clauses $clauses)
     (case (gct:constants-in $expanded (Found ()))
       (((Found $constants) (gct:append-all $expanded (gct:disequations $constants)))
        ($refused $refused)))))
(= (gct:append-all $xs $ys)
   (if (== $xs ()) $ys
       (let ($x $rest) (decons-atom $xs) (let $zs (gct:append-all $rest $ys) (cons-atom $x $zs)))))

; The distinct objects and numbers of a term, in order of first occurrence,
; as (Found CONSTANTS); a refused number refuses the whole problem.  A term is
; taken apart by its head, never matched against a pattern, since a clause's
; variables would unify with one.
(= (gct:constants-in $term (Found $found))
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) (Found $found)
           (let ($head $rest) (decons-atom $term)
             (if (== $head Refused) $term
                 (if (or (== $head tptp-distinct) (== $head tptp-number))
                     (gct:add-constant $term $found)
                     (gct:constants-in-all $term (Found $found))))))
       (Found $found)))
(= (gct:constants-in-all $terms $state)
   (if (== $terms ()) $state
       (let ($first $rest) (decons-atom $terms)
         (let $after (gct:constants-in $first $state)
           (if (gct:found? $after) (gct:constants-in-all $rest $after) $after)))))
(= (gct:found? $state)
   (if (== (get-metatype $state) Expression)
       (if (== (size-atom $state) 2) (== (car-atom $state) Found) False)
       False))
(= (gct:add-constant $constant $found)
   (if (gct:holds $constant $found) (Found $found)
       (let $more (gct:append-all $found ($constant)) (Found $more))))
(= (gct:holds $item $items)
   (if (== $items ()) False
       (let ($first $rest) (decons-atom $items) (if (== $first $item) True (gct:holds $item $rest)))))

; One unit clause C != D for each pair of the constants.
(= (gct:disequations $constants)
   (if (== $constants ()) ()
       (let ($first $rest) (decons-atom $constants)
         (gct:append-all (gct:unequal-to $first $rest) (gct:disequations $rest)))))
(= (gct:unequal-to $constant $others)
   (if (== $others ()) ()
       (let ($other $rest) (decons-atom $others)
         (let $more (gct:unequal-to $constant $rest)
           (cons-atom ((neg (eq $constant $other))) $more)))))

; $distinct: each clause with a $distinct literal, split until it has none.
(= (gct:distinct-symbol) (str:string->symbol "tptp-defined:distinct"))
(= (gct:expand-clauses $clauses)
   (if (== $clauses ()) ()
       (let ($clause $rest) (decons-atom $clauses)
         (gct:append-all (gct:expand-clause $clause ()) (gct:expand-clauses $rest)))))
; BEFORE: the literals already passed, in reverse.
(= (gct:expand-clause $literals $before)
   (if (== $literals ()) ((gct:reversed $before ()))
       (let ($literal $after) (decons-atom $literals)
         (case (gct:distinct-arguments $literal)
           (((Positive $arguments)
              (gct:expand-each (gct:pairs $arguments) $before $after))
            ((Negative $arguments)
              (let $equations (gct:equations-of (gct:pairs $arguments))
                (gct:expand-clause $after (gct:reversed $equations $before))))
            (Ordinary (gct:expand-clause $after (cons-atom $literal $before))))))))
(= (gct:distinct-arguments $literal)
   (let ($sign $atom) $literal
     (if (== (get-metatype $atom) Expression)
         (if (== $atom ()) Ordinary
             (let ($head $arguments) (decons-atom $atom)
               (if (== $head (gct:distinct-symbol))
                   (if (== $sign pos) (Positive $arguments) (Negative $arguments))
                   Ordinary)))
         (if (== $atom (gct:distinct-symbol))
             (if (== $sign pos) (Positive ()) (Negative ()))
             Ordinary))))
; A positive $distinct of fewer than two arguments is true: no clause.
(= (gct:expand-each $pairs $before $after)
   (if (== $pairs ()) ()
       (let (($s $t) $rest) (decons-atom $pairs)
         (let $one (gct:expand-clause $after (cons-atom (neg (eq $s $t)) $before))
           (gct:append-all $one (gct:expand-each $rest $before $after))))))
(= (gct:equations-of $pairs)
   (if (== $pairs ()) ()
       (let (($s $t) $rest) (decons-atom $pairs)
         (let $more (gct:equations-of $rest) (cons-atom (pos (eq $s $t)) $more)))))
(= (gct:pairs $items)
   (if (== $items ()) ()
       (let ($first $rest) (decons-atom $items)
         (gct:append-all (gct:pairs-with $first $rest) (gct:pairs $rest)))))
(= (gct:pairs-with $item $others)
   (if (== $others ()) ()
       (let ($other $rest) (decons-atom $others)
         (let $more (gct:pairs-with $item $rest) (cons-atom ($item $other) $more)))))
(= (gct:reversed $items $onto)
   (if (== $items ()) $onto
       (let ($first $rest) (decons-atom $items) (gct:reversed $rest (cons-atom $first $onto)))))
