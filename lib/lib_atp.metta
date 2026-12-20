; lib_atp: automated theorem proving on native MeTTa clauses, the same in the
; HE, HE dependent-type and PeTTa lanes: a Knuth-Bendix ordering, checks of
; single steps and of proof terms, discovery of inferences by one match over a
; space, and a search whose state is atoms in a space.
;
; Import with (import! &self (library lib_atp)).  A program that indexes or
; searches imports (library lib_transform) before it: under --lang he,
; transform runs natively only for the space that imported lib_transform first.
;
; Clauses are lists of literals (pos ATOM) and (neg ATOM); (eq S T) is an
; equation.  Clause variables are MeTTa variables: a substitution is the binding
; unification makes, a clause is renamed apart by matching it back out of a
; space, and a place in a literal is a one-hole context, the literal with a
; variable, its hole, where the rewrite happens.
;
; Exactly two inferences exist, each with a check of one step:
;   binary resolution: from C or L and D or not L', the premises renamed apart
;     and sigma the most general unifier of the atoms of L and L', derive
;     (C or D)sigma; there is no factoring, so equal literals stay;
;   unit ordered superposition: from a positive unit equation l = r and a unit
;     clause L[u], renamed apart, u not a variable and strictly inside the atom
;     of L, sigma the most general unifier of l and u, r.sigma neither l.sigma
;     nor greater than it and, when L is an equation s[u] = t or its negation,
;     t.sigma neither s[u].sigma nor greater than it, derive L[r]sigma; an
;     equation is used in both directions.
; Nothing else is inferred: no equality resolution or factoring, no
; superposition into or from non-unit clauses, no simplification or deletion
; beyond dropping a child already stored.  No completeness is claimed: a
; saturated search without the empty clause shows nothing.
;
; Discovery keeps one occurrence atom per place of a unit clause, built by one
; walk of the literal, rather than shape templates shared by all clauses:
; match unifies both ways, so a template would bind a variable of a literal and
; open places it does not have.
;
; Operations: atp:ordering?, atp:greater; atp:check-resolution,
; atp:check-superposition, atp:check-proof; atp:start-search, atp:index,
; atp:superpositions, atp:resolutions, atp:check-found; atp:add, atp:step,
; atp:fire, atp:run, atp:refuted?, atp:use-strategy with atp:oldest-first or
; atp:smallest-first.

!(import! &self (library lib_transform))

;; ---- Data -------------------------------------------------------------------

; (atp:number? X): X is a number.
(= (atp:number? $x)
   (if (== (get-metatype $x) Grounded) (== (get-type $x) Number) False))

; (atp:no-lighter? W V): W is a number no smaller than V.
(= (atp:no-lighter? $w $v) (if (atp:number? $w) (>= $w $v) False))

; (atp:shaped? TERM HEAD N): TERM is (HEAD A1 ... AN).
(= (atp:shaped? $term $head $n)
   (if (== (get-metatype $term) Expression)
       (if (== (size-atom $term) (+ $n 1)) (== (index-atom $term 0) $head) False)
       False))

(= (atp:member? $x $list)
   (if (== $list ())
       False
       (let ($y $rest) (decons-atom $list)
         (if (== $x $y) True (atp:member? $x $rest)))))

(= (atp:new-symbol? $s $seen)
   (if (== (get-metatype $s) Symbol) (not (atp:member? $s $seen)) False))

; A term's root symbol and arguments, as (atp:node HEAD ARGUMENTS).
(= (atp:root $term)
   (if (== (get-metatype $term) Expression)
       (if (== $term ())
           (atp:node () ())
           (let ($head $arguments) (decons-atom $term) (atp:node $head $arguments)))
       (atp:node $term ())))

;; ---- Ordering ---------------------------------------------------------------

; A Knuth-Bendix ordering is the atom (kbo V D WEIGHTS PRECEDENCE): V weighs a
; variable, D a symbol that WEIGHTS, a list of (SYMBOL WEIGHT), does not list;
; PRECEDENCE lists symbols, the greatest first, and leaves the others
; incomparable.  Every weight is a number no smaller than V > 0, so the
; ordering is admissible for every arity and the case of a unary symbol of
; weight 0 never arises.

(= (atp:ordering? $kbo)
   (if (atp:shaped? $kbo kbo 4)
       (let (kbo $v $d $weights $precedence) $kbo
         (if (atp:number? $v)
             (if (> $v 0)
                 (if (atp:no-lighter? $d $v)
                     (if (atp:weights? $weights $v ())
                         (atp:symbols? $precedence ())
                         False)
                     False)
                 False)
             False))
       False))

(= (atp:weights? $weights $v $seen)
   (if (== (get-metatype $weights) Expression)
       (if (== $weights ())
           True
           (let ($entry $rest) (decons-atom $weights)
             (if (atp:weight-entry? $entry $v $seen)
                 (let $symbol (index-atom $entry 0)
                   (let $seen-now (cons-atom $symbol $seen)
                     (atp:weights? $rest $v $seen-now)))
                 False)))
       False))

(= (atp:weight-entry? $entry $v $seen)
   (if (== (get-metatype $entry) Expression)
       (if (== (size-atom $entry) 2)
           (let ($symbol $weight) $entry
             (if (atp:new-symbol? $symbol $seen) (atp:no-lighter? $weight $v) False))
           False)
       False))

(= (atp:symbols? $symbols $seen)
   (if (== (get-metatype $symbols) Expression)
       (if (== $symbols ())
           True
           (let ($symbol $rest) (decons-atom $symbols)
             (if (atp:new-symbol? $symbol $seen)
                 (let $seen-now (cons-atom $symbol $seen) (atp:symbols? $rest $seen-now))
                 False)))
       False))

(= (atp:weight-of $weights $default $symbol)
   (if (== $weights ())
       $default
       (let (($listed $weight) $rest) (decons-atom $weights)
         (if (== $listed $symbol) $weight (atp:weight-of $rest $default $symbol)))))

; The weight of TERM and the numbers of its variable occurrences, in one pass.
; TERM is a private copy: each of its variables is bound to (atp:var K) where
; it first occurs, K counting on from NEXT, so a later occurrence is known by
; its number, not by a search.  SOFAR and the answer are
; (atp:weighing WEIGHT NUMBERS NEXT).
(= (atp:tally $kbo $term $sofar)
   (let* (((kbo $v $d $weights $precedence) $kbo)
          ((atp:weighing $w $numbers $next) $sofar))
     (if (== (get-metatype $term) Variable)
         (let* (($term (atp:var $next))
                ($w-now (+ $w $v))
                ($numbers-now (cons-atom $next $numbers))
                ($next-now (+ $next 1)))
           (atp:weighing $w-now $numbers-now $next-now))
         (if (atp:shaped? $term atp:var 1)
             (let* (($w-now (+ $w $v))
                    ($number (index-atom $term 1))
                    ($numbers-now (cons-atom $number $numbers)))
               (atp:weighing $w-now $numbers-now $next))
             (let* (((atp:node $head $arguments) (atp:root $term))
                    ($w-now (+ $w (atp:weight-of $weights $d $head))))
               (atp:tally-all $kbo $arguments (atp:weighing $w-now $numbers $next)))))))

; (Recursion, not a fold: a binding made in one argument must reach the next,
; and a fold renames the variables its body names besides its parameters.)
(= (atp:tally-all $kbo $terms $sofar)
   (if (== $terms ())
       $sofar
       (let* ((($term $rest) (decons-atom $terms))
              ($sofar-now (atp:tally $kbo $term $sofar)))
         (atp:tally-all $kbo $rest $sofar-now))))

; Every number occurs in the sorted list S at least as often as in T.
(= (atp:sorted-covers? $s $t)
   (if (== $t ())
       True
       (if (== $s ())
           False
           (let* ((($a $s-rest) (decons-atom $s)) (($b $t-rest) (decons-atom $t)))
             (if (== $a $b)
                 (atp:sorted-covers? $s-rest $t-rest)
                 (if (< $a $b) (atp:sorted-covers? $s-rest $t) False))))))

; The variable occurrences of TERM in front of FOUND, one item each.
(= (atp:variables-of $term $found)
   (if (== (get-metatype $term) Variable)
       (cons-atom $term $found)
       (let (atp:node $head $arguments) (atp:root $term)
         (atp:variables-in $arguments $found))))

(= (atp:variables-in $terms $found)
   (if (== $terms ())
       $found
       (let* ((($term $rest) (decons-atom $terms))
              ($found-now (atp:variables-of $term $found)))
         (atp:variables-in $rest $found-now))))

; How often the variable X occurs in the list VARIABLES.
(= (atp:times $x $variables $n)
   (if (== $variables ())
       $n
       (let ($y $rest) (decons-atom $variables)
         (if (== $x $y) (atp:times $x $rest (+ $n 1)) (atp:times $x $rest $n)))))

; S > T in KBO, assumed valid: the variable condition, then weight, then
; precedence of the roots, then the arguments from the left.  The variable
; condition compares the sorted numbers of the variable occurrences of a joint
; copy of S and T.
(= (atp:above $kbo $s $t)
   (if (== $s $t)
       False
       (let* (((atp:pair $s-copy $t-copy) (atp:fresh (atp:pair $s $t)))
              ((atp:weighing $ws $ns $next) (atp:tally $kbo $s-copy (atp:weighing 0 () 1)))
              ((atp:weighing $wt $nt $last) (atp:tally $kbo $t-copy (atp:weighing 0 () $next)))
              ($ns-sorted (sort-atom $ns))
              ($nt-sorted (sort-atom $nt)))
         (if (atp:sorted-covers? $ns-sorted $nt-sorted)
             (if (> $ws $wt) True (if (< $ws $wt) False (atp:tie-above $kbo $s $t)))
             False))))

(= (atp:tie-above $kbo $s $t)
   (if (== (get-metatype $s) Variable)
       False
       (if (== (get-metatype $t) Variable)
           False
           (let* (((atp:node $f $ss) (atp:root $s)) ((atp:node $g $ts) (atp:root $t)))
             (if (== $f $g)
                 (if (== (size-atom $ss) (size-atom $ts)) (atp:lex-above $kbo $ss $ts) False)
                 (let (kbo $v $d $weights $precedence) $kbo
                   (atp:precedes? $precedence $f $g)))))))

; The first differing pair decides.  When the arguments after it are equal,
; the pair carries all the difference of weight and variables, so it already
; weighs the same and meets the variable condition: it is not measured again.
(= (atp:lex-above $kbo $ss $ts)
   (if (== $ss ())
       False
       (let* ((($s $s-rest) (decons-atom $ss)) (($t $t-rest) (decons-atom $ts)))
         (if (== $s $t)
             (atp:lex-above $kbo $s-rest $t-rest)
             (if (== $s-rest $t-rest) (atp:tie-above $kbo $s $t) (atp:above $kbo $s $t))))))

(= (atp:precedes? $precedence $f $g)
   (if (== $precedence ())
       False
       (let ($first $rest) (decons-atom $precedence)
         (if (== $first $f)
             (atp:member? $g $rest)
             (if (== $first $g) False (atp:precedes? $rest $f $g))))))

; S > T, or S and T are the same term.
(= (atp:at-least $kbo $s $t) (if (== $s $t) True (atp:above $kbo $s $t)))

; The public comparison: False for an invalid configuration.
(= (atp:greater $kbo $s $t) (if (atp:ordering? $kbo) (atp:above $kbo $s $t) False))

;; ---- Clauses ----------------------------------------------------------------

; A clause is a list of literals (pos ATOM) and (neg ATOM); () is the empty
; clause.  An atom is a symbol or an expression with a symbol head, (eq S T)
; is an equation, and a term is a variable, a symbol, a grounded atom or an
; expression with a symbol head.  Clause variables are MeTTa variables.

(= (atp:term? $term)
   (if (== (get-metatype $term) Expression)
       (if (== $term ())
           False
           (let ($head $arguments) (decons-atom $term)
             (if (== (get-metatype $head) Symbol)
                 (foldl-atom $arguments True $ok $argument
                   (if $ok (atp:term? $argument) False))
                 False)))
       True))

(= (atp:literal? $literal)
   (if (if (atp:shaped? $literal pos 1) True (atp:shaped? $literal neg 1))
       (let $atom (index-atom $literal 1)
         (if (== (get-metatype $atom) Variable) False (atp:term? $atom)))
       False))

(= (atp:clause? $clause)
   (if (== (get-metatype $clause) Expression)
       (foldl-atom $clause True $ok $literal (if $ok (atp:literal? $literal) False))
       False))

(= (atp:unit? $clause) (if (atp:clause? $clause) (== (size-atom $clause) 1) False))

(= (atp:when $condition $value) (if $condition $value (empty)))

; A copy of TERM with fresh variables: stored in a space of its own and
; matched back.
(= (atp:fresh $term)
   (let* (($space (new-space)) ($stored (add-atom $space (atp:copy $term))))
     (match $space (atp:copy $copy) $copy)))

; REVERSED, reversed, in front of TAIL.
(= (atp:unwind $reversed $tail)
   (foldl-atom $reversed $tail $acc $item (cons-atom $item $acc)))

(= (atp:append $front $back)
   (let $reversed (atp:unwind $front ()) (atp:unwind $reversed $back)))

; Each literal of CLAUSE with the rest of the clause: (atp:split LITERAL REST).
(= (atp:splits $clause) (atp:splits-from () $clause ()))

(= (atp:splits-from $before $after $found)
   (if (== $after ())
       $found
       (let* ((($literal $rest) (decons-atom $after))
              ($others (atp:unwind $before $rest))
              ($found-now (cons-atom (atp:split $literal $others) $found))
              ($before-now (cons-atom $literal $before)))
         (atp:splits-from $before-now $rest $found-now))))

; B with its literals rearranged so that each is a variant of the literal of A
; in its place; every such arrangement is an answer.
(= (atp:arrange $a $b)
   (if (== $a ())
       ()
       (let* ((($first $rest) (decons-atom $a))
              ($splits (atp:splits $b))
              ((atp:split $chosen $others) (superpose $splits))
              ($fits (atp:when (=alpha $first $chosen) True))
              ($arranged (atp:arrange $rest $others)))
         (cons-atom $chosen $arranged))))

; A and B are the same clause up to renaming and the order of literals.
(= (atp:same-clause $a $b)
   (if (== (size-atom $a) (size-atom $b))
       (let $arranged (atp:arrange $a $b) (atp:when (=alpha $a $arranged) True))
       (empty)))

; A check answers accept when one of its derivations reaches atp:sound.
(= (atp:verdict $answers) (if (atp:member? atp:sound $answers) accept reject))

;; ---- Binary resolution --------------------------------------------------------

; One binary resolution step: LEFT-LITERAL is a literal of LEFT, RIGHT-LITERAL
; one of RIGHT, each named by a variant; with the clauses renamed apart, their
; atoms have opposite signs and a most general unifier, and CHILD is the rest of
; both clauses under it, up to renaming and order.  No factoring.
(= (atp:check-resolution $left $right $left-literal $right-literal $child)
   (atp:verdict
     (collapse (atp:resolution-step $left $right $left-literal $right-literal $child))))

(= (atp:resolution-step $left $right $left-literal $right-literal $child)
   (let* (($valid (atp:when (atp:clause? $left) True))
          ($valid-right (atp:when (atp:clause? $right) True))
          ($valid-child (atp:when (atp:clause? $child) True))
          ($left-copy (atp:fresh $left))
          ($right-copy (atp:fresh $right))
          ($expected (atp:fresh $child))
          ($left-splits (atp:splits $left-copy))
          ($right-splits (atp:splits $right-copy))
          ((atp:split $l $l-rest) (superpose $left-splits))
          ($l-named (atp:when (=alpha $l $left-literal) True))
          ((atp:split $r $r-rest) (superpose $right-splits))
          ($r-named (atp:when (=alpha $r $right-literal) True))
          ($resolvent (atp:resolvent $l $l-rest $r $r-rest))
          ($same (atp:same-clause $resolvent $expected)))
     atp:sound))


(= (atp:resolvent $l $l-rest $r $r-rest)
   (let* ((($l-sign $l-atom) $l) (($r-sign $r-atom) $r))
     (if (atp:complementary? $l-sign $r-sign)
         (let $l-atom $r-atom (atp:append $l-rest $r-rest))
         (empty))))

(= (atp:complementary? $s $t)
   (if (== $s pos) (== $t neg) (if (== $s neg) (== $t pos) False)))

;; ---- Unit superposition -------------------------------------------------------

; One unit ordered-superposition step.  EQUATION is a positive unit equation
; (eq L R), used in DIRECTION left-to-right (L into R) or right-to-left;
; TARGET is a unit clause; CONTEXT is TARGET's literal with the variable HOLE
; at exactly one place strictly inside its atom; CHILD is a unit clause.  With
; the inputs renamed apart, CONTEXT fits the literal without instantiating it,
; the subterm at HOLE is not a variable and unifies with the side the
; direction rewrites, that side is not below the other side under the
; unifier, and, when the literal is an equation, the side holding HOLE is not
; below the other one either.  CHILD is CONTEXT with the other side at HOLE.
(= (atp:check-superposition $kbo $equation $target $direction $context $hole $child)
   (atp:verdict
     (collapse
       (atp:superposition-step $kbo $equation $target $direction $context $hole $child))))

(= (atp:superposition-step $kbo $equation $target $direction $context $hole $child)
   (let* (($valid (atp:when (atp:superposition-input? $kbo $equation $target $child) True))
          ($place (atp:when (atp:position? $context $hole) True))
          ($equation-literal (index-atom $equation 0))
          ((pos (eq $l $r)) (atp:fresh $equation-literal))
          ((atp:rule $from $to) (atp:orient $direction $l $r))
          ($target-literal (index-atom $target 0))
          ($literal (atp:fresh $target-literal))
          ($unchanged (atp:fresh $literal))
          ($expected (atp:fresh $child))
          ((at $before $hole-before) (atp:fresh (at $context $hole)))
          ($side (atp:hole-side $before $hole-before))
          ($after (atp:hole-moved $before $hole-before))
          ((at $child-literal $hole-after) $after)
          ($literal $before)
          ($one-way (atp:when (=alpha $literal $unchanged) True))
          ($inside (atp:when (not (== (get-metatype $hole-before) Variable)) True))
          ($hole-before $from)
          ($oriented (atp:when (not (atp:at-least $kbo $to $from)) True))
          ($allowed (atp:when (atp:target-allows? $kbo $before $side) True))
          ($hole-after $to)
          ($derived (cons-atom $child-literal ()))
          ($same (atp:same-clause $derived $expected)))
     atp:sound))

(= (atp:superposition-input? $kbo $equation $target $child)
   (if (atp:ordering? $kbo)
       (if (atp:unit? $equation) (if (atp:unit? $target) (atp:unit? $child) False) False)
       False))


(= (atp:orient $direction $l $r)
   (if (== $direction left-to-right)
       (atp:rule $l $r)
       (if (== $direction right-to-left) (atp:rule $r $l) (empty))))

; CONTEXT is a literal whose atom holds the variable HOLE exactly once, below
; its root: the place of one rewrite.
(= (atp:position? $context $hole)
   (if (== (get-metatype $hole) Variable)
       (if (atp:literal? $context)
           (let $atom (index-atom $context 1)
             (if (== (get-metatype $atom) Expression)
                 (let $variables (atp:variables-of $atom ())
                   (== (atp:times $hole $variables 0) 1))
                 False))
           False)
       False))

; CONTEXT again with a hole of its own and every other variable shared:
; (at CONTEXT-COPY HOLE-COPY).
(= (atp:hole-moved $context $hole)
   (let* (($variables (atp:variables-of $context ()))
          ($others (atp:others $variables $hole))
          ((atp:with $shared $copy $hole-copy) (atp:fresh (atp:with $others $context $hole)))
          ($shared $others))
     (at $copy $hole-copy)))

; The occurrences in the list VARIABLES of variables other than HOLE.
(= (atp:others $variables $hole)
   (if (== $variables ())
       ()
       (let* ((($y $rest) (decons-atom $variables)) ($others (atp:others $rest $hole)))
         (if (== $y $hole) $others (cons-atom $y $others)))))

; Which side of an equation literal holds HOLE: left, right, or none when the
; literal is not an equation.
(= (atp:hole-side $context $hole)
   (let $atom (index-atom $context 1)
     (if (atp:shaped? $atom eq 2)
         (let* (((eq $s $t) $atom) ($variables (atp:variables-of $s ())))
           (if (== (atp:times $hole $variables 0) 1) left right))
         none)))

(= (atp:target-allows? $kbo $context $side)
   (if (== $side none)
       True
       (let (eq $s $t) (index-atom $context 1)
         (if (== $side left)
             (not (atp:at-least $kbo $t $s))
             (not (atp:at-least $kbo $s $t))))))

;; ---- Proof terms --------------------------------------------------------------

; A proof term is accepted for GOAL when GOAL is among the types get-type-space
; gives TERM in the knowledge space KB, up to renaming.  The answers are read by
; a fold, which compares an error answer (KB not a space) without raising it.
(= (atp:check-proof $kb $term $goal)
   (let $types (collapse (get-type-space $kb $term))
     (foldl-atom $types reject $verdict $type (if (=alpha $type $goal) accept $verdict))))

;; ---- Discovery ------------------------------------------------------------------

; A search space holds (ordering KBO), the two orientations of an equation as
; data, (orientation DIRECTION L R FROM TO), counters (counter NAME N), and each
; clause with its index:
;   (clause ID LITERALS)
;   (literal ID LITERAL REST NAMED)
;       for each literal: REST is the rest of the clause, NAMED a variant of
;       LITERAL with variables of its own, which names it to the check;
;   (occurrence ID SUBTERM CONTEXT HOLE SIDES POSITION)
;       for each place strictly inside the atom of a unit clause's literal where
;       a non-variable subterm stands: CONTEXT is the literal with HOLE at that
;       place, sharing its variables with SUBTERM and SIDES; SIDES is (sides S T)
;       when the literal is an equation whose side S holds the place, else none;
;       POSITION is (at CONTEXT HOLE) again with variables of its own.
; A place is a one-hole context built by one walk of the literal, so each atom
; marks exactly one place, at any depth.  These per-clause atoms are chosen
; over shape templates shared by all clauses (a template holding only the
; symbols on the path), because match unifies both ways: a template would
; bind a variable of a literal and open places the literal does not have.

; Make SPACE, a new space, a search space with the ordering KBO and the
; strategy STRATEGY; the answer is ready, or nothing when KBO is invalid.
(= (atp:start-search $space $kbo $strategy)
   (if (atp:ordering? $kbo)
       (let* (($s1 (add-atom $space (ordering $kbo)))
              ($s2 (add-atom $space (strategy $strategy)))
              ($s3 (add-atom $space (orientation left-to-right $l $r $l $r)))
              ($s4 (add-atom $space (orientation right-to-left $l $r $r $l)))
              ($s5 (add-atom $space (counter clause 1)))
              ($s6 (add-atom $space (counter age 1)))
              ($s7 (add-atom $space (counter step 1))))
         ready)
       (empty)))

; The value of counter NAME, which then moves on by one.
(= (atp:next $space $name)
   (transform $space (take (counter $name $n))
     (let* (($m (+ $n 1)) ($stored (add-atom $space (counter $name $m)))) $n)))

; Store CLAUSE with the next identifier and its index; the answer is the
; identifier.
(= (atp:index $space $clause)
   (if (atp:clause? $clause)
       (let* (($id (atp:next $space clause))
              ($stored (add-atom $space (clause $id $clause)))
              ($splits (atp:splits $clause))
              ($named (atp:fresh $splits))
              ($literals (atp:add-literals $space $id $splits $named))
              ($places (atp:clause-places $clause))
              ($positions (atp:fresh $places))
              ($occurrences (atp:add-occurrences $space $id $places $positions)))
         $id)
       (empty)))

(= (atp:add-literals $space $id $splits $named)
   (if (== $splits ())
       done
       (let* ((($first $more) (decons-atom $splits))
              (($copy $more-copies) (decons-atom $named))
              ((atp:split $literal $rest) $first)
              ((atp:split $literal-copy $rest-copy) $copy)
              ($stored (add-atom $space (literal $id $literal $rest $literal-copy))))
         (atp:add-literals $space $id $more $more-copies))))

(= (atp:add-occurrences $space $id $places $positions)
   (if (== $places ())
       done
       (let* ((($first $more) (decons-atom $places))
              (($copy $more-copies) (decons-atom $positions))
              ((atp:spot $u $c $h $sides) $first)
              ((atp:spot $u-copy $c-copy $h-copy $sides-copy) $copy)
              ($stored (add-atom $space (occurrence $id $u $c $h $sides (at $c-copy $h-copy)))))
         (atp:add-occurrences $space $id $more $more-copies))))

; The places of a unit clause's literal, as (atp:spot SUBTERM CONTEXT HOLE SIDES).
(= (atp:clause-places $clause)
   (if (== (size-atom $clause) 1)
       (let* (($literal (index-atom $clause 0))
              (($sign $atom) $literal)
              ((atp:node $predicate $arguments) (atp:root $atom))
              ($inner (atp:places-in $predicate () $arguments)))
         (atp:spots $sign $atom $inner))
       ()))

(= (atp:spots $sign $atom $places)
   (if (== $places ())
       ()
       (let* ((($first $more) (decons-atom $places))
              ((atp:place $u $c $h) $first)
              ($sides (atp:sides-of $atom $c))
              ($arguments (cons-atom $c ()))
              ($literal (cons-atom $sign $arguments))
              ($rest (atp:spots $sign $atom $more)))
         (cons-atom (atp:spot $u $literal $h $sides) $rest))))

(= (atp:sides-of $atom $context)
   (if (atp:shaped? $atom eq 2)
       (let* (((eq $s $t) $atom) ((eq $cs $ct) $context))
         (if (== $cs $s) (sides $t $s) (sides $s $t)))
       none))

; Every place in TERM where a non-variable subterm stands, TERM's root first:
; (atp:place SUBTERM CONTEXT HOLE), CONTEXT being TERM with HOLE there.
(= (atp:places $term)
   (if (== (get-metatype $term) Variable)
       ()
       (let* (((atp:node $head $arguments) (atp:root $term))
              ($inside (atp:places-in $head () $arguments)))
         (cons-atom (atp:place $term $hole $hole) $inside))))

; The places inside the arguments AFTER of a node with HEAD, the arguments
; BEFORE (reversed) to its left.
(= (atp:places-in $head $before $after)
   (if (== $after ())
       ()
       (let* ((($argument $rest) (decons-atom $after))
              ($inner (atp:places $argument))
              ($lifted (atp:lift $head $before $rest $inner))
              ($before-now (cons-atom $argument $before))
              ($later (atp:places-in $head $before-now $rest)))
         (atp:append $lifted $later))))

; Each place of an argument, with its context put back into the node.
(= (atp:lift $head $before $rest $places)
   (if (== $places ())
       ()
       (let* ((($first $more) (decons-atom $places))
              ((atp:place $u $c $h) $first)
              ($tail (cons-atom $c $rest))
              ($arguments (atp:unwind $before $tail))
              ($node (cons-atom $head $arguments))
              ($lifted (atp:lift $head $before $rest $more)))
         (cons-atom (atp:place $u $node $h) $lifted))))

; Superposition inferences by one match: an equation side unifies with a
; subterm occurrence, the other side fills its hole, and the context becomes
; the child.  E and T may be left free.  An answer is
; (superposition E T DIRECTION POSITION (eq FROM TO) CHILD), (eq FROM TO) being
; the rewrite as the unifier instantiates it.
(= (atp:superpositions $space $e $t)
   (match $space
     (, (ordering $kbo)
        (clause $e ((pos (eq $l $r))))
        (orientation $direction $l $r $from $to)
        (occurrence $t $from $child $to $sides $position))
     (if (atp:ordered? $kbo $from $to $sides)
         (let $children (cons-atom $child ())
           (superposition $e $t $direction $position (eq $from $to) $children))
         (empty))))

(= (atp:ordered? $kbo $from $to $sides)
   (if (atp:at-least $kbo $to $from)
       False
       (if (== $sides none)
           True
           (let (sides $s $t) $sides (not (atp:at-least $kbo $t $s))))))

; Resolution inferences by one match: a positive literal of I and a negative
; literal of J with unifiable atoms.  An answer is
; (resolution I J NAMED-I NAMED-J ATOM CHILD), ATOM the unified atom.
(= (atp:resolutions $space $i $j)
   (match $space
     (, (literal $i (pos $atom) $i-rest $i-named)
        (literal $j (neg $atom) $j-rest $j-named))
     (let $child (atp:append $i-rest $j-rest)
       (resolution $i $j $i-named $j-named $atom $child))))

; The check of a found inference against its premises as the space holds them.
(= (atp:check-found $space $inference)
   (let $verdicts (collapse (atp:check-stored $space $inference))
     (if (== $verdicts (accept)) accept reject)))

(= (atp:check-stored $space $inference)
   (case $inference
     (((superposition $e $t $direction (at $context $hole) $instance $child)
       (let* (($kbo (match $space (ordering $o) $o))
              ($equation (match $space (clause $e $c) $c))
              ($target (match $space (clause $t $d) $d)))
         (atp:check-superposition $kbo $equation $target $direction $context $hole $child)))
      ((resolution $i $j $i-named $j-named $atom $child)
       (let* (($left (match $space (clause $i $c) $c))
              ($right (match $space (clause $j $d) $d)))
         (atp:check-resolution $left $right $i-named $j-named $child)))
      ($other reject))))

;; ---- Search -----------------------------------------------------------------------

; The search state is data in the search space: besides the clauses and their
; index, (pending AGE SIZE INFERENCE) for each inference that may fire next,
; AGE its creation number and SIZE the weight of its child; (strategy NAME),
; the program that chooses; (fired STEP AGE STRATEGY OUTCOME) for each step,
; OUTCOME (derived ID), duplicate or rejected; (checked STEP AGE VERDICT) for
; each call of a check; (derivation ID INFERENCE) for each derived clause.

; Store an input CLAUSE; its inferences with the stored clauses become pending.
(= (atp:add $space $clause)
   (let* (($id (atp:index $space $clause))
          ($found (atp:inferences-with $space $id))
          ($kbo (match $space (ordering $o) $o))
          ($queued (atp:queue $space $kbo $found)))
     $id))

; Every inference of clause ID with itself or a clause stored before it, once.
(= (atp:inferences-with $space $id)
   (let* (($from-new (collapse (atp:superpositions $space $id $t)))
          ($into-new (collapse (atp:unless-from $id (atp:superpositions $space $e $id))))
          ($left-new (collapse (atp:resolutions $space $id $j)))
          ($right-new (collapse (atp:unless-from $id (atp:resolutions $space $i $id))))
          ($superpositions (atp:append $from-new $into-new))
          ($resolutions (atp:append $left-new $right-new)))
     (atp:append $superpositions $resolutions)))

(= (atp:unless-from $id $inference)
   (if (== (index-atom $inference 1) $id) (empty) $inference))

(= (atp:queue $space $kbo $inferences)
   (if (== $inferences ())
       done
       (let* ((($inference $more) (decons-atom $inferences))
              ($age (atp:next $space age))
              ($child (index-atom $inference 6))
              ($size (atp:clause-weight $kbo $child))
              ($stored (add-atom $space (pending $age $size $inference))))
         (atp:queue $space $kbo $more))))

; The weight of a clause: of its literals, signs included, on a copy.
(= (atp:clause-weight $kbo $clause)
   (let* (($copy (atp:fresh $clause))
          ((atp:weighing $weight $numbers $next) (atp:tally-all $kbo $copy (atp:weighing 0 () 1))))
     $weight))

; Strategies are programs over the pending atoms.  Each answers the AGE of the
; inference to fire, or none; each chooses by the values the atoms hold, never
; by the order in which match answers.
(= (atp:oldest-first $space)
   (let $ages (collapse (match $space (pending $a $s $i) $a))
     (foldl-atom $ages none $least $age
       (if (== $least none) $age (if (< $age $least) $age $least)))))

(= (atp:smallest-first $space)
   (let* (($keys (collapse (match $space (pending $a $s $i) (atp:key $s $a))))
          ($best (foldl-atom $keys none $least $key
                   (if (== $least none) $key (if (atp:key-less? $key $least) $key $least)))))
     (if (== $best none) none (let (atp:key $size $age) $best $age))))

(= (atp:key-less? (atp:key $s1 $a1) (atp:key $s2 $a2))
   (if (< $s1 $s2) True (if (< $s2 $s1) False (< $a1 $a2))))

; Swap the strategy: one transform.  The answer is 1, the atoms it made.
(= (atp:use-strategy $space $name)
   (transform $space (take (strategy $old)) (strategy $name) $space))

; One step: the stored strategy chooses, then the chosen inference fires.  The
; answer is the step's (fired ...) record, or saturated when nothing is pending.
(= (atp:step $space)
   (let* (($name (match $space (strategy $s) $s))
          ($choice ($name $space)))
     (if (== $choice none) saturated (atp:fire $space $choice))))

; Fire the pending inference of AGE: a transform takes its atom, and on its
; output side the inference is checked once against the premises the space
; holds; an accepted child is admitted, a rejected one changes no clause.
(= (atp:fire $space $age)
   (let $name (match $space (strategy $s) $s)
     (transform $space (take (pending $age $size $inference))
       (atp:settle $space $age $name $inference))))

(= (atp:settle $space $age $name $inference)
   (let* (($step (atp:next $space step))
          ($verdict (atp:check-found $space $inference))
          ($noted (add-atom $space (checked $step $age $verdict)))
          ($outcome (if (== $verdict accept) (atp:admit $space $inference) rejected))
          ($record (fired $step $age $name $outcome))
          ($stored (add-atom $space $record)))
     $record))

; A child already stored, up to renaming and order, is a duplicate; any other
; child is stored and its inferences become pending.
(= (atp:admit $space $inference)
   (let* (($child (index-atom $inference 6))
          ($same (collapse (match $space (clause $i $c) (atp:same-clause $c $child)))))
     (if (== $same ())
         (let* (($id (atp:add $space $child))
                ($stored (add-atom $space (derivation $id $inference))))
           (derived $id))
         duplicate)))

; Steps until the empty clause is stored (refuted), nothing is pending
; (saturated), or BUDGET steps are spent (stopped).
(= (atp:run $space $budget)
   (if (atp:refuted? $space)
       refuted
       (if (<= $budget 0)
           stopped
           (let $outcome (atp:step $space)
             (if (== $outcome saturated) saturated (atp:run $space (- $budget 1)))))))

(= (atp:refuted? $space) (not (== (collapse (match $space (clause $id ()) $id)) ())))
