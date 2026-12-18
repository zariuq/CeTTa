; Laws of the given-clause prover of examples/atp/given_clause.metta under an
; ordering and a selection: (ordering kbo) with (selection none) or
; (selection negative), and (selection negative) alone; of its default
; policy; and of the policies that are not complete.
; Each law prints one (pass NAME) or (fail NAME); the gate checks that every
; law of this file passes exactly once.
; Every refutation problem below has a status that E and Vampire agree on, and
; the satisfiable twins of the unsatisfiable ones must not be refuted.

!(import! &self ../../examples/atp/given_clause_tptp.metta)

; A law holds when its body answers True, and only then.
(= (law $name $holds)
   (if (== $holds True) (println! (pass $name)) (println! (fail $name))))

; A run is refuted only when its proof ends in the empty clause and every
; step that is not an input holds by the rules without side conditions (an
; ordered inference is an instance of an unrestricted one); saturated and
; out-of-fuel are the other answers a law accepts.
(= (verdict $policy $fuel $clauses)
   (let $kb (gc:start-with $policy $clauses)
     (case (gc:run $kb $fuel)
       (((refuted $e)
         (let ($first $more) (decons-atom $e)
           (let $steps (collapse (gc:proof $kb $first))
             (if (proof-holds $kb $first $steps) refuted unjudged))))
        ($other $other)))))
(= (proof-holds $kb $n $steps)
   (if (== (collapse (let (Step $n $rule $ps ()) (superpose $steps) $n)) ())
       False
       (steps-hold $kb $steps)))
(= (steps-hold $kb $steps)
   (if (== $steps ()) True
       (let ((Step $n $rule $parents $clause) $rest) (decons-atom $steps)
         (if (step-holds $kb $rule $parents $clause) (steps-hold $kb $rest) False))))
(= (step-holds $kb $rule $parents $clause)
   (if (== $rule input) True (== (gc:holds $kb $rule $parents $clause) hit)))
(= (refutes $policy $fuel $clauses) (== (verdict $policy $fuel $clauses) refuted))
(= (saturates $policy $fuel $clauses) (== (verdict $policy $fuel $clauses) saturated))
(= (runs-out $policy $fuel $clauses) (== (verdict $policy $fuel $clauses) out-of-fuel))
(= (exhausts $policy $fuel $clauses) (== (verdict $policy $fuel $clauses) exhausted))
(= (refused $answer) (case $answer (((Refused $why) True) ($other False))))
(= (verdict-by-default $fuel $clauses)
   (let $kb (gc:start lightest $clauses)
     (case (gc:run $kb $fuel)
       (((refuted $e)
         (let ($first $more) (decons-atom $e)
           (let $steps (collapse (gc:proof $kb $first))
             (if (proof-holds $kb $first $steps) refuted unjudged))))
        ($other $other)))))
(= (refutes-by-default $fuel $clauses) (== (verdict-by-default $fuel $clauses) refuted))

; The space's own calculus generates CLAUSE, as written, by RULE from
; PARENTS, up to renaming and the order of literals; the judge on it.
(= (generates $kb $rule ($a) $clause)
   (let $kept (gc:clause $clause)
     (gc:any (collapse (let (By $rule $c) (gc:unary $kb $a) (gc:same-clause $c $kept))))))
(= (generates $kb $rule ($a $b) $clause)
   (let $kept (gc:clause $clause)
     (gc:any (collapse (let (By $rule $c) (gc:binary $kb $a $b) (gc:same-clause $c $kept))))))
(= (judged $kb $rule $parents $clause) (gc:holds $kb $rule $parents (gc:clause $clause)))
; The step is an inference of the rules without side conditions that the
; calculus forbids; each such law has a sibling that the calculus allows.
(= (forbids $kb $rule $parents $clause)
   (if (== (generates $kb $rule $parents $clause) miss)
       (== (judged $kb $rule $parents $clause) hit)
       False))
(= (allows $kb $rule $parents $clause)
   (if (== (generates $kb $rule $parents $clause) hit)
       (== (judged $kb $rule $parents $clause) hit)
       False))

; ---------------------------------------------------------- the ordering --
; The symbols of (sig) ranked by arity, then by first occurrence, the
; arguments of a term before its root, the later greater:
; p > f > g > c > b > a > gc:true.
(= (sig) (gc:start-with (oldest kbo none) (((pos (p (f a b) (g c)))))))
; A comparison of two terms as written decides when it answers exactly once,
; True or False.
(= (decided $kb $s $t)
   (let $s2 (gc:term $s)
     (let $t2 (gc:term $t)
       (let $answers (collapse (gc:greater $kb $s2 $t2))
         (if (== $answers (True)) True (if (== $answers (False)) False undecided))))))
(= (above $s $t) (decided (sig) $s $t))
; A symbol's rank, when it has exactly one.
(= (rank $kb $s)
   (let $ranks (collapse (match $kb (precedence $s $r) $r))
     (if (== (size-atom $ranks) 1) (let $r (index-atom $ranks 0) $r) unranked)))
(= (ranked-above $kb $s $t)
   (let $rs (rank $kb $s)
     (let $rt (rank $kb $t)
       (if (== $rs unranked) (Unranked $s)
           (if (== $rt unranked) (Unranked $t) (if (> $rs $rt) Ok (Misranked $s $t)))))))
(= (symbols) ((gc:symbol p) (gc:symbol f) (gc:symbol g) (gc:c c) (gc:c b) (gc:c a) (gc:c gc:true)))
!(law precedence-by-arity-then-first-occurrence
   (let $kb (sig)
     (let ($p $f $g $c $b $a $true) (symbols)
       (== (collapse (let ($s $t) (superpose (($p $f) ($f $g) ($g $c) ($c $b) ($b $a) ($a $true)))
                       (ranked-above $kb $s $t)))
           (Ok Ok Ok Ok Ok Ok)))))
; F and (F) are two symbols, ranked by first occurrence among arity 0.
!(law constant-and-application-differ
   (let $kb (gc:start-with (oldest kbo none) (((pos (p a (a))))))
     (== (ranked-above $kb (gc:symbol a) (gc:c a)) Ok)))
!(law constant-below-application (== (decided (gc:start-with (oldest kbo none) (((pos (p a (a)))))) (a) a) True))
!(law no-precedence-without-an-ordering
   (let $kb (gc:start-with (oldest none none) (((pos (p (f a b) (g c))))))
     (== (collapse (match $kb (precedence $s $r) $s)) ())))
; The default policy is the complete ordered calculus.
!(law start-is-ordered
   (let $kb (gc:start oldest (((pos (p a)))))
     (== (collapse (match $kb (, (ordering $o) (selection $s) (restriction $r) (complete $c))
                          (Policy $o $s $r $c)))
         ((Policy kbo negative none True)))))
; X = f(X) rewrites nothing under the ordering and saturates; without it the
; rewrites from X never end.
!(law prove-is-ordered
   (if (== (gc:prove lightest (((pos (eq $x (f $x)))) ((neg (q b)))) 10) saturated)
       (== (gc:prove-with (lightest none none) (((pos (eq $x (f $x)))) ((neg (q b)))) 10) out-of-fuel)
       False))
!(law default-is-complete (gc:complete? (lightest kbo negative)))
!(law three-parts-are-complete (gc:complete? (oldest none none)))
!(law no-variable-rewrites-is-incomplete
   (== (gc:complete? (lightest kbo negative no-variable-rewrites)) False))
!(law variable-part-refused
   (refused (gc:start-with (lightest $o negative) (((pos (p a)))))))
!(law unknown-part-refused
   (== (gc:start-with (lightest kbo positive) (((pos (p a)))))
       (Refused (not-a-policy (lightest kbo positive)))))
!(law start-with-stores-the-policy
   (let $kb (gc:start-with (lightest kbo negative) (((pos (p a)))))
     (== (collapse (match $kb (, (strategy $n) (ordering $o) (selection $s)) (Policy $n $o $s)))
         ((Policy lightest kbo negative)))))

!(law later-constant-above (== (above b a) True))
!(law earlier-constant-not-above (== (above a b) False))
!(law heavier-above (== (above (g (g (g a))) (f a a)) True))
!(law same-weight-greater-root-above (== (above (f a a) (g (g a))) True))
!(law same-weight-smaller-root-not-above (== (above (g (g a)) (f a a)) False))
!(law first-differing-argument-decides (== (above (f b a) (f a b)) True))
!(law first-differing-argument-decides-back (== (above (f a b) (f b a)) False))
!(law deep-argument-decides (== (above (f (g $x) $y) (f $x (g $y))) True))
!(law term-above-its-variable (== (above (f $x a) $x) True))
!(law variable-not-above-term (== (above $x (f $x a)) False))
!(law term-not-above-another-variable (== (above (f $y a) $x) False))
!(law variables-not-compared (== (above $x $y) False))
!(law nothing-above-itself (== (above (f $x b) (f $x b)) False))
; f(x,b) and g(x,x) weigh the same and f > g, but x occurs twice on the right.
!(law variable-condition-refuses (== (above (f $x b) (g $x $x)) False))
!(law variable-condition-refuses-back (== (above (g $x $x) (f $x b)) False))
!(law variable-condition-allows (== (above (f $x $x) (g $x b)) True))
; Stable under substitution: an instance of a greater pair is a greater pair.
!(law stable-under-substitution
   (let ($s $t) ((f $x (g $y)) (g (f $y $x)))
     (if (== (above $s $t) True) (let ($x $y) ((g a) b) (above $s $t)) False)))
!(law stable-under-substitution-by-arguments
   (let ($s $t) ((f (g $x) $y) (f $x (g $y)))
     (if (== (above $s $t) True) (let ($x $y) (a (f b c)) (above $s $t)) False)))
; Total on ground terms: each comparison decides, and of two different
; ground terms exactly one is above the other; no term is above itself.
(= (ground-terms)
   (a b c (g a) (g c) (f a b) (f b a) (g (g a)) (f (g a) b) (p a (g b)) (p (g a) b)))
(= (ordered-pair $kb $s $t)
   (let $st (decided $kb $s $t)
     (let $ts (decided $kb $t $s)
       (if (== $s $t)
           (if (== $st False) Ok (Unordered $s $t))
           (if (== $st True)
               (if (== $ts False) Ok (Unordered $s $t))
               (if (== $st False) (if (== $ts True) Ok (Unordered $s $t)) (Unordered $s $t)))))))
(= (all-ok $verdicts)
   (if (== $verdicts ()) True
       (let ($v $rest) (decons-atom $verdicts) (if (== $v Ok) (all-ok $rest) False))))
!(law total-on-ground-terms
   (let $kb (sig)
     (let $ts (ground-terms)
       (let $verdicts (collapse (let $s (superpose $ts) (let $t (superpose $ts)
                        (ordered-pair $kb $s $t))))
         (if (== (size-atom $verdicts) 121) (all-ok $verdicts) False)))))

; ------------------------------------------------------ single inferences --
; Clauses are numbered in the order given, from 0.
(= (ordered $clauses) (gc:start-with (oldest kbo none) $clauses))
(= (ordered-selected $clauses) (gc:start-with (oldest kbo negative) $clauses))
(= (selected $clauses) (gc:start-with (oldest none negative) $clauses))
(= (unordered $clauses) (gc:start-with (oldest none none) $clauses))

; f(a) is above b: the equation rewrites f(a) to b, never b to f(a).
(= (rewrites) (((pos (eq (f a) b))) ((neg (p b))) ((neg (p (f a))))))
!(law rewrite-to-the-smaller-side
   (allows (ordered (rewrites)) superposition (0 2) ((neg (p b)))))
!(law no-rewrite-to-the-greater-side
   (forbids (ordered (rewrites)) superposition (0 1) ((neg (p (f a))))))
!(law unordered-rewrites-either-way
   (allows (unordered (rewrites)) superposition (0 1) ((neg (p (f a))))))
; In an equation the side holding the place is not below the other side:
; f(a) = a rewrites f(a) inside g(f(a)), not the smaller side f(a).
(= (sides) (((pos (eq (f a) a))) ((neg (eq (f a) (g (f a)))))))
!(law rewrite-in-the-greater-side
   (allows (ordered (sides)) superposition (0 1) ((neg (eq (f a) (g a))))))
!(law no-rewrite-in-the-smaller-side
   (forbids (ordered (sides)) superposition (0 1) ((neg (eq a (g (f a)))))))
; The equation is strictly maximal in its clause: here p(g(g(a))) is above it,
; and then a copy of it is as great as it; r is below it.
(= (buried) (((pos (eq (f a) a)) (pos (p (g (g a))))) ((neg (q (f a))))))
!(law no-rewrite-by-a-smaller-equation
   (forbids (ordered (buried)) superposition (0 1) ((neg (q a)) (pos (p (g (g a)))))))
(= (on-top) (((pos (eq (f a) a)) (pos r)) ((neg (q (f a))))))
!(law rewrite-by-the-greatest-equation
   (allows (ordered (on-top)) superposition (0 1) ((neg (q a)) (pos r))))
(= (twice-equation) (((pos (eq (f a) a)) (pos (eq (f a) a))) ((neg (q (f a))))))
!(law no-rewrite-by-a-repeated-equation
   (forbids (ordered (twice-equation)) superposition (0 1) ((neg (q a)) (pos (eq (f a) a)))))
!(law equality-factoring-of-a-repeated-equation
   (allows (ordered (twice-equation)) equality-factoring (0) ((neg (eq a a)) (pos (eq (f a) a)))))
; Resolution takes the maximal literal: q(f(a)) is above p(a).
(= (two-facts) (((pos (p a)) (pos (q (f a)))) ((neg (p a))) ((neg (q (f a))))))
!(law resolution-on-the-maximal-literal
   (allows (ordered (two-facts)) resolution (0 2) ((pos (p a)))))
!(law no-resolution-on-a-smaller-literal
   (forbids (ordered (two-facts)) resolution (0 1) ((pos (q (f a))))))
; A positive literal with a copy is not strictly maximal: factor it first.
(= (twice) (((pos (p a)) (pos (p a))) ((neg (p a)))))
!(law no-resolution-on-a-repeated-literal
   (forbids (ordered (twice)) resolution (0 1) ((pos (p a)))))
!(law factoring-of-a-repeated-literal (allows (ordered (twice)) factoring (0) ((pos (p a)))))
; Under an ordering only positive atoms are factored.
(= (two-negatives) (((neg (p $x)) (neg (p a)))))
(= (two-positives) (((pos (p $x)) (pos (p a)))))
!(law no-negative-factoring (forbids (ordered (two-negatives)) factoring (0) ((neg (p a)))))
!(law positive-factoring (allows (ordered (two-positives)) factoring (0) ((pos (p a)))))
!(law negative-factoring-of-selected-literals
   (allows (selected (two-negatives)) factoring (0) ((neg (p a)))))
; Under an ordering equations are not resolved as atoms; superposition and
; equality resolution do it.
(= (all-equal) (((pos (eq $x $y))) ((neg (eq b c)))))
!(law no-resolution-of-equations (forbids (ordered (all-equal)) resolution (0 1) ()))
!(law superposition-of-equations
   (allows (ordered (all-equal)) superposition (0 1) ((neg (eq b $y)))))
; A selected literal blocks the positive literals of its clause, and is
; itself resolved upon.
(= (guarded) (((neg r) (pos (p a))) ((neg (p a)))))
(= (guard) (((neg r) (pos (p a))) ((pos r))))
!(law resolution-on-an-unguarded-literal
   (allows (ordered (guarded)) resolution (0 1) ((neg r))))
!(law no-resolution-on-a-guarded-literal
   (forbids (ordered-selected (guarded)) resolution (0 1) ((neg r))))
!(law resolution-on-a-selected-literal
   (allows (ordered-selected (guard)) resolution (0 1) ((pos (p a)))))
!(law no-resolution-on-a-guarded-literal-without-ordering
   (forbids (selected (guarded)) resolution (0 1) ((neg r))))
!(law resolution-on-a-selected-literal-without-ordering
   (allows (selected (guard)) resolution (0 1) ((pos (p a)))))
; A negative literal below the maximum is no candidate, unless selected.
(= (small-negative) (((neg (eq a a)) (pos (p (f a))))))
(= (great-negative) (((neg (eq (f (f a)) (f (f a)))) (pos (p a)))))
!(law no-equality-resolution-below-the-maximum
   (forbids (ordered (small-negative)) equality-resolution (0) ((pos (p (f a))))))
!(law equality-resolution-of-the-maximum
   (allows (ordered (great-negative)) equality-resolution (0) ((pos (p a)))))
!(law equality-resolution-of-a-selected-literal
   (allows (ordered-selected (small-negative)) equality-resolution (0) ((pos (p (f a))))))
; Equality factoring from the greater equation only: f(a) = c is above f(a) = b.
(= (shared-side) (((pos (eq (f a) b)) (pos (eq (f a) c)))))
!(law equality-factoring-from-the-greater-equation
   (allows (ordered (shared-side)) equality-factoring (0) ((neg (eq c b)) (pos (eq (f a) b)))))
!(law no-equality-factoring-from-the-smaller-equation
   (forbids (ordered (shared-side)) equality-factoring (0) ((neg (eq b c)) (pos (eq (f a) c)))))
; Equality factoring needs the right side of the first equation not at least
; its left: a = f(a) has f(a) above a.
(= (rising) (((pos (eq a (f a))) (pos (eq a b)))))
!(law no-equality-factoring-toward-a-greater-side
   (forbids (ordered (rising)) equality-factoring (0) ((neg (eq (f a) b)) (pos (eq a b)))))
; The literal rewritten is eligible: maximal, strictly when positive, and not
; a positive literal of a clause with a selection.
(= (low-target) (((pos (eq (f a) a))) ((neg (q (f a))) (pos (p (g (g (g a))))))))
(= (high-target) (((pos (eq (f a) a))) ((neg (q (f a))) (pos r))))
!(law no-rewrite-into-a-smaller-literal
   (forbids (ordered (low-target)) superposition (0 1) ((neg (q a)) (pos (p (g (g (g a))))))))
!(law rewrite-into-the-maximal-literal
   (allows (ordered (high-target)) superposition (0 1) ((neg (q a)) (pos r))))
(= (twice-target) (((pos (eq (f a) a))) ((pos (q (f a))) (pos (q (f a))))))
(= (single-target) (((pos (eq (f a) a))) ((pos (q (f a))))))
!(law no-rewrite-into-a-repeated-literal
   (forbids (ordered (twice-target)) superposition (0 1) ((pos (q a)) (pos (q (f a))))))
!(law rewrite-into-a-single-literal
   (allows (ordered (single-target)) superposition (0 1) ((pos (q a)))))
(= (guarded-target) (((pos (eq (f a) a))) ((neg r) (pos (q (f a))))))
!(law rewrite-into-an-unguarded-literal
   (allows (ordered (guarded-target)) superposition (0 1) ((pos (q a)) (neg r))))
!(law no-rewrite-into-a-guarded-literal
   (forbids (ordered-selected (guarded-target)) superposition (0 1) ((pos (q a)) (neg r))))
!(law rewrite-into-a-selected-literal
   (allows (ordered-selected (high-target)) superposition (0 1) ((neg (q a)) (pos r))))
; A negative literal is above a positive one with the same greatest term:
; f(a) != a is above f(a) = b, which then rewrites nothing; a != a is not.
(= (negative-above) (((neg (eq (f a) a)) (pos (eq (f a) b))) ((pos (p (f a))))))
(= (positive-above) (((neg (eq a a)) (pos (eq (f a) b))) ((pos (p (f a))))))
!(law negative-literal-above-a-positive-one
   (forbids (ordered (negative-above)) superposition (0 1) ((pos (p b)) (neg (eq (f a) a)))))
!(law positive-literal-above-a-smaller-negative-one
   (allows (ordered (positive-above)) superposition (0 1) ((pos (p b)) (neg (eq a a)))))
; A rewrite may start at a variable, in every calculus, unless its right side
; is at least the term it replaces.
(= (all-a) (((pos (eq $x a))) ((neg (eq b c)))))
(= (all-f) (((pos (eq $x (f $x)))) ((neg (q b)))))
!(law rewrite-from-a-variable
   (allows (ordered (all-a)) superposition (0 1) ((neg (eq b a)))))
!(law rewrite-from-a-variable-unordered
   (allows (unordered (all-a)) superposition (0 1) ((neg (eq b a)))))
!(law no-rewrite-from-a-variable-to-a-greater-term
   (forbids (ordered (all-f)) superposition (0 1) ((neg (q (f b))))))
; The judge takes the clause the rule gives and nothing else, under an
; ordering too: not an instance of it, nor one more general, nor one with
; another literal or a sign turned; the calculus generates none of them.
(= (open) (((pos (eq (g $x) (f $x)))) ((neg (q (f $y) $y)))))
!(law ordered-clause-with-a-variable
   (allows (ordered (open)) superposition (0 1) ((neg (q (g $u) $u)))))
!(law ordered-instance-is-no-step
   (let $kb (ordered (open))
     (if (== (judged $kb superposition (0 1) ((neg (q (g a) a)))) miss)
         (== (generates $kb superposition (0 1) ((neg (q (g a) a)))) miss)
         False)))
!(law ordered-more-general-is-no-step
   (let $kb (ordered (open))
     (if (== (judged $kb superposition (0 1) ((neg (q (g $u) $w)))) miss)
         (== (generates $kb superposition (0 1) ((neg (q (g $u) $w)))) miss)
         False)))
!(law ordered-extra-literal-is-no-step
   (let $kb (ordered (open))
     (if (== (judged $kb superposition (0 1) ((neg (q (g $u) $u)) (pos r))) miss)
         (== (generates $kb superposition (0 1) ((neg (q (g $u) $u)) (pos r))) miss)
         False)))
!(law ordered-turned-sign-is-no-step
   (let $kb (ordered (open))
     (if (== (judged $kb superposition (0 1) ((pos (q (g $u) $u)))) miss)
         (== (generates $kb superposition (0 1) ((pos (q (g $u) $u)))) miss)
         False)))
!(law ordered-order-of-literals-is-free
   (allows (ordered (high-target)) superposition (0 1) ((pos r) (neg (q a)))))

; ------------------------------------------------------------- clauses --
; Clauses are data under every calculus: an operation is a term like any other.
!(law ordered-operation-is-a-term
   (== (gc:prove-with (lightest kbo none) (((pos (p (+ 1 2)))) ((neg (p 3)))) 20) saturated))
!(law selected-operation-term-unifies
   (case (gc:prove-with (lightest kbo negative) (((pos (p (+ $x 2)))) ((neg (p (+ 1 2))))) 20)
     (((refuted $steps) True) ($other False))))

; ------------------------------------------------------------ refutations --
; Under each calculus every unsatisfiable problem is refuted, by steps the
; unrestricted rules accept, and no satisfiable twin is refuted.
(= (kbo) (lightest kbo none))
(= (kbo-negative) (lightest kbo negative))
(= (negative) (lightest none negative))
(= (renaming) (((pos (p $x $x))) ((neg (p $x $y)) (pos (p (f $x) $y))) ((neg (p (f (f $x)) $x)))))
(= (renaming-twin)
   (((pos (p $x $x))) ((neg (p $x $y)) (pos (p (f $x) $y))) ((neg (p (f (f $x)) (g $x))))))
(= (factoring) (((pos (p $x)) (pos (p $y))) ((neg (p a)) (neg (p b)))))
(= (factoring-twin) (((pos (p $x)) (pos (q $y))) ((neg (p a)) (neg (q b)))))
(= (merging) (((pos p) (pos q)) ((neg p) (pos q)) ((pos p) (neg q)) ((neg p) (neg q))))
(= (merging-twin) (((pos p) (pos q)) ((neg p) (pos q)) ((pos p) (neg q))))
(= (occurs-check) (((pos (p $x $x))) ((neg (p $y (f $y))))))
(= (transitivity) (((pos (eq a b))) ((pos (eq b c))) ((neg (eq a c)))))
(= (transitivity-twin) (((pos (eq a b))) ((pos (eq c d))) ((neg (eq a c)))))
(= (congruence) (((pos (eq a b))) ((neg (eq (f a) (f b))))))
(= (congruence-twin) (((pos (eq (f a) (f b)))) ((neg (eq a b)))))
(= (into-a-longer-clause)
   (((pos (eq (f $x) (g $x)))) ((neg (q (f a))) (pos r)) ((pos (q (g a)))) ((neg r))))
(= (into-a-longer-clause-twin)
   (((pos (eq (f $x) (g $x)))) ((neg (q (f a))) (pos r)) ((pos (q (g a))))))
(= (from-a-longer-clause)
   (((pos (eq a b)) (pos (eq c d))) ((pos (p a))) ((neg (p b))) ((pos (p c))) ((neg (p d)))))
(= (from-a-longer-clause-twin)
   (((pos (eq a b)) (pos (eq c d))) ((pos (p a))) ((neg (p b))) ((pos (p c)))))
; Commutativity: p(f(Z,c)) must become p(f(c,Z)), whose sides are
; incomparable; f(c,a), the goal's term, is below f(a,c) and is not
; rewritten.  A rewrite that needs LEFT above RIGHT finds no proof.
(= (commutativity) (((pos (eq (f $x $y) (f $y $x)))) ((pos (p (f $z c)))) ((neg (p (f c a))))))
(= (commutativity-twin) (((pos (eq (f $x $y) (f $y $x)))) ((pos (p (f $z c)))) ((neg (p (f a b))))))
(= (all-equal-twin) (((pos (eq (f $x) a))) ((neg (eq b c)))))
; Every element equals a, so b equals c; the twin says it of f's values only.
; Each calculus refutes the first and not the second, with either strategy.
(= (all-a-pred) (((pos (eq $x a))) ((pos (p b))) ((neg (p c)))))
(= (all-a-pred-twin) (((pos (eq (f $x) a))) ((pos (p b))) ((neg (p c)))))
!(law kbo-all-a-pred (refutes (lightest kbo none) 60 (all-a-pred)))
!(law kbo-all-a-pred-twin (saturates (lightest kbo none) 60 (all-a-pred-twin)))
!(law kbo-oldest-all-a-pred (refutes (oldest kbo none) 60 (all-a-pred)))
!(law kbo-oldest-all-a-pred-twin (saturates (oldest kbo none) 60 (all-a-pred-twin)))
!(law kbo-negative-all-a-pred (refutes (lightest kbo negative) 60 (all-a-pred)))
!(law kbo-negative-all-a-pred-twin (saturates (lightest kbo negative) 60 (all-a-pred-twin)))
!(law kbo-negative-oldest-all-a-pred (refutes (oldest kbo negative) 60 (all-a-pred)))
!(law kbo-negative-oldest-all-a-pred-twin
   (saturates (oldest kbo negative) 60 (all-a-pred-twin)))
!(law negative-all-a-pred (refutes (lightest none negative) 60 (all-a-pred)))
!(law negative-all-a-pred-twin (saturates (lightest none negative) 60 (all-a-pred-twin)))
!(law negative-oldest-all-a-pred (refutes (oldest none negative) 60 (all-a-pred)))
!(law negative-oldest-all-a-pred-twin
   (saturates (oldest none negative) 60 (all-a-pred-twin)))
!(law unordered-all-a-pred (refutes (lightest none none) 60 (all-a-pred)))
!(law unordered-all-a-pred-twin (saturates (lightest none none) 60 (all-a-pred-twin)))
; Without rewrites from a variable side no calculus is complete: no proof of
; all-a-pred, and no claim about either problem.
!(law restricted-all-a-pred (exhausts (lightest none none no-variable-rewrites) 60 (all-a-pred)))
!(law restricted-all-a-pred-twin
   (exhausts (lightest none none no-variable-rewrites) 60 (all-a-pred-twin)))
!(law restricted-kbo-all-a-pred
   (exhausts (lightest kbo negative no-variable-rewrites) 60 (all-a-pred)))
!(law restricted-kbo-all-a-pred-twin
   (exhausts (oldest kbo negative no-variable-rewrites) 60 (all-a-pred-twin)))
!(law restricted-kbo-commutativity
   (refutes (lightest kbo negative no-variable-rewrites) 60 (commutativity)))
; The default policy refutes and saturates as the complete ordered one does.
!(law default-all-a-pred (refutes-by-default 60 (all-a-pred)))
!(law default-all-a-pred-twin (== (verdict-by-default 60 (all-a-pred-twin)) saturated))

!(law kbo-renaming (refutes (kbo) 60 (renaming)))
!(law kbo-renaming-twin (runs-out (kbo) 8 (renaming-twin)))
!(law kbo-factoring (refutes (kbo) 60 (factoring)))
!(law kbo-factoring-twin (saturates (kbo) 60 (factoring-twin)))
!(law kbo-merging (refutes (kbo) 80 (merging)))
!(law kbo-merging-twin (saturates (kbo) 80 (merging-twin)))
!(law kbo-occurs-check (saturates (kbo) 20 (occurs-check)))
!(law kbo-transitivity (refutes (kbo) 60 (transitivity)))
!(law kbo-transitivity-twin (saturates (kbo) 60 (transitivity-twin)))
!(law kbo-congruence (refutes (kbo) 60 (congruence)))
!(law kbo-congruence-twin (saturates (kbo) 60 (congruence-twin)))
!(law kbo-into-a-longer-clause (refutes (kbo) 80 (into-a-longer-clause)))
!(law kbo-into-a-longer-clause-twin (saturates (kbo) 80 (into-a-longer-clause-twin)))
!(law kbo-from-a-longer-clause (refutes (kbo) 120 (from-a-longer-clause)))
!(law kbo-from-a-longer-clause-twin (saturates (kbo) 120 (from-a-longer-clause-twin)))
!(law kbo-commutativity (refutes (kbo) 60 (commutativity)))
!(law kbo-commutativity-twin (saturates (kbo) 60 (commutativity-twin)))
!(law kbo-all-a (refutes (kbo) 60 (all-a)))
!(law kbo-all-equal (refutes (kbo) 60 (all-equal)))
!(law kbo-all-equal-twin (saturates (kbo) 60 (all-equal-twin)))
!(law kbo-oldest-commutativity (refutes (oldest kbo none) 60 (commutativity)))

!(law kbo-negative-renaming (refutes (kbo-negative) 60 (renaming)))
!(law kbo-negative-renaming-twin (runs-out (kbo-negative) 8 (renaming-twin)))
!(law kbo-negative-factoring (refutes (kbo-negative) 60 (factoring)))
!(law kbo-negative-factoring-twin (saturates (kbo-negative) 60 (factoring-twin)))
!(law kbo-negative-merging (refutes (kbo-negative) 80 (merging)))
!(law kbo-negative-merging-twin (saturates (kbo-negative) 80 (merging-twin)))
!(law kbo-negative-occurs-check (saturates (kbo-negative) 20 (occurs-check)))
!(law kbo-negative-transitivity (refutes (kbo-negative) 60 (transitivity)))
!(law kbo-negative-transitivity-twin (saturates (kbo-negative) 60 (transitivity-twin)))
!(law kbo-negative-congruence (refutes (kbo-negative) 60 (congruence)))
!(law kbo-negative-congruence-twin (saturates (kbo-negative) 60 (congruence-twin)))
!(law kbo-negative-into-a-longer-clause (refutes (kbo-negative) 80 (into-a-longer-clause)))
!(law kbo-negative-into-a-longer-clause-twin
   (saturates (kbo-negative) 80 (into-a-longer-clause-twin)))
!(law kbo-negative-from-a-longer-clause (refutes (kbo-negative) 120 (from-a-longer-clause)))
!(law kbo-negative-from-a-longer-clause-twin
   (saturates (kbo-negative) 120 (from-a-longer-clause-twin)))
!(law kbo-negative-commutativity (refutes (kbo-negative) 60 (commutativity)))
!(law kbo-negative-commutativity-twin (saturates (kbo-negative) 60 (commutativity-twin)))
!(law kbo-negative-all-a (refutes (kbo-negative) 60 (all-a)))
!(law kbo-negative-all-equal (refutes (kbo-negative) 60 (all-equal)))
!(law kbo-negative-all-equal-twin (saturates (kbo-negative) 60 (all-equal-twin)))

!(law negative-renaming (refutes (negative) 60 (renaming)))
!(law negative-factoring (refutes (negative) 60 (factoring)))
!(law negative-merging (refutes (negative) 80 (merging)))
!(law negative-merging-twin (saturates (negative) 80 (merging-twin)))
!(law negative-into-a-longer-clause (refutes (negative) 80 (into-a-longer-clause)))
!(law negative-from-a-longer-clause (refutes (negative) 120 (from-a-longer-clause)))

; The problem files of given_clause_tptp and four more, read by lib_tptp.
(= (problem $name) (gct:clauses (str:concat "tests/atp/problems/" (str:concat $name ".p"))))
!(law file-kbo-superposition-unit (refutes (kbo) 60 (problem "superposition_unit")))
!(law file-kbo-superposition-unit-twin
   (saturates (kbo) 60 (problem "superposition_unit_satisfiable")))
!(law file-kbo-renaming (refutes (kbo) 60 (problem "renaming_two_steps")))
!(law file-kbo-renaming-twin (runs-out (kbo) 8 (problem "renaming_two_steps_satisfiable")))
!(law file-kbo-factoring (refutes (kbo) 60 (problem "factoring_two_clauses")))
!(law file-kbo-factoring-twin
   (saturates (kbo) 60 (problem "factoring_two_clauses_satisfiable")))
!(law file-kbo-merging (refutes (kbo) 80 (problem "merging_ground_four")))
!(law file-kbo-merging-twin (saturates (kbo) 80 (problem "merging_ground_three_satisfiable")))
!(law file-kbo-transitivity (refutes (kbo) 60 (problem "equality_transitivity")))
!(law file-kbo-transitivity-twin
   (saturates (kbo) 60 (problem "equality_transitivity_satisfiable")))
!(law file-kbo-commutativity (refutes (kbo) 60 (problem "commutativity_rewrite")))
!(law file-kbo-commutativity-twin
   (saturates (kbo) 60 (problem "commutativity_rewrite_satisfiable")))
!(law file-kbo-rewrite-from-a-variable (refutes (kbo) 60 (problem "rewrite_from_variable")))
!(law file-kbo-rewrite-from-a-variable-twin
   (saturates (kbo) 60 (problem "rewrite_from_variable_satisfiable")))
!(law file-kbo-negative-renaming (refutes (kbo-negative) 60 (problem "renaming_two_steps")))
!(law file-kbo-negative-merging (refutes (kbo-negative) 80 (problem "merging_ground_four")))
!(law file-kbo-negative-commutativity (refutes (kbo-negative) 60 (problem "commutativity_rewrite")))
!(law file-kbo-negative-rewrite-from-a-variable
   (refutes (kbo-negative) 60 (problem "rewrite_from_variable")))
; A fof problem: lib_tptp negates the conjecture and clausifies it.
(= (syllogism) (gct:clauses "tests/langdef/tptp/resolution_clausification_v1/syllogism.p"))
!(law file-kbo-syllogism (refutes (kbo) 400 (syllogism)))
!(law file-kbo-negative-syllogism (refutes (kbo-negative) 400 (syllogism)))
