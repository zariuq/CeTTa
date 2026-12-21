; Laws of the given-clause prover of examples/atp/given_clause.metta, with
; (ordering none) and (selection none), and of the clauses it takes.
; Each law prints one (pass NAME) or (fail NAME); the gate checks that every
; law of this file passes exactly once.
; Every refutation problem below is a small TPTP problem whose status E and
; Vampire agree on; each unsatisfiable one has a satisfiable twin that must
; not be refuted.

!(import! &self ../../examples/atp/given_clause.metta)

; A law holds when its body answers True, and only then.
(= (law $name $holds)
   (if (== $holds True) (println! (pass $name)) (println! (fail $name))))

; A run is refuted only when its proof ends in the empty clause and every
; step that is not an input holds. A passive set emptied under an incomplete
; policy, a saturated set and a search cut short have distinct verdicts.
(= (verdict $strategy $fuel $clauses) (verdict-with ($strategy none none) $fuel $clauses))
(= (verdict-with $policy $fuel $clauses)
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
(= (refutes $strategy $fuel $clauses) (== (verdict $strategy $fuel $clauses) refuted))
(= (saturates $strategy $fuel $clauses) (== (verdict $strategy $fuel $clauses) saturated))
(= (refused $answer) (case $answer (((Refused $why) True) ($other False))))
(= (count $list) (size-atom $list))
; A space of the unrestricted calculus, and the judge on a clause as written.
(= (start $clauses) (gc:start-with (oldest none none) $clauses))
(= (judged $kb $rule $parents $clause) (gc:holds $kb $rule $parents (gc:clause $clause)))

; Compare whole bags of inference occurrences. The reference enumerates
; active parents first, even when none of their literals can participate.
(= (scan $kb $g)
   (let (By $rule $c) (gc:unary $kb $g) (New $rule ($g) $c)))
(= (scan $kb $g)
   (match $kb (active $d)
      (let (By $rule $c) (gc:binary $kb $g $d) (New $rule ($g $d) $c))))
(= (scan $kb $g)
   (match $kb (active $d)
      (let (By $rule $c) (gc:binary $kb $d $g) (New $rule ($d $g) $c))))
(= (erase-variant $v $ys)
   (if (== $ys ()) absent
       (let ($y $tail) (decons-atom $ys)
         (if (=alpha $v $y) (Found $tail)
             (case (erase-variant $v $tail)
                (((Found $rest) (Found (cons-atom $y $rest)))
                 (absent absent)))))))
(= (same-bag $xs $ys)
   (if (== $xs ()) (== $ys ())
       (let ($x $tail) (decons-atom $xs)
         (case (erase-variant $x $ys)
           (((Found $left) (same-bag $tail $left))
            (absent False))))))
(= (joined $policy $inputs $active $g)
   (let* (($kb (gc:start-with $policy $inputs))
          ($_given (collapse (let* (($id (superpose $active))
                                    ($w (match $kb (passive $id $weight) $weight))
                                    ($_remove (remove-atom $kb (passive $id $w))))
                              (add-atom $kb (active $id)))))
          ($seen (collapse (gc:infer $kb $g)))
          ($ref (collapse (scan $kb $g))))
      (and (not (== $ref ())) (same-bag $seen $ref))))

!(law active-joins-repeated
   (joined (oldest none none)
     (((pos (p $x)) (pos (p $x)) (neg (q $x)))
      ((neg (p a))) ((pos (q a))) ((neg (p (f $x)))) ((neg (p b))))
     (0 1 2 3) 0))
!(law active-joins-superposition
   (joined (oldest none none)
     (((pos (eq (f $x) (g $x)))) ((neg (p (f a) (f a))))
      ((pos (eq (g $z) (f $z)))) ((pos (eq (f b) c))))
     (0 1 2) 0))
!(law active-joins-ordered
   (joined (lightest kbo negative)
     (((pos (eq (f $x) $x))) ((neg (p (f a)))) ((pos (p (f a)))) ((pos (p (f b)))))
     (0 1) 1))
!(law active-joins-self
   (joined (oldest none none)
     (((neg (p $x)) (pos (p (f $x))))) (0) 0))
!(law variant-backtracks
   (let* (($x1 (gc:clause ((pos (p $x)) (pos (p $y)) (pos (q $x)))))
          ($x2 (gc:clause ((pos (p $a)) (pos (q $b)) (pos (p $b))))))
     (== (gc:same-clause $x1 $x2) hit)))
!(law variant-shared-across-positions
   (let* (($x1 (gc:clause ((pos (p $x)) (pos (p $y)) (pos (q $x)))))
          ($x2 (gc:clause ((pos (p $a)) (pos (q $b)) (pos (p $a))))))
     (== (gc:same-clause $x1 $x2) miss)))

; ------------------------------------------- resolution and factoring --
; A clause is used twice, the second time on its own descendant.
!(law renaming (refutes lightest 60
   (((pos (p $x $x))) ((neg (p $x $y)) (pos (p (f $x) $y))) ((neg (p (f (f $x)) $x))))))
!(law renaming-oldest (refutes oldest 60
   (((pos (p $x $x))) ((neg (p $x $y)) (pos (p (f $x) $y))) ((neg (p (f (f $x)) $x))))))
; A bounded prefix of this search is inconclusive.
!(law renaming-twin (== (verdict lightest 8
   (((pos (p $x $x))) ((neg (p $x $y)) (pos (p (f $x) $y))) ((neg (p (f (f $x)) (g $x))))))
   out-of-fuel))
; Zero fuel gives no permission to search.
!(law no-fuel-no-search
   (== (gc:prove-with (lightest none none) (((pos (p a))) ((neg (p a)))) 0) out-of-fuel))
!(law two-rounds-refute
   (case (gc:prove-with (lightest none none) (((pos (p a))) ((neg (p a)))) 2)
     (((refuted $steps) True) ($other False))))
!(law factoring (refutes lightest 60
   (((pos (p $x)) (pos (p $y))) ((neg (p a)) (neg (p b))))))
!(law factoring-twin (saturates lightest 60
   (((pos (p $x)) (pos (q $y))) ((neg (p a)) (neg (q b))))))
!(law merging (refutes lightest 80
   (((pos p) (pos q)) ((neg p) (pos q)) ((pos p) (neg q)) ((neg p) (neg q)))))
!(law merging-twin (saturates lightest 80
   (((pos p) (pos q)) ((neg p) (pos q)) ((pos p) (neg q)))))
!(law contradictory-axioms (refutes lightest 20
   (((pos (p a))) ((neg (p a))) ((pos (q a))))))
!(law consistent-axioms (saturates lightest 20
   (((pos (p a))) ((neg (p b))) ((pos (q a))))))
!(law occurs-check (saturates lightest 20
   (((pos (p $x $x))) ((neg (p $y (f $y)))))))

; ------------------------------------------------------------ equality --
!(law reflexivity (refutes lightest 20 (((neg (eq a a))))))
!(law distinct-constants (saturates lightest 20 (((neg (eq a b))))))
!(law resolution-with-a-variable (refutes lightest 20 (((neg (eq $x a))))))
!(law resolution-with-a-variable-twin (saturates lightest 20 (((neg (eq (f $x) a))))))
!(law symmetry (refutes lightest 40 (((pos (eq a b))) ((neg (eq b a))))))
!(law symmetry-twin (saturates lightest 40 (((pos (eq a b))) ((neg (eq b c))))))
!(law transitivity (refutes lightest 60
   (((pos (eq a b))) ((pos (eq b c))) ((neg (eq a c))))))
!(law transitivity-twin (saturates lightest 60
   (((pos (eq a b))) ((pos (eq c d))) ((neg (eq a c))))))
!(law congruence (refutes lightest 60 (((pos (eq a b))) ((neg (eq (f a) (f b)))))))
!(law congruence-twin (saturates lightest 60 (((pos (eq (f a) (f b)))) ((neg (eq a b))))))
!(law paramodulation (refutes lightest 60 (((pos (eq a b))) ((pos (p a))) ((neg (p b))))))
!(law paramodulation-twin (saturates lightest 60 (((pos (eq a b))) ((pos (p a))) ((neg (p c))))))
!(law unit-superposition (refutes lightest 60
   (((pos (eq (f $x) (g $x)))) ((pos (q (g a)))) ((neg (q (f a)))))))
!(law unit-superposition-twin (saturates lightest 60
   (((pos (eq (f $x) (g $x)))) ((pos (q (h a)))) ((neg (q (f a)))))))
!(law superposition-into-a-longer-clause (refutes lightest 80
   (((pos (eq (f $x) (g $x)))) ((neg (q (f a))) (pos r)) ((pos (q (g a)))) ((neg r)))))
!(law superposition-into-a-longer-clause-twin (saturates lightest 80
   (((pos (eq (f $x) (g $x)))) ((neg (q (f a))) (pos r)) ((pos (q (g a)))))))
!(law superposition-from-a-longer-clause (refutes lightest 120
   (((pos (eq a b)) (pos (eq c d))) ((pos (p a))) ((neg (p b))) ((pos (p c))) ((neg (p d))))))
; An unrestricted search may saturate before the bound. Refusal,
; incomplete-policy exhaustion and malformed results remain failures.
!(law superposition-from-a-longer-clause-twin
   (case (verdict lightest 20
           (((pos (eq a b)) (pos (eq c d))) ((pos (p a))) ((neg (p b))) ((pos (p c)))))
     ((saturated True) (out-of-fuel True) ($other False))))
; Every element equals a, so b equals c: the rewrite starts at the variable
; side of X = a.  The twin says this only of the values of f.
(= (all-a) (((pos (eq $x a))) ((pos (p b))) ((neg (p c)))))
(= (all-a-twin) (((pos (eq (f $x) a))) ((pos (p b))) ((neg (p c)))))
!(law all-a (refutes lightest 60 (all-a)))
!(law all-a-oldest (refutes oldest 60 (all-a)))
!(law all-a-twin (saturates lightest 60 (all-a-twin)))
!(law all-a-twin-oldest (saturates oldest 60 (all-a-twin)))
; Without rewrites from a variable side the calculus is incomplete: it finds
; no proof of all-a, and claims nothing of either problem; its proofs hold.
(= (no-variable-rewrites) (lightest none none no-variable-rewrites))
!(law all-a-exhausted (== (verdict-with (no-variable-rewrites) 60 (all-a)) exhausted))
!(law all-a-twin-exhausted (== (verdict-with (no-variable-rewrites) 60 (all-a-twin)) exhausted))
!(law restricted-transitivity
   (== (verdict-with (no-variable-rewrites) 60 (((pos (eq a b))) ((pos (eq b c))) ((neg (eq a c)))))
       refuted))

; --------------------------------------------------------- single steps --
; Clauses are numbered in the order given, from 0.
(= (two) (start (((pos (eq (f $x) (g $x)))) ((neg (q (f a) (f a)))))))
; One step rewrites one place: two children, and the clause with both places
; rewritten is not a step.
!(law one-place-per-step
   (let $kb (two)
     (let $children (collapse (gc:binary $kb 0 1)) (== (count $children) 2))))
!(law first-place (== (judged (two) superposition (0 1) ((neg (q (g a) (f a))))) hit))
!(law second-place (== (judged (two) superposition (0 1) ((neg (q (f a) (g a))))) hit))
!(law both-places-is-no-step (== (judged (two) superposition (0 1) ((neg (q (g a) (g a))))) miss))
!(law forged-clause (== (judged (two) superposition (0 1) ((neg (q (h a) (f a))))) miss))
!(law more-general-clause (== (judged (two) superposition (0 1) ((neg (q (g $z) (f a))))) miss))
!(law wrong-rule (== (judged (two) resolution (0 1) ((neg (q (g a) (f a))))) miss))
!(law wrong-parents (== (judged (two) superposition (1 0) ((neg (q (g a) (f a))))) miss))
; The judge takes the clause the rule gives and nothing else: not an instance
; of it, nor a clause more general, with another literal, without one, or
; with a sign turned.
(= (open) (start (((pos (eq (f $x) (g $x)))) ((neg (q (f $y) $y))))))
!(law clause-with-a-variable (== (judged (open) superposition (0 1) ((neg (q (g $u) $u)))) hit))
!(law instance-is-no-step (== (judged (open) superposition (0 1) ((neg (q (g a) a)))) miss))
!(law more-general-is-no-step (== (judged (open) superposition (0 1) ((neg (q (g $u) $w)))) miss))
!(law extra-literal-is-no-step
   (== (judged (open) superposition (0 1) ((neg (q (g $u) $u)) (pos r))) miss))
!(law repeated-literal-is-no-step
   (== (judged (open) superposition (0 1) ((neg (q (g $u) $u)) (neg (q (g $u) $u)))) miss))
!(law empty-clause-is-no-step (== (judged (open) superposition (0 1) ()) miss))
!(law turned-sign-is-no-step (== (judged (open) superposition (0 1) ((pos (q (g $u) $u)))) miss))
; No rewrite at a variable; a rewrite may start at one, and end at one.
!(law no-rewrite-at-a-variable
   (let $kb (start (((pos (eq (f $x) (g $x)))) ((neg (q $y)))))
     (let $children (collapse (gc:binary $kb 0 1)) (== $children ()))))
!(law rewrite-at-a-subterm
   (let $kb (start (((pos (eq (f $x) (g $x)))) ((neg (q (f $y))))))
     (let $children (collapse (gc:binary $kb 0 1)) (== (count $children) 1))))
!(law rewrite-from-a-variable
   (let $kb (start (((pos (eq $x a))) ((neg (q b)))))
     (== (judged $kb superposition (0 1) ((neg (q a)))) hit)))
!(law rewrite-toward-a-variable
   (let $kb (start (((pos (eq $x a))) ((neg (q a)))))
     (== (judged $kb superposition (0 1) ((neg (q $z)))) hit)))
; The other rules, each with a clause that is and one that is not its conclusion.
!(law resolution-step
   (let $kb (start (((pos (p $x)) (pos (r $x))) ((neg (p a)) (pos s))))
     (== (judged $kb resolution (0 1) ((pos (r a)) (pos s))) hit)))
!(law resolution-in-any-order
   (let $kb (start (((pos (p $x)) (pos (r $x))) ((neg (p a)) (pos s))))
     (== (judged $kb resolution (0 1) ((pos s) (pos (r a)))) hit)))
!(law resolution-keeps-every-other-literal
   (let $kb (start (((pos (p $x)) (pos (r $x))) ((neg (p a)) (pos s))))
     (== (judged $kb resolution (0 1) ((pos (r a)))) miss)))
; Superposition keeps the other literals of both parents.
(= (longer) (start (((pos (eq a b)) (pos s)) ((pos (p a)) (pos t)))))
!(law superposition-keeps-both-rests
   (== (judged (longer) superposition (0 1) ((pos (p b)) (pos s) (pos t))) hit))
!(law superposition-in-any-order
   (== (judged (longer) superposition (0 1) ((pos t) (pos s) (pos (p b)))) hit))
!(law superposition-without-a-rest-is-no-step
   (== (judged (longer) superposition (0 1) ((pos (p b)) (pos t))) miss))
!(law factoring-step
   (let $kb (start (((pos (p $x)) (pos (p a)) (neg (r $x)))))
     (== (judged $kb factoring (0) ((pos (p a)) (neg (r a)))) hit)))
!(law factoring-of-equal-literals
   (let $kb (start (((pos (p a)) (pos (p a)) (neg r))))
     (let $children (collapse (gc:unary $kb 0)) (== (count $children) 2))))
!(law factoring-needs-equal-literals
   (let $kb (start (((pos (p b)) (pos (p a)) (neg r))))
     (let $children (collapse (gc:unary $kb 0)) (== $children ()))))
!(law equality-resolution-step
   (let $kb (start (((neg (eq (g $x) (g a))) (pos (s $x)))))
     (== (judged $kb equality-resolution (0) ((pos (s a)))) hit)))
!(law equality-resolution-needs-unifiable-sides
   (let $kb (start (((neg (eq (g $x) (h a))) (pos (s $x)))))
     (== (judged $kb equality-resolution (0) ((pos (s a)))) miss)))
!(law equality-factoring-step
   (let $kb (start (((pos (eq a b)) (pos (eq a c)))))
     (== (judged $kb equality-factoring (0) ((neg (eq b c)) (pos (eq a c)))) hit)))
!(law equality-factoring-in-any-order
   (let $kb (start (((pos (eq a b)) (pos (eq a c)))))
     (== (judged $kb equality-factoring (0) ((pos (eq a c)) (neg (eq b c)))) hit)))
!(law equality-factoring-keeps-the-disequation
   (let $kb (start (((pos (eq a b)) (pos (eq a c)))))
     (== (judged $kb equality-factoring (0) ((pos (eq a c)))) miss)))

; ---------------------------------------------------------------- proofs --
; The empty clause must follow from the inputs. Check the inference
; and its parents without specifying which derivation search has to find.
(= (recorded-step $kb (Step $id $rule $parents $clause))
   (let $record (collapse (match $kb (, (step $id $rule $parents) (clause $id $original))
                                     (=alpha $original $clause)))
     (== $record (True))))
(= (parents-present $parents $steps)
   (if (== $parents ()) True
     (let ($p $rest) (decons-atom $parents)
       (if (== (collapse (let (Step $p $rule $ps $clause) (superpose $steps) found)) ())
           False (parents-present $rest $steps)))))
!(law unit-refutation
   (let $kb (start (((pos (eq (f $x) (g $x)))) ((pos (q (g a)))) ((neg (q (f a))))))
     (let (refuted $roots) (gc:run $kb 60)
       (let $root (car-atom $roots)
         (let $steps (collapse (gc:proof $kb $root))
           (if (proof-holds $kb $root $steps)
               (foldl-atom $steps True $ok $step
                 (let (Step $id $r $ps $c) $step
                   (if $ok (if (recorded-step $kb $step) (parents-present $ps $steps) False) False)))
               False))))))
; A kept clause is not kept twice.
!(law variants-are-dropped
   (let $kb (start (((pos (p $x))) ((pos (p $y))) ((pos (p a)))))
     (let $kept (collapse (match $kb (clause $i $c) $i)) (== (count $kept) 2))))
; The two strategies choose differently: the first clause is the heavier.
(= (first-given $strategy)
   (let $kb (gc:start-with ($strategy none none) (((pos (p (f (f a))))) ((pos q))))
     (gc:round $kb)))
!(law oldest-takes-the-first (== (first-given oldest) (given 0)))
!(law lightest-takes-the-smaller (== (first-given lightest) (given 1)))

; ------------------------------------------------------------- clauses --
; Clauses are data: the prover never evaluates them, whatever the program
; defines, and every language mode gives the same answer.  Only what is not
; a list of literals is refused.
(= (pair-of $x) (Pair $x $x))
(= (two-clauses) (((pos (p a))) ((neg (p a)))))
(= (m a) b)
(= zz 7)
(= (kept) here)
(: outcome (-> Atom Atom Atom %Undefined%))
(= (outcome $strategy $clauses $fuel)
   (case (gc:prove-with ($strategy none none) $clauses $fuel)
     (((refuted $steps) refuted) ($other $other))))
; The judged verdict of clauses as written, under the default policy.
(: written-verdict (-> Atom Atom %Undefined%))
(= (written-verdict $clauses $fuel)
   (let $kb (gc:start lightest $clauses)
     (case (gc:run $kb $fuel)
       (((refuted $e)
         (let ($first $more) (decons-atom $e)
           (let $steps (collapse (gc:proof $kb $first))
             (if (proof-holds $kb $first $steps) refuted unjudged))))
        ($other $other)))))
!(law operation-is-a-term (== (outcome lightest (((pos (p (+ 1 2)))) ((neg (p 3)))) 20) saturated))
!(law operation-term-refutes
   (== (outcome lightest (((pos (p (+ 1 2)))) ((neg (p (+ 1 2))))) 20) refuted))
!(law open-operation-is-a-term
   (== (outcome lightest (((pos (p (+ $x 2)))) ((neg (p (+ 1 2))))) 20) refuted))
!(law function-is-a-term
   (== (outcome lightest (((pos (p (pair-of a)))) ((neg (p (Pair a a))))) 20) saturated))
!(law function-term-refutes
   (== (outcome lightest (((pos (p (pair-of a)))) ((neg (p (pair-of a))))) 20) refuted))
!(law bare-function-symbol (== (outcome lightest (((pos (p m))) ((neg (p b)))) 20) saturated))
!(law symbol-with-a-value (== (outcome lightest (((pos (p zz))) ((neg (p 7)))) 20) saturated))
!(law call-as-an-atom (== (outcome lightest (((pos (m a))) ((neg b))) 20) saturated))
; The clauses are first-order: a variable or an expression at the head of a
; term or an atom is refused, the clause named.  The same problem with an
; argument in its place, r(m), ~r(F) | p(ap(F,a)), ~p(ap(m,a)), is the
; applicative encoding E finds unsatisfiable; with ap(n,a) it is satisfiable.
!(law variable-head-refused
   (== (gc:prove lightest (((pos (r m))) ((neg (r $f)) (pos (p ($f a)))) ((neg (p (m a))))) 20)
       (Refused (not-first-order 1))))
!(law variable-head-in-the-goal-refused
   (== (gc:prove lightest (((pos (p (m a)))) ((neg (p ($f a))))) 20) (Refused (not-first-order 1))))
!(law expression-head-refused
   (== (gc:prove lightest (((pos (p ((f a) b)))) ((neg (p (g b))))) 20) (Refused (not-first-order 0))))
!(law variable-predicate-refused
   (== (gc:prove lightest (((pos (p a))) ((neg ($q a)))) 20) (Refused (not-first-order 1))))
!(law deep-variable-head-refused
   (== (gc:prove lightest (((pos (p a))) ((pos (q (g (h ($f b))))))) 20) (Refused (not-first-order 1))))
!(law variable-head-in-an-equation-refused
   (== (gc:prove lightest (((pos (eq (g a) ($f b))))) 20) (Refused (not-first-order 0))))
!(law function-as-an-argument-refutes
   (== (written-verdict (((pos (r m))) ((neg (r $f)) (pos (p (ap $f a)))) ((neg (p (ap m a))))) 20)
       refuted))
!(law function-as-an-argument-twin
   (== (written-verdict (((pos (r m))) ((neg (r $f)) (pos (p (ap $f a)))) ((neg (p (ap n a))))) 20)
       saturated))
; A list of arguments is data too, though (m a) computes.
!(law argument-list-stays-data (== (outcome lightest (((pos (p m a))) ((neg (p b)))) 20) saturated))
; Reading the clauses changes nothing: no atom is added, no equation removed.
!(law clauses-add-nothing
   (let $answer (outcome lightest (((pos (p (add-atom &self (marker 1)))))) 10)
     (if (== $answer saturated) (== (collapse (match &self (marker $x) $x)) ()) False)))
!(law clauses-remove-nothing
   (let $answer (outcome lightest (((pos (p (remove-atom &self (= (kept) here)))))) 10)
     (if (== $answer saturated) (== (kept) here) False)))
!(law call-refused (== (gc:prove lightest (two-clauses) 20) (Refused (not-a-clause 0))))
!(law non-literal-refused (== (gc:prove lightest (((p a))) 20) (Refused (not-a-clause 0))))
!(law variable-atom-refused
   (== (gc:prove lightest (((pos (p a))) ((neg $x))) 20) (Refused (not-a-clause 1))))
!(law not-a-list-refused (== (gc:prove lightest clauses 20) (Refused not-a-clause-list)))
!(law numbers-and-strings-are-data
   (case (gc:prove lightest (((pos (p 3 "three"))) ((neg (p 3 "three")))) 20)
     (((refuted $steps) True) ($other False))))
!(law numbers-and-strings-stay-apart
   (case (gc:prove lightest (((pos (p 3 "three"))) ((neg (p 3 "3")))) 20)
     ((saturated True) ($other False))))
