; A given-clause prover for first-order clauses with equality, written on a space.
;
; A clause is a list of literals, each (pos ATOM) or (neg ATOM); an equation is
; the atom (eq S T); the empty clause is ().  Clause variables are MeTTa
; variables.  The clauses are first-order: a term is a variable, a constant
; (a symbol, a grounded atom or ()), or an expression (F T1 ... Tn) whose head
; F is a symbol or a grounded atom, F applied to the terms T1 ... Tn, so F and
; (F) are two terms; an atom is a term that is not a variable.  A term or an
; atom whose head is a variable or an expression is not first-order, and its
; clause is refused.
;
; A clause is data, and the prover never evaluates it.  Its entry points take
; their arguments as written (their parameters are Atom), read the clauses by
; their structure alone, and keep each clause in a form that no program
; reduces in any language mode: (gc:pos A) and (gc:neg A) for its literals,
; (gc:eq S T) for an equation, (gc:c C) for the constant C and
; (gc:t F (T1 ... Tn)) for F applied to T1 ... Tn.  Each expression of that
; form begins with a name of the prover's, a variable or another such
; expression, so no equation of the program and no grounded operation applies
; to any part of it.  Names that begin with gc: are the prover's.
;
; The clause set is a space.  A kept clause N is stored as
;   (literal N LITERAL REST)         once per literal
;   (rule N FROM LEFT RIGHT REST)    once per side of a positive equation: a
;                                    rewrite it offers; FROM is variable when
;                                    LEFT is a variable, and term otherwise
;   (place N SUBTERM HOLE LITERAL REST)
;                                    once per subterm that is not a variable:
;                                    the literal with the variable HOLE there
; Each atom carries the whole clause, so the variables of a clause stay shared.
; A match takes a fresh copy of what it finds and unifies it, with the occurs
; check.  So no rule below renames, substitutes or unifies by hand, and a place
; has exactly one hole because it is built with one.
;
; The five rules are resolution, superposition, factoring, equality resolution
; and equality factoring.  Only variants of kept clauses are dropped.  A policy
; (STRATEGY ORDERING SELECTION RESTRICTION) chooses the given clause and the
; calculus, and the space holds each of its parts as an atom:
;   (strategy oldest)    the passive clause made first is given
;   (strategy lightest)  a lightest passive clause, the oldest among equals
;   (ordering none)      no ordering conditions
;   (ordering kbo)       the ordering conditions of the superposition calculus,
;                        decided by a Knuth-Bendix ordering
;   (selection none)     no literal is selected
;   (selection negative) every negative literal is selected (E's
;                        SelectNegativeLiterals)
;   (restriction none)   nothing more
;   (restriction no-variable-rewrites)
;                        no rewrite starts at a variable side
; A policy of three parts has restriction none.  gc:prove and gc:start use
; (STRATEGY kbo negative none), the complete ordered calculus; gc:prove-with
; and gc:start-with take any policy.  With none, none and none the rules are
; unrestricted.  The ordering and selection conditions are those of the
; superposition calculus with selection of Bachmair and Ganzinger (1994), as
; the Archive of Formal Proofs entry Superposition_Calculus states them, an
; atom P read as the equation P = true (E 2.6 manual, section 3.1).
; Resolution of atoms is superposition of P = true into P' != true followed by
; equality resolution of true != true, and factoring is equality factoring of
; P = true and P' = true followed by the same.  Under an ordering, equations
; are not resolved or factored as atoms: superposition, equality resolution
; and equality factoring do that.  One condition of that entry is not
; imposed, as E does not impose it: that the premise rewritten from be neither
; greater than nor equal to the premise rewritten into.  The calculus stays
; sound and complete without it and makes more inferences.  An inference of
; any policy is an instance of an unrestricted one, and gc:holds judges a step
; by the rules without side conditions.
;
; Completeness.  A policy is complete when its strategy is fair and its
; calculus refutationally complete.  A run of a complete policy that has made
; every inference answers saturated, which means the clauses are satisfiable;
; a run of an incomplete one answers exhausted, which says nothing about them.
; A refutation is sound under every policy, as each of its steps holds by the
; unrestricted rules.  The superposition calculus with selection is
; refutationally complete, and with restriction none every calculus here makes
; at least its inferences with the same selection: without an ordering the
; ordering conditions drop away, and a rewrite may start at a variable side.
; This holds for clauses in which no symbol is both a predicate and a
; function, as in first-order logic.  (restriction no-variable-rewrites) is
; incomplete: X = a, p(b) and ~p(c) are unsatisfiable, and only a rewrite from
; X shows it.  Both strategies are fair, by this argument and not by a share
; of picks by age.  Oldest takes the passive clauses in the order they were
; made.  Lightest takes a lightest one, the oldest among equals; the signature
; is finite and variants of kept clauses are dropped, so only finitely many
; clauses weigh at most a given weight, and each passive clause is taken
; eventually.  A clause taken becomes active and makes every inference with
; itself and with each active clause.  out-of-fuel says nothing.
;
;   (gc:prove STRATEGY CLAUSES FUEL)   (refuted STEPS), saturated, exhausted,
;                                      out-of-fuel, or (Refused WHY)
;   (gc:prove-with POLICY CLAUSES FUEL)  the same under POLICY
;   (gc:start STRATEGY CLAUSES), (gc:start-with POLICY CLAUSES)
;                                      the space, or (Refused WHY)
;   (gc:complete? POLICY)              True when POLICY is complete
;   (gc:clauses CLAUSES)               the clauses as the prover keeps them, or
;                                      (Refused WHY); (gc:clause CLAUSE) and
;                                      (gc:term TERM) the same for one
;   (gc:holds SPACE RULE PARENTS CLAUSE)   hit when RULE on PARENTS gives CLAUSE,
;                                      up to renaming and the order of literals
;   (gc:greater SPACE S T)             S is above T in the space's ordering
; STRATEGY is oldest or lightest.  FUEL, a number, counts given clauses.  The
; clauses of STEPS, and the clauses and terms gc:holds and gc:greater take,
; are as the prover keeps them.  WHY is (not-a-policy POLICY),
; not-a-clause-list, or, for the N-th clause counted from 0, (not-a-clause N)
; when it is not a list of (pos ATOM) and (neg ATOM) or an ATOM is a
; variable, and (not-first-order N) when a term or an atom of it has a
; variable or an expression at its head.

; The forms of a clause as kept are constructors: no lane evaluates their
; parts, so an evaluating lane does not walk a kept clause.
(: gc:c (-> Atom Atom))
(: gc:t (-> Atom Atom Atom))
(: gc:pos (-> Atom Atom))
(: gc:neg (-> Atom Atom))
(: gc:eq (-> Atom Atom Atom))

; ---------------------------------------------------------------- lists --
(= (gc:pick $c)
   (if (== $c ()) (empty) (let ($x $rest) (decons-atom $c) (Pick $x $rest))))
(= (gc:pick $c)
   (if (== $c ()) (empty)
       (let ($y $ys) (decons-atom $c)
         (let (Pick $x $rest) (gc:pick $ys)
           (let $kept (cons-atom $y $rest) (Pick $x $kept))))))
(= (gc:append $xs $ys)
   (if (== $xs ()) $ys
       (let ($x $rest) (decons-atom $xs)
         (let $zs (gc:append $rest $ys) (cons-atom $x $zs)))))
; LIST without one occurrence of X, or none when X does not occur in it.
(= (gc:without $x $list)
   (if (== $list ()) none
       (let ($y $rest) (decons-atom $list)
         (if (== $x $y) $rest
             (let $r (gc:without $x $rest)
               (if (== $r none) none (cons-atom $y $r)))))))

; ---------------------------------------------------------------- rules --
; Each rule is one match, followed by its side conditions, which read the
; literals as the match instantiated them: they hold of the instance, as the
; calculus states them.  CALCULUS is unrestricted, which has no side
; conditions, (Calculus ORDERING SELECTION), or (Restricted RESTRICTION
; CALCULUS), which is CALCULUS with RESTRICTION besides.
; Anchor a join at the given clause. Its instantiated literal or rewrite
; site restricts the partner lookup before we test activity. A checker
; with two specified parents uses the same rules without the activity test.
(: gc:join (-> Atom Atom Atom %Undefined%))
(: gc:join (-> Atom Atom Atom Atom %Undefined%))
(= (gc:join Fixed $x $y) (, $x $y))
(= (gc:join (GivenLeft $i) $x $y) (, $x $y (active $i)))
(= (gc:join (GivenRight $i) $x $y) (, $y $x (active $i)))
(= (gc:join Fixed $x $link $y) (, $x $link $y))
(= (gc:join (GivenLeft $i) $x $link $y) (, $x $link $y (active $i)))
(= (gc:join (GivenRight $i) $x $link $y) (, $y $link $x (active $i)))
(= (gc:binary-by $calculus $kb $a $b)
   (let (New $rule $_parents $c) (gc:partners $calculus $kb $a $b Fixed)
       (By $rule $c)))

; A literal of A meets its opposite in B.
(= (gc:partners $calculus $kb $a $b $order)
   (let $reads (gc:join $order (literal $a $l $r1) (opposite $l $m) (literal $b $m $r2))
     (match $kb $reads
        (if (gc:resolves $calculus $kb $l $r1 $m $r2)
            (let $c (gc:append $r1 $r2) (New resolution ($a $b) $c))
            (empty)))))
; Both literals are eligible, the positive one strictly.  Under an ordering
; the atom is not an equation: superposition and equality resolution resolve
; equations.
(= (gc:resolves unrestricted $kb $l $r1 $m $r2) True)
(= (gc:resolves (Restricted $why $calculus) $kb $l $r1 $m $r2)
   (gc:resolves $calculus $kb $l $r1 $m $r2))
(= (gc:resolves (Calculus $order $select) $kb $l $r1 $m $r2)
   (if (gc:atom-rule? $order $l)
       (if (gc:eligible (Calculus $order $select) $kb strictly $l $r1)
           (gc:eligible (Calculus $order $select) $kb strictly $m $r2)
           False)
       False))

; Superposition: a rewrite LEFT -> RIGHT of A meets a place of B, and RIGHT
; fills the hole.
(= (gc:partners $calculus $kb $a $b $order)
   (let $reads (gc:join $order (rule $a $from $l $r $r1) (place $b $l $hole $lit $r2))
     (match $kb $reads
        (if (gc:superposes $calculus $kb $from $l $r $r1 $lit $hole $r2)
            (let* (($hole $r)
                   ($rest (gc:append $r1 $r2))
                   ($c (cons-atom $lit $rest)))
                (New superposition ($a $b) $c))
            (empty)))))
; The equation LEFT = RIGHT is strictly eligible in its clause (other literals
; R1) and RIGHT is not at least LEFT; the literal rewritten, LITERAL with LEFT
; at its HOLE again, is eligible in its clause (other literals R2), strictly
; when positive, and in an equation the other side is not at least the side
; holding the place.  Under no-variable-rewrites the rewrite is not FROM a
; variable.
(= (gc:superposes unrestricted $kb $from $l $r $r1 $lit $hole $r2) True)
(= (gc:superposes (Restricted no-variable-rewrites $calculus) $kb $from $l $r $r1 $lit $hole $r2)
   (if (== $from variable) False
       (gc:superposes $calculus $kb $from $l $r $r1 $lit $hole $r2)))
(= (gc:superposes (Calculus $order $select) $kb $from $l $r $r1 $lit $hole $r2)
   (if (gc:eligible (Calculus $order $select) $kb strictly (gc:pos (gc:eq $l $r)) $r1)
       (if (gc:at-least (Calculus $order $select) $kb $r $l) False
           (gc:target-allows (Calculus $order $select) $kb $lit $hole $l $r2))
       False))
; Without an ordering only the literal's sign is read, which the hole keeps.
(= (gc:target-allows (Calculus none $select) $kb $lit $hole $sub $r2)
   (gc:eligible (Calculus none $select) $kb strictly $lit $r2))
(= (gc:target-allows (Calculus kbo $select) $kb $lit $hole $sub $r2)
   (let $target (gc:refill $lit $hole $sub)
     (if (gc:eligible (Calculus kbo $select) $kb strictly $target $r2)
         (gc:side-allowed (Calculus kbo $select) $kb $lit $hole $target)
         False)))
(= (gc:side-allowed $calculus $kb ($sign $atom) $hole ($sign2 $whole))
   (case $atom
     (((gc:eq $u $v)
       (let (Sides $placed $other) (gc:place-sides $whole $u $hole)
         (not (gc:at-least $calculus $kb $other $placed))))
      ($predicate True))))
; The sides of the equation WHOLE, the one on the hole's side first.
(= (gc:place-sides (gc:eq $x $y) $u $hole)
   (if (gc:occurs? $hole $u) (Sides $x $y) (Sides $y $x)))
; LITERAL with SUB at the place of the variable HOLE.
(= (gc:refill ($sign $atom) $hole $sub)
   (let $a (gc:refill-atom $atom $hole $sub) (gc:signed $sign $a)))
(= (gc:refill-atom $atom $hole $sub)
   (case $atom
     (((gc:eq $s $t)
       (let $s2 (gc:refill-term $s $hole $sub)
         (let $t2 (gc:refill-term $t $hole $sub) (gc:eq $s2 $t2))))
      ($p (gc:refill-term $p $hole $sub)))))
(= (gc:refill-term $t $hole $sub)
   (if (== $t $hole) $sub (if (gc:var? $t) $t (gc:refill-inside $t $hole $sub))))
(= (gc:refill-inside (gc:c $c) $hole $sub) (gc:c $c))
(= (gc:refill-inside (gc:t $f $args) $hole $sub)
   (let $args2 (gc:refill-terms $args $hole $sub) (gc:t $f $args2)))
(= (gc:refill-terms $ts $hole $sub)
   (if (== $ts ()) ()
       (let ($t $rest) (decons-atom $ts)
         (let $t2 (gc:refill-term $t $hole $sub)
           (let $rest2 (gc:refill-terms $rest $hole $sub) (cons-atom $t2 $rest2))))))

; Factoring: two literals of A become one.
(= (gc:unary-by $calculus $kb $a)
   (match $kb (literal $a $l $r)
          (let (Pick $l $rest) (gc:pick $r)
            (if (gc:factors $calculus $kb $l $r)
                (let $c (cons-atom $l $rest) (By factoring $c))
                (empty)))))
; The literal kept is eligible.  Under an ordering it is positive and not an
; equation, as ordered factoring has it: equality factoring factors equations.
(= (gc:factors unrestricted $kb $l $r) True)
(= (gc:factors (Restricted $why $calculus) $kb $l $r) (gc:factors $calculus $kb $l $r))
(= (gc:factors (Calculus $order $select) $kb $l $r)
   (if (gc:atom-rule? $order $l)
       (if (gc:ordered-negative? $order $l) False
           (gc:eligible (Calculus $order $select) $kb maximal $l $r))
       False))

; Equality resolution: the sides of a negative equation of A become one.
(= (gc:unary-by $calculus $kb $a)
   (match $kb (literal $a (gc:neg (gc:eq $s $s)) $r)
          (if (gc:equality-resolves $calculus $kb (gc:neg (gc:eq $s $s)) $r)
              (By equality-resolution $r)
              (empty))))
; The equation is eligible.
(= (gc:equality-resolves unrestricted $kb $lit $r) True)
(= (gc:equality-resolves (Restricted $why $calculus) $kb $lit $r)
   (gc:equality-resolves $calculus $kb $lit $r))
(= (gc:equality-resolves (Calculus $order $select) $kb $lit $r)
   (gc:eligible (Calculus $order $select) $kb maximal $lit $r))

; Equality factoring: two positive equations of A share a left side.
(= (gc:unary-by $calculus $kb $a)
   (match $kb (rule $a $from $s $t $r)
          (let (Pick (gc:pos $e) $rest) (gc:pick $r)
            (let (Sides $s $t2) (gc:sides $e)
              (if (gc:equality-factors $calculus $kb $s $t $r)
                  (let $c1 (cons-atom (gc:pos (gc:eq $s $t2)) $rest)
                    (let $c (cons-atom (gc:neg (gc:eq $t $t2)) $c1) (By equality-factoring $c)))
                  (empty))))))
; The first equation S = T is eligible (its clause's other literals R) and T
; is not at least S.
(= (gc:equality-factors unrestricted $kb $s $t $r) True)
(= (gc:equality-factors (Restricted $why $calculus) $kb $s $t $r)
   (gc:equality-factors $calculus $kb $s $t $r))
(= (gc:equality-factors (Calculus $order $select) $kb $s $t $r)
   (if (gc:eligible (Calculus $order $select) $kb maximal (gc:pos (gc:eq $s $t)) $r)
       (not (gc:at-least (Calculus $order $select) $kb $t $s))
       False))
(= (gc:sides (gc:eq $x $y)) (Sides $x $y))
(= (gc:sides (gc:eq $x $y)) (Sides $y $x))

(= (gc:calculus $kb) (match $kb (calculus $c) $c))
(= (gc:unary $kb $a) (gc:unary-by (gc:calculus $kb) $kb $a))
(= (gc:binary $kb $a $b) (gc:binary-by (gc:calculus $kb) $kb $a $b))

; Every inference of the given clause: alone, and with each active clause on either side.
(= (gc:infer $kb $g) (gc:infer-by (gc:calculus $kb) $kb $g))
(= (gc:infer-by $calculus $kb $g)
   (let (By $rule $c) (gc:unary-by $calculus $kb $g) (New $rule ($g) $c)))
(= (gc:infer-by $calculus $kb $g)
   (gc:partners $calculus $kb $g $d (GivenLeft $d)))
(= (gc:infer-by $calculus $kb $g)
   (gc:partners $calculus $kb $d $g (GivenRight $d)))

; A claimed step holds when its rule, without side conditions, on the named
; parents, gives the clause, up to renaming and the order of its literals.
(= (gc:any $hits) (foldl-atom $hits miss $acc $h (if (== $h hit) hit $acc)))
(= (gc:holds $kb $rule ($a) $clause)
   (gc:any (collapse (let (By $rule $c) (gc:unary-by unrestricted $kb $a)
                       (gc:same-clause $c $clause)))))
(= (gc:holds $kb $rule ($a $b) $clause)
   (gc:any (collapse (let (By $rule $c) (gc:binary-by unrestricted $kb $a $b)
                       (gc:same-clause $c $clause)))))
; A clause is a multiset of literals: C and D are one clause when D, its
; literals in some order, is a variant of C.
(= (gc:same-clause $c $d)
   (if (=alpha $c $d) hit
       (if (== (size-atom $c) (size-atom $d)) (gc:align $c $d () ()) miss)))

; Extend one bijection of variables across the whole prefix. A failed
; prefix cannot be repaired by any order of the remaining literals.
(= (gc:align $c $d $ls $rs)
   (if (== $c ()) hit
       (let ($l $more) (decons-atom $c)
          (gc:pair-next $more $d (cons-atom $l $ls) $rs $d))))
(= (gc:pair-next $more $d $ls $rs $candidates)
   (if (== $candidates ()) miss
       (let* ((($r $tail) (decons-atom $candidates))
              ($paired (cons-atom $r $rs))
              ($answer (if (=alpha $ls $paired)
                           (gc:align $more (gc:without $r $d) $ls $paired)
                           miss)))
          (if (== $answer hit) hit (gc:pair-next $more $d $ls $rs $tail)))))

; ---------------------------------------------------------- eligibility --
; A literal of a clause (the clause's other literals REST) is eligible when
; nothing it competes with is above it, or, for HOW strictly, above it or the
; same literal; a positive literal besides needs a clause with nothing
; selected.  Under (selection negative) a clause with a negative literal has
; a selection, and a negative literal competes only with the other negative
; literals, which are selected too.  Without an ordering nothing is above
; anything.  (E 2.6 manual, Definition 3.1.2; Superposition_Calculus.)
(= (gc:eligible (Calculus $order $select) $kb $how (gc:neg $atom) $rest)
   (gc:maximal $order $kb maximal (gc:neg $atom) (gc:rivals $select $rest)))
(= (gc:eligible (Calculus $order $select) $kb $how (gc:pos $atom) $rest)
   (if (gc:selects? $select $rest) False (gc:maximal $order $kb $how (gc:pos $atom) $rest)))

(= (gc:rivals none $rest) $rest)
(= (gc:rivals negative $rest)
   (if (== $rest ()) ()
       (let ($l $more) (decons-atom $rest)
         (let $others (gc:rivals negative $more)
           (if (gc:negative? $l) (cons-atom $l $others) $others)))))
(= (gc:selects? none $rest) False)
(= (gc:selects? negative $rest)
   (if (== $rest ()) False
       (let ($l $more) (decons-atom $rest)
         (if (gc:negative? $l) True (gc:selects? negative $more)))))

(= (gc:maximal none $kb $how $l $others) True)
(= (gc:maximal kbo $kb $how $l $others)
   (if (== $others ()) True
       (let ($m $more) (decons-atom $others)
         (if (gc:beats $kb $how $m $l) False (gc:maximal kbo $kb $how $l $more)))))

(= (gc:negative? ($sign $atom)) (== $sign gc:neg))
(= (gc:equation? $atom) (case $atom (((gc:eq $s $t) True) ($other False))))
; Resolution and factoring take any literal without an ordering, and only
; atoms that are not equations under one; factoring there only positive ones.
(= (gc:atom-rule? none $l) True)
(= (gc:atom-rule? kbo ($sign $atom)) (not (gc:equation? $atom)))
(= (gc:ordered-negative? none $l) False)
(= (gc:ordered-negative? kbo $l) (gc:negative? $l))

; ------------------------------------------------------------- ordering --
; Under (ordering kbo) terms are compared by the Knuth-Bendix ordering in
; which every symbol and every variable weighs 1, so a term weighs its size,
; and symbols are ranked by the space's (precedence SYMBOL RANK) atoms.  S is
; above T when every variable occurs in S at least as often as in T, and S is
; heavier, or as heavy with a greater root symbol, or the same root and S's
; first argument that differs above T's.  A symbol used with two arities
; counts as two, the one with more arguments greater.  A literal is compared
; by the multiset extension, as the multiset of its terms: s = t as {s, t},
; s != t as {s, s, t, t}, an atom P as P = true, gc:true ranked lowest.
(= (gc:at-least (Calculus none $select) $kb $x $y) False)
(= (gc:at-least (Calculus kbo $select) $kb $x $y) (if (== $x $y) True (gc:greater $kb $x $y)))

; Literal M beats literal L: above it, or, strictly, above it or the same.
(= (gc:beats $kb $how $m $l)
   (let $ms (gc:terms-of $m)
     (let $ls (gc:terms-of $l)
       (let (Apart $mk $lk) (gc:apart $ms $ls ())
         (if (== $mk ())
             (if (== $how strictly) (== $lk ()) False)
             (gc:all-below $kb $lk $mk))))))
(= (gc:terms-of ($sign $atom))
   (let (Sides $s $t) (gc:literal-sides $atom) (gc:signed-terms $sign $s $t)))
(= (gc:literal-sides $atom)
   (case $atom (((gc:eq $s $t) (Sides $s $t)) ($p (Sides $p (gc:c gc:true))))))
(= (gc:signed-terms gc:pos $s $t) ($s $t))
(= (gc:signed-terms gc:neg $s $t) ($s $s $t $t))
; What is left of M and of N once each element they share is taken from both.
(= (gc:apart $m $n $kept)
   (if (== $m ()) (Apart $kept $n)
       (let ($x $rest) (decons-atom $m)
         (let $n2 (gc:without $x $n)
           (if (== $n2 none)
               (let $kept2 (cons-atom $x $kept) (gc:apart $rest $n $kept2))
               (gc:apart $rest $n2 $kept))))))
; Each of NS is below one of MS.
(= (gc:all-below $kb $ns $ms)
   (if (== $ns ()) True
       (let ($n $rest) (decons-atom $ns)
         (if (gc:some-above $kb $ms $n) (gc:all-below $kb $rest $ms) False))))
(= (gc:some-above $kb $ms $n)
   (if (== $ms ()) False
       (let ($m $rest) (decons-atom $ms)
         (if (gc:greater $kb $m $n) True (gc:some-above $kb $rest $n)))))

(= (gc:greater $kb $s $t)
   (if (== $s $t) False
       (if (gc:var? $t) (gc:occurs? $t $s)
           (if (gc:var? $s) False
               (let (Tally $ws $vs) (gc:tally $s (Tally 0 ()))
                 (let (Tally $wt $vt) (gc:tally $t (Tally 0 ()))
                   (if (gc:covers? $vs $vt)
                       (if (> $ws $wt) True
                           (if (< $ws $wt) False (gc:tie $kb $s $t)))
                       False)))))))
; The weight of TERM added to W, and its variable occurrences in front of VS.
(= (gc:tally $t (Tally $w $vs))
   (if (gc:var? $t)
       (let $w2 (+ $w 1) (let $vs2 (cons-atom $t $vs) (Tally $w2 $vs2)))
       (gc:tally-inside $t (Tally $w $vs))))
(= (gc:tally-inside (gc:c $c) (Tally $w $vs)) (let $w2 (+ $w 1) (Tally $w2 $vs)))
(= (gc:tally-inside (gc:t $f $args) (Tally $w $vs))
   (let $w2 (+ $w 1) (gc:tally-all $args (Tally $w2 $vs))))
(= (gc:tally-all $ts $sofar)
   (if (== $ts ()) $sofar
       (let ($t $rest) (decons-atom $ts)
         (let $next (gc:tally $t $sofar) (gc:tally-all $rest $next)))))
; Each variable occurrence of VT has an occurrence of its own in VS.
(= (gc:covers? $vs $vt)
   (if (== $vt ()) True
       (let ($x $rest) (decons-atom $vt)
         (let $left (gc:without $x $vs)
           (if (== $left none) False (gc:covers? $left $rest))))))
(= (gc:occurs? $x $t)
   (if (== $x $t) True (if (gc:var? $t) False (gc:occurs-inside? $x $t))))
(= (gc:occurs-inside? $x (gc:c $c)) False)
(= (gc:occurs-inside? $x (gc:t $f $args)) (gc:occurs-in? $x $args))
(= (gc:occurs-in? $x $ts)
   (if (== $ts ()) False
       (let ($t $rest) (decons-atom $ts)
         (if (gc:occurs? $x $t) True (gc:occurs-in? $x $rest)))))
; S and T weigh the same, S has T's variables, and neither is a variable.
(= (gc:tie $kb $s $t)
   (let (Root $f $ss) (gc:root $s)
     (let (Root $g $ts) (gc:root $t)
       (if (== $f $g)
           (let $m (size-atom $ss)
             (let $n (size-atom $ts)
               (if (== $m $n) (gc:lex $kb $ss $ts) (> $m $n))))
           (> (gc:rank $kb $f) (gc:rank $kb $g))))))
; A term's root symbol, (gc:c C) for a constant and (gc:symbol F) for F
; applied to arguments, and its arguments.
(= (gc:root (gc:c $c)) (Root (gc:c $c) ()))
(= (gc:root (gc:t $f $args)) (Root (gc:symbol $f) $args))
(= (gc:rank $kb $f) (match $kb (precedence $f $rank) $rank))
(= (gc:lex $kb $ss $ts)
   (if (== $ss ()) False
       (let ($s $srest) (decons-atom $ss)
         (let ($t $trest) (decons-atom $ts)
           (if (== $s $t) (gc:lex $kb $srest $trest) (gc:greater $kb $s $t))))))

; ---------------------------------------------------------------- index --
(= (gc:var? $t) (== (get-metatype $t) Variable))
(= (gc:signed gc:pos $atom) (gc:pos $atom))
(= (gc:signed gc:neg $atom) (gc:neg $atom))
; (Hole SUBTERM HOLE CONTEXT) once per subterm of a term that is not a variable.
(= (gc:holes $t) (if (gc:var? $t) (empty) (Hole $t $h $h)))
(= (gc:holes $t) (if (gc:var? $t) (empty) (gc:holes-inside $t)))
(= (gc:holes-inside (gc:c $c)) (empty))
(= (gc:holes-inside (gc:t $f $args))
   (let (Hole $sub $h $ctx) (gc:arg-holes $args) (Hole $sub $h (gc:t $f $ctx))))
; The same for a list of arguments: the hole is in the first, or in a later one.
(= (gc:arg-holes $args)
   (if (== $args ()) (empty)
       (let ($a $rest) (decons-atom $args)
         (let (Hole $sub $h $ctx) (gc:holes $a)
           (let $new (cons-atom $ctx $rest) (Hole $sub $h $new))))))
(= (gc:arg-holes $args)
   (if (== $args ()) (empty)
       (let ($a $rest) (decons-atom $args)
         (let (Hole $sub $h $ctx) (gc:arg-holes $rest)
           (let $new (cons-atom $a $ctx) (Hole $sub $h $new))))))
; The places of an atom: in either side of an equation, in the arguments of
; any other atom.
(= (gc:atom-holes (gc:eq $s $t))
   (let (Hole $sub $h $ctx) (gc:holes $s) (Hole $sub $h (gc:eq $ctx $t))))
(= (gc:atom-holes (gc:eq $s $t))
   (let (Hole $sub $h $ctx) (gc:holes $t) (Hole $sub $h (gc:eq $s $ctx))))
(= (gc:atom-holes (gc:t $p $args))
   (let (Hole $sub $h $ctx) (gc:arg-holes $args) (Hole $sub $h (gc:t $p $ctx))))
(= (gc:atom-holes (gc:c $c)) (empty))
(= (gc:side-from $s) (if (gc:var? $s) variable term))

(= (gc:index $kb $n $clause)
   (let (Pick $l $r) (gc:pick $clause) (add-atom $kb (literal $n $l $r))))
(= (gc:index $kb $n $clause)
   (let (Pick (gc:pos $e) $r) (gc:pick $clause)
     (let (Sides $s $t) (gc:sides $e)
       (let $from (gc:side-from $s) (add-atom $kb (rule $n $from $s $t $r))))))
(= (gc:index $kb $n $clause)
   (let (Pick ($sign $atom) $r) (gc:pick $clause)
     (let (Hole $sub $h $atom2) (gc:atom-holes $atom)
       (let $lit (gc:signed $sign $atom2) (add-atom $kb (place $n $sub $h $lit $r))))))

; ----------------------------------------------------------- precedence --
; Under (ordering kbo) each symbol of the input gets (precedence SYMBOL RANK),
; SYMBOL (gc:c C) for the constant C and (gc:symbol F) for F applied: a
; symbol of greater arity is greater, and of two symbols of one arity the one
; first met later, reading the clauses in order and a term's arguments before
; its root, as E's arity precedence does.  RANK is ARITY * M + I for the I-th
; symbol met, with M above every I, ARITY its number of arguments where it is
; first met, a constant's 0; (gc:c gc:true) has rank 0.
(= (gc:rank-symbols $kb none $clauses) done)
(= (gc:rank-symbols $kb kbo $clauses)
   (let $met (gc:symbols-in-clauses $clauses ())
     (let $m (+ (size-atom $met) 1)
       (let $u (add-atom $kb (precedence (gc:c gc:true) 0))
         (gc:add-ranks $kb $m 1 $met)))))
(= (gc:add-ranks $kb $m $i $met)
   (if (== $met ()) done
       (let (($f $arity) $rest) (decons-atom $met)
         (let $rank (+ (* $arity $m) $i)
           (let $u (add-atom $kb (precedence $f $rank))
             (let $j (+ $i 1) (gc:add-ranks $kb $m $j $rest)))))))
; MET, a list of (SYMBOL ARITY), with the symbols of the clauses CS it does
; not hold yet appended in the order they are met.
(= (gc:symbols-in-clauses $cs $met)
   (if (== $cs ()) $met
       (let ($c $rest) (decons-atom $cs)
         (let $met2 (gc:symbols-in-literals $c $met) (gc:symbols-in-clauses $rest $met2)))))
(= (gc:symbols-in-literals $ls $met)
   (if (== $ls ()) $met
       (let (($sign $atom) $rest) (decons-atom $ls)
         (let $met2 (gc:symbols-in-atom $atom $met) (gc:symbols-in-literals $rest $met2)))))
(= (gc:symbols-in-atom $atom $met)
   (case $atom
     (((gc:eq $s $t) (let $met2 (gc:symbols-in-term $s $met) (gc:symbols-in-term $t $met2)))
      ($p (gc:symbols-in-term $p $met)))))
(= (gc:symbols-in-term $t $met)
   (if (gc:var? $t) $met (gc:symbols-inside $t $met)))
(= (gc:symbols-inside (gc:c $c) $met) (gc:meet (gc:c $c) 0 $met))
(= (gc:symbols-inside (gc:t $f $args) $met)
   (let $met2 (gc:symbols-in-terms $args $met)
     (let $n (size-atom $args) (gc:meet (gc:symbol $f) $n $met2))))
(= (gc:symbols-in-terms $ts $met)
   (if (== $ts ()) $met
       (let ($t $rest) (decons-atom $ts)
         (let $met2 (gc:symbols-in-term $t $met) (gc:symbols-in-terms $rest $met2)))))
(= (gc:meet $f $arity $met)
   (if (gc:met? $f $met) $met (gc:append $met (($f $arity)))))
(= (gc:met? $f $met)
   (if (== $met ()) False
       (let (($g $n) $rest) (decons-atom $met)
         (if (== $f $g) True (gc:met? $f $rest)))))

; ------------------------------------------------------------ admission --
; A clause weighs its symbols and variables as written: a literal one more
; than its atom, an equation one more than its sides.
(= (gc:weight $clause)
   (if (== $clause ()) 0
       (let (($sign $atom) $rest) (decons-atom $clause)
         (+ (gc:atom-weight $atom) (+ 1 (gc:weight $rest))))))
(= (gc:atom-weight $atom)
   (case $atom
     (((gc:eq $s $t) (+ 1 (+ (gc:size $s) (gc:size $t))))
      ($p (gc:size $p)))))
(= (gc:size $t) (let (Tally $w $vs) (gc:tally $t (Tally 0 ())) $w))
; A variant unifies with its representative. Read each candidate again to
; compare the original sharing, independently of the discovery binding.
(= (gc:seen $kb $clause)
   (let $ids (collapse (match $kb (clause $i $clause) $i))
     (if (== $ids ()) fresh
         (let $same (collapse (let $i (superpose $ids)
                        (match $kb (clause $i $old) (if (=alpha $old $clause) $i (empty)))))
           (if (== $same ()) fresh (car-atom $same))))))
; Return the kept occurrence, also when a variant was already present.
(= (gc:admit $kb (New $rule $parents $clause))
   (let $old (gc:seen $kb $clause)
     (if (== $old fresh)
         (let* (($n (match $kb (next $k) $k))
                ($_old (remove-atom $kb (next $n)))
                ($m (+ $n 1))
                ($_next (add-atom $kb (next $m)))
                ($_body (add-atom $kb (clause $n $clause)))
                ($_why (add-atom $kb (step $n $rule $parents)))
                ($_keep (if (== $clause ()) (add-atom $kb (empty-clause $n))
                            (let* (($w (gc:weight $clause))
                                   ($_new (add-atom $kb (passive $n $w))))
                               (collapse (gc:index $kb $n $clause))))))
            $n)
         $old)))
(= (gc:admit-all $kb $news)
   (if (== $news ()) done
       (let ($first $rest) (decons-atom $news)
         (let $u (gc:admit $kb $first) (gc:admit-all $kb $rest)))))
; Source positions and kept IDs differ as soon as two inputs are variants.
; Record every source position so roles and evidence can use that distinction.
(= (gc:load $kb $clauses $position)
   (if (== $clauses ()) $kb
       (let* ((($first $rest) (decons-atom $clauses))
              ($n (gc:admit $kb (New input () $first)))
              ($_source (add-atom $kb (origin $n $position))))
         (gc:load $kb $rest (+ $position 1)))))

; ----------------------------------------------------------------- loop --
; Selection is a program named by the (strategy NAME) atom.
(= (gc:better $s none $p) $p)
(= (gc:better oldest (P $w $i) (P $v $j)) (if (< $j $i) (P $v $j) (P $w $i)))
(= (gc:better lightest (P $w $i) (P $v $j))
   (if (< $v $w) (P $v $j)
       (if (< $w $v) (P $w $i) (gc:better oldest (P $w $i) (P $v $j)))))

; One round: the chosen passive clause becomes active and its inferences are
; admitted; with no passive clause left the search is exhausted.
(= (gc:round $kb)
   (let $ps (collapse (match $kb (passive $i $w) (P $w $i)))
     (if (== $ps ()) exhausted
         (let $s (match $kb (strategy $name) $name)
           (let (P $w $g) (foldl-atom $ps none $best $p (gc:better $s $best $p))
             (gc:activate $kb $g $w))))))

; A controller may propose a current occurrence. Only the search Space
; supplies its weight, clause, and permitted inferences.
(= (gc:available $kb $id)
   (if (== (get-metatype $id) Grounded)
       (let $rows (collapse (match $kb (passive $id $w) (P $w $id)))
         (case $rows
           ((($one) $one)
            ($_other unavailable))))
       unavailable))
(= (gc:propose $kb $id)
   (case (gc:available $kb $id)
     (((P $weight $g) (gc:activate $kb $g $weight))
      (unavailable (gc:round $kb)))))
(= (gc:activate $kb $g $w)
   (let $u1 (remove-atom $kb (passive $g $w))
     (let $u2 (add-atom $kb (active $g))
       (let $news (collapse (gc:infer $kb $g))
         (let $u3 (gc:admit-all $kb $news) (given $g))))))

; An exhausted search shows the clauses satisfiable when the policy is complete.
(= (gc:run $kb $fuel)
   (let $e (collapse (match $kb (empty-clause $n) $n))
     (if (== $e ())
         (if (== $fuel 0) out-of-fuel
             (let $r (gc:round $kb)
               (if (== $r exhausted)
                   (if (match $kb (complete $c) $c) saturated exhausted)
                   (gc:run $kb (- $fuel 1)))))
         (refuted $e))))

; ---------------------------------------------------------------- policy --
; Each part of a policy, and whether it keeps the policy complete.
(= (gc:strategy-part $s)
   (if (gc:var? $s) unknown (case $s ((oldest fair) (lightest fair) ($other unknown)))))
(= (gc:ordering-part $o)
   (if (gc:var? $o) unknown (case $o ((none complete) (kbo complete) ($other unknown)))))
(= (gc:selection-part $l)
   (if (gc:var? $l) unknown (case $l ((none complete) (negative complete) ($other unknown)))))
(= (gc:restriction-part $r)
   (if (gc:var? $r) unknown
       (case $r ((none complete) (no-variable-rewrites incomplete) ($other unknown)))))
(: gc:parts (-> Atom %Undefined%))
(= (gc:parts $policy)
   (case $policy
     ((($s $o $l) (gc:parts ($s $o $l none)))
      (($s $o $l $r)
       (let $a (gc:strategy-part $s)
         (let $b (gc:ordering-part $o)
           (let $c (gc:selection-part $l)
             (let $d (gc:restriction-part $r) (Parts $a $b $c $d))))))
      ($other (Parts unknown unknown unknown unknown)))))
(: gc:policy? (-> Atom %Undefined%))
(= (gc:policy? $policy)
   (let (Parts $a $b $c $d) (gc:parts $policy)
     (if (== $a unknown) False
         (if (== $b unknown) False (if (== $c unknown) False (if (== $d unknown) False True))))))
(: gc:complete? (-> Atom %Undefined%))
(= (gc:complete? $policy)
   (let (Parts $a $b $c $d) (gc:parts $policy)
     (== (Parts $a $b $c $d) (Parts fair complete complete complete))))
(= (gc:calculus-of $ordering $selection none)
   (if (== (Calculus $ordering $selection) (Calculus none none)) unrestricted
       (Calculus $ordering $selection)))
(= (gc:calculus-of $ordering $selection no-variable-rewrites)
   (let $c (gc:calculus-of $ordering $selection none) (Restricted no-variable-rewrites $c)))

; ----------------------------------------------------------- entry points --
(: gc:start (-> Atom Atom %Undefined%))
(: gc:start-with (-> Atom Atom %Undefined%))
(= (gc:start $strategy $clauses) (gc:start-with ($strategy kbo negative none) $clauses))
(= (gc:start-with $policy $clauses)
   (if (gc:policy? $policy)
       (let $cs (gc:clauses $clauses)
         (case $cs
           (((Refused $why) (Refused $why))
            ($ok (gc:start-checked $policy $cs)))))
       (Refused (not-a-policy $policy))))
(: gc:start-checked (-> Atom Atom %Undefined%))
(= (gc:start-checked ($strategy $ordering $selection) $clauses)
   (gc:start-checked ($strategy $ordering $selection none) $clauses))
(= (gc:start-checked ($strategy $ordering $selection $restriction) $clauses)
   (let $kb (new-space)
     (let $u1 (add-atom $kb (opposite (gc:pos $a) (gc:neg $a)))
       (let $u2 (add-atom $kb (opposite (gc:neg $b) (gc:pos $b)))
         (let $u3 (add-atom $kb (next 0))
           (let $u4 (add-atom $kb (strategy $strategy))
             (let $u5 (add-atom $kb (ordering $ordering))
               (let $u6 (add-atom $kb (selection $selection))
                 (let $u7 (add-atom $kb (restriction $restriction))
                   (let $calculus (gc:calculus-of $ordering $selection $restriction)
                     (let $u8 (add-atom $kb (calculus $calculus))
                       (let $complete (gc:complete? ($strategy $ordering $selection $restriction))
                         (let $u9 (add-atom $kb (complete $complete))
                           (let $u10 (gc:rank-symbols $kb $ordering $clauses)
                             (gc:load $kb $clauses 0)))))))))))))))

; (Step N RULE PARENTS CLAUSE) for clause N and for every clause it descends
; from; a clause used twice is listed twice.
(= (gc:proof $kb $n)
   (match $kb (, (step $n $rule $parents) (clause $n $clause))
          (Step $n $rule $parents $clause)))
(= (gc:proof $kb $n)
   (match $kb (step $n $rule $parents)
          (let $p (superpose $parents) (gc:proof $kb $p))))

(: gc:prove (-> Atom Atom Atom %Undefined%))
(: gc:prove-with (-> Atom Atom Atom %Undefined%))
(= (gc:prove $strategy $clauses $fuel)
   (gc:prove-with ($strategy kbo negative none) $clauses $fuel))
(= (gc:prove-with $policy $clauses $fuel)
   (let $kb (gc:start-with $policy $clauses)
     (case $kb
       (((Refused $why) (Refused $why))
        ($space
         (let $verdict (gc:run $space $fuel)
           (case $verdict
             (((refuted $e)
               (let ($first $more) (decons-atom $e)
                 (let $steps (collapse (gc:proof $space $first)) (refuted $steps))))
              ($other $other)))))))))

; -------------------------------------------------------------- clauses --
; The clauses as written become the clauses as kept.  These functions take
; their arguments as written and read them only by get-metatype, size-atom,
; decons-atom and =alpha, which evaluate nothing.  A part that cannot be kept
; is not-a-clause or not-first-order, which its clause passes on.
(= (gc:refused? $x) (if (== $x not-a-clause) True (== $x not-first-order)))
(= (gc:refusal not-a-clause $i) (Refused (not-a-clause $i)))
(= (gc:refusal not-first-order $i) (Refused (not-first-order $i)))
(: gc:clauses (-> Atom %Undefined%))
(= (gc:clauses $cs)
   (if (== (get-metatype $cs) Expression) (gc:clauses-from $cs 0) (Refused not-a-clause-list)))
(: gc:clauses-from (-> Atom Atom %Undefined%))
(= (gc:clauses-from $cs $i)
   (if (== (size-atom $cs) 0) ()
       (let ($c $rest) (decons-atom $cs)
         (let $clause (gc:clause $c)
           (if (gc:refused? $clause) (gc:refusal $clause $i)
               (let $j (+ $i 1)
                 (let $more (gc:clauses-from $rest $j)
                   (case $more
                     (((Refused $why) (Refused $why))
                      ($kept (cons-atom $clause $more)))))))))))
(: gc:clause (-> Atom %Undefined%))
(= (gc:clause $c)
   (if (== (get-metatype $c) Expression) (gc:literals $c) not-a-clause))
(: gc:literals (-> Atom %Undefined%))
(= (gc:literals $ls)
   (if (== (size-atom $ls) 0) ()
       (let ($l $rest) (decons-atom $ls)
         (let $lit (gc:literal $l)
           (if (gc:refused? $lit) $lit
               (let $more (gc:literals $rest)
                 (if (gc:refused? $more) $more (cons-atom $lit $more))))))))
(: gc:literal (-> Atom %Undefined%))
(= (gc:literal $l)
   (if (gc:sized? $l 2)
       (let ($sign $more) (decons-atom $l)
         (let ($atom $none) (decons-atom $more)
           (if (=alpha $sign pos) (gc:signed-atom gc:pos $atom)
               (if (=alpha $sign neg) (gc:signed-atom gc:neg $atom) not-a-clause))))
       not-a-clause))
(: gc:sized? (-> Atom Atom %Undefined%))
(= (gc:sized? $x $n)
   (if (== (get-metatype $x) Expression) (== (size-atom $x) $n) False))
(: gc:signed-atom (-> Atom Atom %Undefined%))
(= (gc:signed-atom $sign $atom)
   (if (== (get-metatype $atom) Variable) not-a-clause
       (let $a (gc:atom $atom) (if (gc:refused? $a) $a (gc:signed $sign $a)))))
(: gc:atom (-> Atom %Undefined%))
(= (gc:atom $atom)
   (if (gc:sized? $atom 3)
       (let ($e $sides) (decons-atom $atom)
         (if (=alpha $e eq)
             (let ($s $more) (decons-atom $sides)
               (let ($t $none) (decons-atom $more)
                 (let $s2 (gc:term $s)
                   (let $t2 (gc:term $t)
                     (if (gc:refused? $s2) $s2 (if (gc:refused? $t2) $t2 (gc:eq $s2 $t2)))))))
             (gc:term $atom)))
       (gc:term $atom)))
(: gc:term (-> Atom %Undefined%))
(= (gc:term $t)
   (case (get-metatype $t)
     ((Variable $t)
      (Expression (if (== (size-atom $t) 0) (gc:c ()) (gc:application $t)))
      ($leaf (gc:c $t)))))
(: gc:application (-> Atom %Undefined%))
(= (gc:application $t)
   (let ($h $args) (decons-atom $t)
     (case (get-metatype $h)
       ((Variable not-first-order)
        (Expression not-first-order)
        ($leaf (let $ts (gc:terms $args) (if (gc:refused? $ts) $ts (gc:t $h $ts))))))))
(: gc:terms (-> Atom %Undefined%))
(= (gc:terms $ts)
   (if (== (size-atom $ts) 0) ()
       (let ($t $rest) (decons-atom $ts)
         (let $t2 (gc:term $t)
           (if (gc:refused? $t2) $t2
               (let $more (gc:terms $rest) (if (gc:refused? $more) $more (cons-atom $t2 $more))))))))
