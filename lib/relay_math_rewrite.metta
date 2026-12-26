; GSLT-driven equational proof authoring and proof-carrying rewriting in Relay.
;
; Pure Relay client of the algebra module: reads only the assembled GSLT
; Theory (sorts, operations, equations), never hardcodes law names, operator
; names, or proof traces. Rule derivation saturates critical pairs under an
; LPO-compatible total order without claiming proved confluence; every returned
; equality is reconstructed into an explicit Birkhoff proof checked by
; algebra:check-proof.

!(import! &self algebra)
!(import! &self relay (reverse))

; ============================================================================
; 1. Basic tuple, lookup, and set helpers
; ============================================================================

(= (rewrite:seq? $t) (== (get-metatype $t) Expression))

(= (rewrite:expr? $t)
   (if (== (get-metatype $t) Expression) (not (== $t ())) False))

(= (rewrite:theory? $T)
   (if (rewrite:expr? $T)
     (if (== (car-atom $T) Theory) (== (size-atom $T) 5) False)
     False))

(= (rewrite:string? $x)
   (if (== (get-metatype $x) Grounded)
     (let $r (repr $x) (and (str:starts-with $r "\"") (str:ends-with $r "\"")))
     False))

(= (rewrite:as-name $x)
   (if (== (get-metatype $x) Symbol)
     (NameOk (str:symbol->string $x))
     (if (rewrite:string? $x)
       (NameOk $x)
       (RewriteError (ExpectedName $x)))))

(= (rewrite:one $x) (cons-atom $x ()))

(= (rewrite:mem? $x $xs)
   (foldl-atom $xs False $acc $y (or $acc (== $x $y))))

(= (rewrite:lookup $k $pairs)
   (if (not (rewrite:seq? $pairs)) None
     (foldl-atom $pairs None $found $pair
       (if (== $found None)
         (if (rewrite:expr? $pair)
           (if (== (size-atom $pair) 2)
             (let ($key $val) $pair (if (== $key $k) (Found $val) None))
             None)
           None)
         $found))))

(= (rewrite:replace-at $xs $idx $val)
   (map-atom (range-atom 0 (size-atom $xs)) $i
     (if (== $i $idx) $val (index-atom $xs $i))))

(= (rewrite:term-size $t)
   (case $t
     (((Var $v) 1)
      ((App $op $args) (foldl-atom $args 1 $acc $a (+ $acc (rewrite:term-size $a))))
      ($other 1))))

(= (rewrite:term-vars-acc $t $acc)
   (case $t
     (((Var $v) (if (rewrite:mem? $v $acc) $acc (union-atom $acc (rewrite:one $v))))
      ((App $op $args) (foldl-atom $args $acc $cur $a (rewrite:term-vars-acc $a $cur)))
      ($other $acc))))

(= (rewrite:term-vars $t) (rewrite:term-vars-acc $t ()))

(= (rewrite:occurs? $v $t)
   (case $t
     (((Var $u) (== $v $u))
      ((App $op $args) (foldl-atom $args False $acc $a (or $acc (rewrite:occurs? $v $a))))
      ($other False))))

(= (rewrite:subset? $xs $ys)
   (foldl-atom $xs True $ok $x (if $ok (rewrite:mem? $x $ys) False)))

(= (rewrite:ctx-restrict $vars $ctx)
   (foldl-atom $vars () $acc $v
     (case (rewrite:lookup $v $ctx)
       (((Found $s) (union-atom $acc (rewrite:one ($v $s))))
        (None $acc)))))

; ============================================================================
; 2. Compact GSLT-driven surface term & context elaboration
; ============================================================================

(= (rewrite:norm-ctx-explicit $ctx)
   (foldl-atom $ctx (PairsOk ()) $st $item
     (case $st
       (((PairsOk $acc)
         (if (rewrite:expr? $item)
           (if (== (size-atom $item) 2)
             (let ($rv $rs) $item
               (case ((rewrite:as-name $rv) (rewrite:as-name $rs))
                 ((((NameOk $v) (NameOk $s)) (PairsOk (union-atom $acc (rewrite:one ($v $s)))))
                  ($bad (RewriteError (MalformedCtxBinding $item))))))
             (RewriteError (MalformedCtxBinding $item)))
           (RewriteError (MalformedCtxBinding $item))))
        ($err $err)))))

(= (rewrite:norm-ctx-short $sort $ctx)
   (foldl-atom $ctx (PairsOk ()) $st $item
     (case $st
       (((PairsOk $acc)
         (case (rewrite:as-name $item)
           (((NameOk $v) (PairsOk (union-atom $acc (rewrite:one ($v $sort)))))
            ($err (RewriteError (MalformedCtxVar $item))))))
        ($err $err)))))

; Normalize a context: accepts either explicit ((x A) (y B)) / (("x" "A") ("y" "B"))
; pairs or, for single-sorted theories, compact name tuples (x y z). Rejects
; non-sequences, non-name entries, duplicates, and unknown sorts cleanly.
(= (rewrite:norm-ctx $T $ctx)
   (if (not (rewrite:seq? $ctx))
     (RewriteError (ExpectedCtxSequence $ctx))
     (let $sorts (algebra:theory-sorts $T)
       (if (== $ctx ()) (CtxOk ())
         (let $first (car-atom $ctx)
           (if (rewrite:expr? $first)
             (case (rewrite:norm-ctx-explicit $ctx)
               (((PairsOk $pairs)
                 (case (algebra:check-ctx $T $pairs)
                   ((Ok (CtxOk $pairs))
                    ($err (RewriteError $err)))))
                ($err $err)))
             (if (not (== (size-atom $sorts) 1))
               (RewriteError ShorthandCtxRequiresSingleSort)
               (case (rewrite:norm-ctx-short (car-atom $sorts) $ctx)
                 (((PairsOk $pairs)
                   (case (algebra:check-ctx $T $pairs)
                     ((Ok (CtxOk $pairs))
                      ($err (RewriteError $err)))))
                  ($err $err))))))))))

(= (rewrite:has-op-arity? $T $op-name $arity)
   (case (algebra:find-op $T $op-name)
     (((Found (Op $n $args $res)) (== (size-atom $args) $arity))
      (None False))))

; Elaborate either explicit algebra terms (Var "x") / (App "Op" (...)) or
; compact surface terms like (Inv (Mult x y)) using only $T and $ctx.
; Handles theories that declare operations literally named "Var" or "App",
; and returns a clean ill-formed sentinel rather than crashing on non-sequences.
(= (rewrite:term $T $ctx $raw)
   (if (== (get-metatype $raw) Symbol)
     (let $s (str:symbol->string $raw)
       (case (rewrite:lookup $s $ctx)
         (((Found $sort) (Var $s))
          (None
            (case (algebra:find-op $T $s)
              (((Found (Op $n () $r)) (App $s ()))
               ($none (Var $s))))))))
     (if (rewrite:expr? $raw)
       (let* (($head (car-atom $raw))
              ($tail (cdr-atom $raw))
              ($arity (size-atom $tail)))
         (if (and (== $head Var) (== $arity 1))
           (let $arg (car-atom $tail)
             (if (rewrite:string? $arg)
               (Var $arg)
               (if (rewrite:has-op-arity? $T "Var" 1)
                 (App "Var" (rewrite:one (rewrite:term $T $ctx $arg)))
                 (if (== (get-metatype $arg) Symbol)
                   (Var (str:symbol->string $arg))
                   (MalformedTerm $raw)))))
           (if (and (== $head App) (== $arity 2))
             (let ($op-arg $list-arg) $tail
               (if (and (rewrite:string? $op-arg) (rewrite:seq? $list-arg))
                 (App $op-arg (map-atom $list-arg $a (rewrite:term $T $ctx $a)))
                 (if (rewrite:has-op-arity? $T "App" 2)
                   (App "App" (map-atom $tail $a (rewrite:term $T $ctx $a)))
                   (MalformedTerm $raw))))
             (case (rewrite:as-name $head)
               (((NameOk $op) (App $op (map-atom $tail $a (rewrite:term $T $ctx $a))))
                ($err (MalformedTerm $raw)))))))
       (MalformedTerm $raw))))

; ============================================================================
; 3. Generic name-independent precedence, LPO, and LPO-compatible total order
; ============================================================================

; Arity-tiered precedence derived purely from $T's operation declarations:
; unary (30) > ternary+ (25) > binary (20) > nullary (10), ties by declaration index.
(= (rewrite:arity-tier $k)
   (if (== $k 1) 30
     (if (== $k 2) 20
       (if (== $k 0) 10 25))))

(= (rewrite:build-prec $T)
   (let $ops (algebra:theory-ops $T)
     (map-atom (range-atom 0 (size-atom $ops)) $i
       (let (Op $name $args $res) (index-atom $ops $i)
         ($name (Prec (rewrite:arity-tier (size-atom $args)) $i))))))

(= (rewrite:prec-gt $prec $f $g)
   (case ((rewrite:lookup $f $prec) (rewrite:lookup $g $prec))
     ((((Found (Prec $tf $if)) (Found (Prec $tg $ig)))
       (if (> $tf $tg) True (if (== $tf $tg) (> $if $ig) False)))
      ($other False))))

(= (rewrite:lpo-gt-all $prec $s $ts)
   (foldl-atom $ts True $ok $t (if $ok (rewrite:lpo-gt $prec $s $t) False)))

(= (rewrite:lpo-some-ge $prec $ss $t)
   (foldl-atom $ss False $yes $s
     (if $yes True (if (== $s $t) True (rewrite:lpo-gt $prec $s $t)))))

(= (rewrite:lpo-lex $prec $ss $ts)
   (if (or (== $ss ()) (== $ts ())) False
     (let* (($s0 (car-atom $ss)) ($t0 (car-atom $ts)))
       (if (== $s0 $t0)
         (rewrite:lpo-lex $prec (cdr-atom $ss) (cdr-atom $ts))
         (rewrite:lpo-gt $prec $s0 $t0)))))

(= (rewrite:lpo-gt $prec $s $t)
   (if (== $s $t) False
     (case $s
       (((Var $v) False)
        ((App $f $ss)
         (case $t
           (((Var $v) (rewrite:occurs? $v $s))
            ((App $g $ts)
             (if (rewrite:lpo-some-ge $prec $ss $t) True
               (if (rewrite:prec-gt $prec $f $g)
                 (rewrite:lpo-gt-all $prec $s $ts)
                 (if (== $f $g)
                   (if (rewrite:lpo-lex $prec $ss $ts)
                     (rewrite:lpo-gt-all $prec $s $ts)
                     False)
                   False))))
            ($other False))))
        ($other False)))))

; Total LPO extension over Sigma U V where every op > every var and vars are
; ordered by str:compare. Strictly extends lpo-gt on all terms, so oriented
; rules (lpo-gt) and ordered permutative rules (total-gt) are jointly
; well-founded and can never cycle.
(= (rewrite:total-gt-all $prec $s $ts)
   (foldl-atom $ts True $ok $t (if $ok (rewrite:total-gt $prec $s $t) False)))

(= (rewrite:total-some-ge $prec $ss $t)
   (foldl-atom $ss False $yes $s
     (if $yes True (if (== $s $t) True (rewrite:total-gt $prec $s $t)))))

(= (rewrite:total-lex $prec $ss $ts)
   (if (and (== $ss ()) (== $ts ())) False
     (if (== $ss ()) False
       (if (== $ts ()) True
         (let* (($s0 (car-atom $ss)) ($t0 (car-atom $ts)))
           (if (== $s0 $t0)
             (rewrite:total-lex $prec (cdr-atom $ss) (cdr-atom $ts))
             (rewrite:total-gt $prec $s0 $t0)))))))

(= (rewrite:total-gt $prec $s $t)
   (if (== $s $t) False
     (case ($s $t)
       ((((Var $u) (Var $v)) (== (str:compare $u $v) 1))
        (((Var $u) (App $g $ts)) False)
        (((App $f $ss) (Var $v)) True)
        (((App $f $ss) (App $g $ts))
         (if (rewrite:total-some-ge $prec $ss $t) True
           (if (rewrite:prec-gt $prec $f $g)
             (rewrite:total-gt-all $prec $s $ts)
             (if (== $f $g)
               (if (rewrite:total-lex $prec $ss $ts)
                 (rewrite:total-gt-all $prec $s $ts)
                 False)
               False))))
        ($other False)))))

; ============================================================================
; 4. Compact DAG proof recipes, variable closing, and budgeted Birkhoff expansion
; ============================================================================

; Recipes mirror Birkhoff rules plus flat chains (RecChain $steps), O(1)
; rule-table references (RecRef $id $subst), and embedded checked proofs.
(= (rewrite:mk-sym $r)
   (case $r
     (((RecRefl $t) (RecRefl $t))
      ((RecSym $q) $q)
      ($other (RecSym $r)))))

(= (rewrite:mk-trans $r1 $r2)
   (case ($r1 $r2)
     ((((RecRefl $a) $q) $q)
      (($q (RecRefl $b)) $q)
      ($other (RecTrans $r1 $r2)))))

(= (rewrite:all-rec-refl? $rs)
   (foldl-atom $rs True $ok $r
     (if $ok (if (rewrite:expr? $r) (== (car-atom $r) RecRefl) False) False)))

(= (rewrite:mk-cong $op $rs)
   (if (rewrite:all-rec-refl? $rs)
     (RecRefl (App $op (map-atom $rs $r (index-atom $r 1))))
     (RecCong $op $rs)))

(= (rewrite:mk-chain $start $steps)
   (if (== $steps ()) (RecRefl $start)
     (if (== (size-atom $steps) 1) (car-atom $steps)
       (RecChain $steps))))

(= (rewrite:subst-recipe $subst $rec)
   (case $rec
     (((RecRefl $t) (RecRefl (algebra:subst-term $subst $t)))
      ((RecAxiom $ax $asub)
       (RecAxiom $ax (map-atom $asub $pair
                       (let ($v $t) $pair ($v (algebra:subst-term $subst $t))))))
      ((RecRef $id $rsub)
       (RecRef $id (map-atom $rsub $pair
                     (let ($v $t) $pair ($v (algebra:subst-term $subst $t))))))
      ((RecProof $p) (RecProof (algebra:subst-proof $subst $p)))
      ((RecSym $q) (RecSym (rewrite:subst-recipe $subst $q)))
      ((RecTrans $q1 $q2) (RecTrans (rewrite:subst-recipe $subst $q1)
                                    (rewrite:subst-recipe $subst $q2)))
      ((RecChain $qs) (RecChain (map-atom $qs $q (rewrite:subst-recipe $subst $q))))
      ((RecCong $op $qs) (RecCong $op (map-atom $qs $q (rewrite:subst-recipe $subst $q))))
      ($other $other))))

(= (rewrite:recipe-vars-acc $rec $acc)
   (case $rec
     (((RecRefl $t) (rewrite:term-vars-acc $t $acc))
      ((RecAxiom $ax $sub)
       (foldl-atom $sub $acc $cur $pair
         (let ($v $t) $pair (rewrite:term-vars-acc $t $cur))))
      ((RecRef $id $sub)
       (foldl-atom $sub $acc $cur $pair
         (let ($v $t) $pair (rewrite:term-vars-acc $t $cur))))
      ((RecProof $p) (rewrite:proof-vars-acc $p $acc))
      ((RecSym $q) (rewrite:recipe-vars-acc $q $acc))
      ((RecTrans $q1 $q2) (rewrite:recipe-vars-acc $q2 (rewrite:recipe-vars-acc $q1 $acc)))
      ((RecChain $qs) (foldl-atom $qs $acc $cur $q (rewrite:recipe-vars-acc $q $cur)))
      ((RecCong $op $qs) (foldl-atom $qs $acc $cur $q (rewrite:recipe-vars-acc $q $cur)))
      ($other $acc))))

(= (rewrite:proof-vars-acc $p $acc)
   (case $p
     (((Refl $t) (rewrite:term-vars-acc $t $acc))
      ((Axiom $ax $sub)
       (foldl-atom $sub $acc $cur $pair
         (let ($v $t) $pair (rewrite:term-vars-acc $t $cur))))
      ((Sym $q) (rewrite:proof-vars-acc $q $acc))
      ((Trans $q1 $q2) (rewrite:proof-vars-acc $q2 (rewrite:proof-vars-acc $q1 $acc)))
      ((Cong $op $ps) (foldl-atom $ps $acc $cur $q (rewrite:proof-vars-acc $q $cur)))
      ($other $acc))))

(= (rewrite:recipe-vars $rec) (rewrite:recipe-vars-acc $rec ()))

(= (rewrite:find-const-of-sort $T $sort)
   (foldl-atom (algebra:theory-ops $T) None $found $op
     (if (== $found None)
       (let (Op $n $args $res) $op
         (if (and (== $args ()) (== $res $sort)) (Found (App $n ())) None))
       $found)))

(= (rewrite:find-var-of-sort $ctx $sort)
   (foldl-atom $ctx None $found $pair
     (if (== $found None)
       (let ($v $s) $pair (if (== $s $sort) (Found (Var $v)) None))
       $found)))

(= (rewrite:close-recipe-vars $T $all-ctx $lhs-ctx $rec)
   (let* (($lhs-names (map-atom $lhs-ctx $p (car-atom $p)))
          ($rvars (rewrite:recipe-vars $rec))
          ($extra (filter-atom $rvars $v (not (rewrite:mem? $v $lhs-names)))))
     (if (== $extra ()) (ClosedRecipe $rec)
       (let $sub
         (foldl-atom $extra (SubOk ()) $st $v
           (case $st
             (((SubOk $pairs)
               (case (rewrite:lookup $v $all-ctx)
                 ((None CannotClose)
                  ((Found $sort)
                   (case (rewrite:find-var-of-sort $lhs-ctx $sort)
                     (((Found $wt) (SubOk (union-atom $pairs (rewrite:one ($v $wt)))))
                      (None
                        (case (rewrite:find-const-of-sort $T $sort)
                          (((Found $ct) (SubOk (union-atom $pairs (rewrite:one ($v $ct)))))
                           (None CannotClose))))))))))
              ($bad $bad))))
         (case $sub
           (((SubOk $pairs) (ClosedRecipe (rewrite:subst-recipe $pairs $rec)))
            ($bad CannotClose)))))))

; Smart Birkhoff constructors for final expanded proof objects.
(= (rewrite:bp-sym $p)
   (case $p
     (((Refl $t) (Refl $t))
      ((Sym $q) $q)
      ($other (Sym $p)))))

(= (rewrite:bp-trans $p1 $p2)
   (case ($p1 $p2)
     ((((Refl $a) $q) $q)
      (($q (Refl $b)) $q)
      ($other (Trans $p1 $p2)))))

(= (rewrite:all-bp-refl? $ps)
   (foldl-atom $ps True $ok $p
     (if $ok (if (rewrite:expr? $p) (== (car-atom $p) Refl) False) False)))

(= (rewrite:bp-cong $op $ps)
   (if (rewrite:all-bp-refl? $ps)
     (Refl (App $op (map-atom $ps $p (index-atom $p 1))))
     (Cong $op $ps)))

; Cycle- and node-budgeted expansion of a recipe DAG into a pure Birkhoff proof.
; $ref-depth decrements ONLY on RecRef expansions (catching any cyclic table cleanly
; without penalizing deep Cong/term trees), RecChain expands iteratively, and
; $budget caps total expanded Birkhoff nodes (blocking exponential DAG bombs).
(= (rewrite:expand-list $table $rs $ref-depth $budget)
   (if (not (rewrite:seq? $rs)) (ExpandError (MalformedRecipe $rs))
     (foldl-atom $rs (ExpListOk () $budget) $st $r
       (case $st
         (((ExpListOk $acc $rem)
           (case (rewrite:expand-recipe $table $r $ref-depth $rem)
             (((ExpOk $p $rem1) (ExpListOk (union-atom $acc (rewrite:one $p)) $rem1))
              ($err $err))))
          ($err $err))))))

(= (rewrite:expand-chain $table $rs $ref-depth $budget)
   (if (not (rewrite:seq? $rs)) (ExpandError (MalformedRecipe $rs))
     (if (== $rs ()) (ExpandError EmptyChain)
       (case (rewrite:expand-recipe $table (car-atom $rs) $ref-depth $budget)
         (((ExpOk $first $rem0)
           (foldl-atom (cdr-atom $rs) (ExpOk $first $rem0) $st $r
             (case $st
               (((ExpOk $acc $rem)
                 (if (<= $rem 0) (ExpandError NodeBudgetExceeded)
                   (case (rewrite:expand-recipe $table $r $ref-depth (- $rem 1))
                     (((ExpOk $p $rem1) (ExpOk (rewrite:bp-trans $acc $p) $rem1))
                      ($err $err)))))
                ($err $err)))))
          ($err $err))))))

(= (rewrite:expand-recipe $table $rec $ref-depth $budget)
   (if (<= $ref-depth 0) (ExpandError DepthExceeded)
     (if (<= $budget 0) (ExpandError NodeBudgetExceeded)
       (case $rec
         (((RecRefl $t) (ExpOk (Refl $t) (- $budget 1)))
          ((RecAxiom $ax $sub) (ExpOk (Axiom $ax $sub) (- $budget 1)))
          ((RecProof $p)
           (let $n (algebra:proof-nodes $p)
             (if (> $n $budget) (ExpandError NodeBudgetExceeded)
               (ExpOk $p (- $budget $n)))))
          ((RecRef $id $sub)
           (case (rewrite:lookup $id $table)
             ((None (ExpandError (UnknownRecipe $id)))
              ((Found $body)
               (case (rewrite:expand-recipe $table $body (- $ref-depth 1) (- $budget 1))
                 (((ExpOk $bp $rem) (ExpOk (algebra:subst-proof $sub $bp) $rem))
                  ($err $err)))))))
          ((RecSym $q)
           (case (rewrite:expand-recipe $table $q $ref-depth (- $budget 1))
             (((ExpOk $p $rem) (ExpOk (rewrite:bp-sym $p) $rem))
              ($err $err))))
          ((RecTrans $q1 $q2)
           (case (rewrite:expand-recipe $table $q1 $ref-depth (- $budget 1))
             (((ExpOk $p1 $rem1)
               (case (rewrite:expand-recipe $table $q2 $ref-depth $rem1)
                 (((ExpOk $p2 $rem2) (ExpOk (rewrite:bp-trans $p1 $p2) $rem2))
                  ($err $err))))
              ($err $err))))
          ((RecChain $qs) (rewrite:expand-chain $table $qs $ref-depth $budget))
          ((RecCong $op $qs)
           (case (rewrite:expand-list $table $qs $ref-depth (- $budget 1))
             (((ExpListOk $ps $rem) (ExpOk (rewrite:bp-cong $op $ps) $rem))
              ($err $err))))
          ($bad (ExpandError (MalformedRecipe $bad))))))))

(= (rewrite:expand-checked $table $rec)
   (rewrite:expand-recipe $table $rec 64 8192))

; ============================================================================
; 5. Matching (unsorted & sort-checked), Robinson unification, and freshening
; ============================================================================

(= (rewrite:match-list $ps $ts $env)
   (if (and (== $ps ()) (== $ts ())) (Matched $env)
     (if (or (== $ps ()) (== $ts ())) NoMatch
       (case (rewrite:match-term (car-atom $ps) (car-atom $ts) $env)
         (((Matched $env1) (rewrite:match-list (cdr-atom $ps) (cdr-atom $ts) $env1))
          (NoMatch NoMatch))))))

(= (rewrite:match-term $pat $term $env)
   (case $pat
     (((Var $v)
       (case (rewrite:lookup $v $env)
         ((None (Matched (cons-atom ($v $term) $env)))
          ((Found $prev) (if (== $prev $term) (Matched $env) NoMatch)))))
      ((App $f $pargs)
       (case $term
         (((App $g $targs)
           (if (and (== $f $g) (== (size-atom $pargs) (size-atom $targs)))
             (rewrite:match-list $pargs $targs $env)
             NoMatch))
          ($other NoMatch))))
      ($other NoMatch))))

; Sort-checked one-way matching for direct By/Use steps in multi-sorted theories.
(= (rewrite:match-sorted-list $T $ctx $rctx $ps $ts $env)
   (if (and (== $ps ()) (== $ts ())) (Matched $env)
     (if (or (== $ps ()) (== $ts ())) NoMatch
       (case (rewrite:match-sorted $T $ctx $rctx (car-atom $ps) (car-atom $ts) $env)
         (((Matched $env1) (rewrite:match-sorted-list $T $ctx $rctx (cdr-atom $ps) (cdr-atom $ts) $env1))
          (NoMatch NoMatch))))))

(= (rewrite:match-sorted $T $ctx $rctx $pat $term $env)
   (case $pat
     (((Var $v)
       (case (rewrite:lookup $v $env)
         ((None
           (case ((rewrite:lookup $v $rctx) (algebra:term-sort $T $ctx $term))
             ((((Found $want) (Sort $got))
               (if (== $want $got) (Matched (cons-atom ($v $term) $env)) NoMatch))
              ($other NoMatch))))
          ((Found $prev) (if (== $prev $term) (Matched $env) NoMatch)))))
      ((App $f $pargs)
       (case $term
         (((App $g $targs)
           (if (and (== $f $g) (== (size-atom $pargs) (size-atom $targs)))
             (rewrite:match-sorted-list $T $ctx $rctx $pargs $targs $env)
             NoMatch))
          ($other NoMatch))))
      ($other NoMatch))))

(= (rewrite:apply-subst $subst $t) (algebra:subst-term $subst $t))

(= (rewrite:compose-subst $v $t $subst)
   (cons-atom ($v $t)
     (map-atom $subst $pair
       (let ($k $val) $pair ($k (rewrite:apply-subst (rewrite:one ($v $t)) $val))))))

(= (rewrite:unify-list $T $ctx $xs $ys $subst)
   (if (and (== $xs ()) (== $ys ())) (Unified $subst)
     (if (or (== $xs ()) (== $ys ())) NoUnify
       (case (rewrite:unify $T $ctx (car-atom $xs) (car-atom $ys) $subst)
         (((Unified $s1) (rewrite:unify-list $T $ctx (cdr-atom $xs) (cdr-atom $ys) $s1))
          (NoUnify NoUnify))))))

(= (rewrite:unify $T $ctx $s0 $t0 $subst)
   (let* (($s (rewrite:apply-subst $subst $s0))
          ($t (rewrite:apply-subst $subst $t0)))
     (if (== $s $t) (Unified $subst)
       (case ($s $t)
         ((((Var $v) $u)
           (if (rewrite:occurs? $v $u) NoUnify
             (case ((algebra:term-sort $T $ctx $s) (algebra:term-sort $T $ctx $u))
               ((((Sort $s1) (Sort $s2))
                 (if (== $s1 $s2) (Unified (rewrite:compose-subst $v $u $subst)) NoUnify))
                ($other NoUnify)))))
          (($u (Var $v))
           (if (rewrite:occurs? $v $u) NoUnify
             (case ((algebra:term-sort $T $ctx $u) (algebra:term-sort $T $ctx $t))
               ((((Sort $s1) (Sort $s2))
                 (if (== $s1 $s2) (Unified (rewrite:compose-subst $v $u $subst)) NoUnify))
                ($other NoUnify)))))
          (((App $f $ss) (App $g $ts))
           (if (and (== $f $g) (== (size-atom $ss) (size-atom $ts)))
             (rewrite:unify-list $T $ctx $ss $ts $subst)
             NoUnify))
          ($other NoUnify))))))

(= (rewrite:id-subst $ctx)
   (map-atom $ctx $pair (let ($v $s) $pair ($v (Var $v)))))

(= (rewrite:rename-rule (Rule $id $ctx $l $r) $prefix)
   (let* (($sub (map-atom $ctx $pair
                  (let ($v $s) $pair ($v (Var (str:concat $prefix $v))))))
          ($ctx1 (map-atom $ctx $pair
                   (let ($v $s) $pair ((str:concat $prefix $v) $s)))))
     (RenamedRule $id $ctx1 (algebra:subst-term $sub $l) (algebra:subst-term $sub $r) $sub)))

(= (rewrite:canon-rule-vars $ctx $l $r $rec)
   (let* (($order (rewrite:term-vars $l))
          ($sub (map-atom (range-atom 0 (size-atom $order)) $i
                  ((index-atom $order $i) (Var (format-args "v{}" ($i))))))
          ($ctx1 (map-atom (range-atom 0 (size-atom $order)) $i
                   (let $old (index-atom $order $i)
                     (let (Found $s) (rewrite:lookup $old $ctx)
                       ((format-args "v{}" ($i)) $s))))))
     (CanonRule $ctx1 (algebra:subst-term $sub $l) (algebra:subst-term $sub $r)
                (rewrite:subst-recipe $sub $rec))))

; ============================================================================
; 6. Recipe-carrying term normalization (oriented rules + LPO-compatible perms)
; ============================================================================

(= (rewrite:try-rules-root $rules $term)
   (foldl-atom $rules NoStep $res $rule
     (if (== $res NoStep)
       (let (Rule $id $ctx $l $r) $rule
         (case (rewrite:match-term $l $term ())
           (((Matched $env)
             (Stepped (algebra:subst-term $env $r) (RecRef $id $env)))
            (NoMatch NoStep))))
       $res)))

; Permutative equations fire ONLY when strictly decreasing under total-gt $prec,
; which strictly extends lpo-gt $prec so rules U perms is strictly terminating.
; Checks l -> r first, then falls back to r -> l whenever l -> r does not fire
; (handling non-involutive cyclic permutative laws like T(x,y,z) = T(y,z,x)).
(= (rewrite:try-perms-root $prec $perms $term)
   (foldl-atom $perms NoStep $res $peq
     (if (== $res NoStep)
       (let* (((PermEq $id $ctx $l $r) $peq)
              ($fwd
                (case (rewrite:match-term $l $term ())
                  (((Matched $env)
                    (let $cand (algebra:subst-term $env $r)
                      (if (rewrite:total-gt $prec $term $cand)
                        (Stepped $cand (RecRef $id $env))
                        NoStep)))
                   (NoMatch NoStep)))))
         (if (not (== $fwd NoStep)) $fwd
           (case (rewrite:match-term $r $term ())
             (((Matched $env2)
               (let $cand2 (algebra:subst-term $env2 $l)
                 (if (rewrite:total-gt $prec $term $cand2)
                   (Stepped $cand2 (rewrite:mk-sym (RecRef $id $env2)))
                   NoStep)))
              (NoMatch NoStep)))))
       $res)))

; Direct single-recipe sort-checked step (used by rewrite:calc for By/Use steps).
; Handles both compound terms and bare variables at root.
(= (rewrite:try-direct-root $T $ctx $rctx $l $r $rec $term)
   (case (rewrite:match-sorted $T $ctx $rctx $l $term ())
     (((Matched $env)
       (Stepped (algebra:subst-term $env $r) (rewrite:subst-recipe $env $rec)))
      (NoMatch NoStep))))

(= (rewrite:step-direct-args $T $ctx $rctx $l $r $rec $op $args $idx)
   (if (>= $idx (size-atom $args)) NoStep
     (let $a (index-atom $args $idx)
       (case (rewrite:step-direct $T $ctx $rctx $l $r $rec $a)
         (((Stepped $a1 $ra)
           (let* (($args1 (rewrite:replace-at $args $idx $a1))
                  ($rs (map-atom (range-atom 0 (size-atom $args)) $i
                         (if (== $i $idx) $ra (RecRefl (index-atom $args $i))))))
             (Stepped (App $op $args1) (rewrite:mk-cong $op $rs))))
          (NoStep (rewrite:step-direct-args $T $ctx $rctx $l $r $rec $op $args (+ $idx 1))))))))

(= (rewrite:step-direct $T $ctx $rctx $l $r $rec $term)
   (case $term
     (((Var $v) (rewrite:try-direct-root $T $ctx $rctx $l $r $rec $term))
      ((App $op $args)
       (case (rewrite:step-direct-args $T $ctx $rctx $l $r $rec $op $args 0)
         (((Stepped $t1 $r1) (Stepped $t1 $r1))
          (NoStep (rewrite:try-direct-root $T $ctx $rctx $l $r $rec $term)))))
      ($other NoStep))))

(= (rewrite:step-args $prec $rules $perms $op $args $idx)
   (if (>= $idx (size-atom $args)) NoStep
     (let $a (index-atom $args $idx)
       (case (rewrite:step-once $prec $rules $perms $a)
         (((Stepped $a1 $ra)
           (let* (($args1 (rewrite:replace-at $args $idx $a1))
                  ($rs (map-atom (range-atom 0 (size-atom $args)) $i
                         (if (== $i $idx) $ra (RecRefl (index-atom $args $i))))))
             (Stepped (App $op $args1) (rewrite:mk-cong $op $rs))))
          (NoStep (rewrite:step-args $prec $rules $perms $op $args (+ $idx 1))))))))

; Outermost-first oriented rules (minimizing Cong wrappers and proof size),
; falling back to subterm reduction and then LPO-compatible permutative rules.
(= (rewrite:step-once $prec $rules $perms $term)
   (case $term
     (((Var $v) NoStep)
      ((App $op $args)
       (case (rewrite:try-rules-root $rules $term)
         (((Stepped $t1 $r1) (Stepped $t1 $r1))
          (NoStep
            (case (rewrite:step-args $prec $rules $perms $op $args 0)
              (((Stepped $t2 $r2) (Stepped $t2 $r2))
               (NoStep (rewrite:try-perms-root $prec $perms $term))))))))
      ($other NoStep))))

; Exact fuel semantics: check NoStep BEFORE charging fuel, so an n-step
; normalization succeeds with fuel == n and fails cleanly with fuel == n - 1.
; Steps accumulate in a flat list (RecChain) so long runs never exceed depth.
(= (rewrite:norm-loop $prec $rules $perms $start $cur $step-recs $steps $fuel)
   (case (rewrite:step-once $prec $rules $perms $cur)
     ((NoStep (NormDone $cur (rewrite:mk-chain $start (reverse $step-recs)) $steps $fuel))
      ((Stepped $next $sr)
       (if (<= $fuel 0)
         (NormOutOfFuel $cur (rewrite:mk-chain $start (reverse $step-recs)) $steps)
         (rewrite:norm-loop $prec $rules $perms $start $next (cons-atom $sr $step-recs)
                            (+ $steps 1) (- $fuel 1)))))))

(= (rewrite:norm-term $prec $rules $perms $term $fuel)
   (rewrite:norm-loop $prec $rules $perms $term $term () 0 $fuel))

; ============================================================================
; 7. Recipe-carrying Knuth-Bendix completion over an assembled GSLT Theory
; ============================================================================

(= (rewrite:nonvar-sites $term $path)
   (case $term
     (((Var $v) ())
      ((App $op $args)
       (let $here (rewrite:one (Subsite $term $path))
         (foldl-atom (range-atom 0 (size-atom $args)) $here $acc $i
           (let $child-path (union-atom $path (rewrite:one (Frame $op $i $args)))
             (union-atom $acc (rewrite:nonvar-sites (index-atom $args $i) $child-path))))))
      ($other ()))))

(= (rewrite:plug-path $path $replacement)
   (foldl-atom (reverse $path) $replacement $cur $frame
     (let (Frame $op $idx $args) $frame
       (App $op (rewrite:replace-at $args $idx $cur)))))

(= (rewrite:cong-path $path $subrec)
   (foldl-atom (reverse $path) $subrec $cur $frame
     (let (Frame $op $idx $args) $frame
       (let $rs (map-atom (range-atom 0 (size-atom $args)) $i
                  (if (== $i $idx) $cur (RecRefl (index-atom $args $i))))
         (rewrite:mk-cong $op $rs)))))

(= (rewrite:subst-path $subst $path)
   (map-atom $path $frame
     (let (Frame $op $idx $args) $frame
       (Frame $op $idx (map-atom $args $a (algebra:subst-term $subst $a))))))

(= (rewrite:cp-one-way $T $r1-raw $r2-raw $proper-only)
   (let* (((RenamedRule $id1 $ctx1 $l1 $r1 $sub1) (rewrite:rename-rule $r1-raw "a_"))
          ((RenamedRule $id2 $ctx2 $l2 $r2 $sub2) (rewrite:rename-rule $r2-raw "b_"))
          ($both-ctx (union-atom $ctx1 $ctx2))
          ($sites (rewrite:nonvar-sites $l2 ())))
     (foldl-atom $sites () $acc $site
       (let (Subsite $sub $path) $site
         (if (and $proper-only (== $path ())) $acc
           (case (rewrite:unify $T $both-ctx $l1 $sub ())
             ((NoUnify $acc)
              ((Unified $theta)
               (let* (($path1 (rewrite:subst-path $theta $path))
                      ($left-t (rewrite:plug-path $path1 (algebra:subst-term $theta $r1)))
                      ($right-t (algebra:subst-term $theta $r2)))
                 (if (== $left-t $right-t) $acc
                   (let* (($theta1 (map-atom $sub1 $pair
                                     (let ($v $t) $pair ($v (algebra:subst-term $theta $t)))))
                          ($theta2 (map-atom $sub2 $pair
                                     (let ($v $t) $pair ($v (algebra:subst-term $theta $t)))))
                          ($q1 (rewrite:cong-path $path1 (RecRef $id1 $theta1)))
                          ($q2 (RecRef $id2 $theta2))
                          ($cp-rec (rewrite:mk-trans (rewrite:mk-sym $q1) $q2)))
                     (union-atom $acc (rewrite:one (Pending $both-ctx $left-t $right-t $cp-rec))))))))))))))

(= (rewrite:cp-pair $T $r1 $r2)
   (union-atom (rewrite:cp-one-way $T $r1 $r2 False)
               (rewrite:cp-one-way $T $r2 $r1 False)))

(= (rewrite:cp-against-all $T $new $rules)
   (let $self (rewrite:cp-one-way $T $new $new True)
     (foldl-atom $rules $self $acc $old
       (union-atom $acc (rewrite:cp-pair $T $new $old)))))

; Overlap binary commutativity PermEq (f(x, y) = f(y, x)) against small
; (size <= 5) non-associativity rules (e.g. LeftUnit, LeftInv) during KB so
; direct symmetric laws like RightUnit are derived without triggering an
; infinite AC-permutation cascade on associative/3-variable rules.
(= (rewrite:cp-perm-into-rule $T $peq $rule)
   (case (rewrite:comm-op? $peq)
     ((None ())
      ((Found ($cid $cop $cx $cy))
       (case (rewrite:assoc-rule? $cop $rule)
         (((Found $a) ())
          (None
            (let (Rule $rid $rctx $rl $rr) $rule
              (if (> (rewrite:term-size $rl) 5) ()
                (let (PermEq $pid $pctx $pl $pr) $peq
                  (rewrite:cp-one-way $T (Rule $pid $pctx $pl $pr) $rule False)))))))))))

(= (rewrite:cp-perms-with-rule $T $perms $rule)
   (foldl-atom $perms () $acc $peq
     (union-atom $acc (rewrite:cp-perm-into-rule $T $peq $rule))))

(= (rewrite:cp-perm-with-rules $T $peq $rules)
   (foldl-atom $rules () $acc $rule
     (union-atom $acc (rewrite:cp-perm-into-rule $T $peq $rule))))

(= (rewrite:pending-weight (Pending $ctx $l $r $rec))
   (+ (rewrite:term-size $l) (rewrite:term-size $r)))

(= (rewrite:pick-smallest $pending)
   (let* (($first (car-atom $pending))
          ($best-idx
            (car-atom
              (foldl-atom (range-atom 0 (size-atom $pending)) (0 (rewrite:pending-weight $first)) $st $i
                (let* ((($bi $bw) $st)
                       ($w (rewrite:pending-weight (index-atom $pending $i))))
                  (if (< $w $bw) ($i $w) $st)))))
          ($picked (index-atom $pending $best-idx))
          ($rest (foldl-atom (range-atom 0 (size-atom $pending)) () $acc $i
                   (if (== $i $best-idx) $acc
                     (union-atom $acc (rewrite:one (index-atom $pending $i)))))))
     (Picked $picked $rest)))

(= (rewrite:pending-has? $pending $l $r)
   (foldl-atom $pending False $yes $item
     (if $yes True
       (let (Pending $c $pl $pr $pp) $item
         (or (and (== $pl $l) (== $pr $r)) (and (== $pl $r) (== $pr $l)))))))

(= (rewrite:merge-pending $base $more)
   (foldl-atom $more $base $acc $item
     (let (Pending $c $l $r $p) $item
       (if (or (== $l $r) (rewrite:pending-has? $acc $l $r))
         $acc
         (union-atom $acc (rewrite:one $item))))))

(= (rewrite:reducible? $prec $rule $term)
   (not (== (rewrite:step-once $prec (rewrite:one $rule) () $term) NoStep)))

(= (rewrite:inter-reduce $prec $new $rules $table $next-id $fuel)
   (foldl-atom $rules (IRDone () () $table $next-id $fuel) $st $old
     (case $st
       (((IRDone $kept $requeued $tbl $nid $rem)
         (if (<= $rem 0) IROutOfFuel
           (let (Rule $oid $octx $ol $or) $old
             (if (rewrite:reducible? $prec $new $ol)
               (IRDone $kept
                       (union-atom $requeued
                         (rewrite:one (Pending $octx $ol $or (RecRef $oid (rewrite:id-subst $octx)))))
                       $tbl $nid (- $rem 1))
               (case (rewrite:norm-term $prec (cons-atom $new $rules) () $or $rem)
                 (((NormDone $or1 $rr $s $rem1)
                   (if (== $or1 $or)
                     (IRDone (union-atom $kept (rewrite:one $old)) $requeued $tbl $nid $rem1)
                     (let* (($new-rec (rewrite:mk-trans (RecRef $oid (rewrite:id-subst $octx)) $rr))
                            ($tbl1 (cons-atom ($nid $new-rec) $tbl))
                            ($old1 (Rule $nid $octx $ol $or1)))
                       (IRDone (union-atom $kept (rewrite:one $old1)) $requeued $tbl1 (+ $nid 1) $rem1))))
                  ((NormOutOfFuel $t $p $s) IROutOfFuel)))))))
        (IROutOfFuel IROutOfFuel)))))

(= (rewrite:perm-exists? $perms $l $r)
   (foldl-atom $perms False $yes $peq
     (if $yes True
       (let (PermEq $id $ctx $pl $pr) $peq
         (or (and (== $pl $l) (== $pr $r)) (and (== $pl $r) (== $pr $l)))))))

; Synthesize left-commutativity f(a, f(b, c)) = f(b, f(a, c)) as an O(1) recipe
; whenever $T has binary commutativity and right-associativity for the same op.
(= (rewrite:comm-op? (PermEq $id $ctx $l $r))
   (case ($l $r)
     ((((App $f ((Var $x) (Var $y))) (App $g ((Var $y2) (Var $x2))))
       (if (and (== $f $g) (and (== $x $x2) (and (== $y $y2) (not (== $x $y)))))
         (Found ($id $f $x $y))
         None))
      ($other None))))

(= (rewrite:assoc-rule? $op (Rule $id $ctx $l $r))
   (case ($l $r)
     ((((App $f1 ((App $f2 ((Var $a) (Var $b))) (Var $c)))
        (App $f3 ((Var $a2) (App $f4 ((Var $b2) (Var $c2))))))
       (if (and (== $f1 $op) (and (== $f2 $op) (and (== $f3 $op) (and (== $f4 $op)
           (and (== $a $a2) (and (== $b $b2) (and (== $c $c2)
           (and (not (== $a $b)) (and (not (== $b $c)) (not (== $a $c)))))))))))
         (Found ($id $a $b $c $ctx))
         None))
      ($other None))))

; Post-completion commutativity closure (O(1) recipes, zero KB cascade):
; for each binary commutativity PermEq f(x, y) = f(y, x) and each oriented rule
; f(u, f(v, w)) -> rhs, derive f(u, f(w, v)) -> rhs when strictly LPO-decreasing.
(= (rewrite:rule-exists? $rules $l $r)
   (foldl-atom $rules False $yes $rule
     (if $yes True
       (let (Rule $id $ctx $rl $rr) $rule (and (== $rl $l) (== $rr $r))))))

(= (rewrite:derive-comm-inner $prec $rules $perms $table $next-id)
   (foldl-atom $perms ($rules $table $next-id) $st $peq
     (case (rewrite:comm-op? $peq)
       ((None $st)
        ((Found ($cid $cop $cx $cy))
         (foldl-atom $rules $st $st2 $rule
           (let ($r2 $t2 $nid2) $st2
             (let (Rule $rid $rctx $rl $rr) $rule
               (case $rl
                 (((App $f1 ($u (App $f2 ($v $w))))
                   (if (and (== $f1 $cop) (and (== $f2 $cop) (not (== $v $w))))
                     (let $nl (App $cop ($u (App $cop ($w $v))))
                       (if (rewrite:lpo-gt $prec $nl $rr)
                         (let* (($p-comm (RecRef $cid (($cx $w) ($cy $v))))
                                ($p-inner (rewrite:mk-cong $cop ((RecRefl $u) $p-comm)))
                                ($p-rule (RecRef $rid (rewrite:id-subst $rctx)))
                                ($rec (rewrite:mk-trans $p-inner $p-rule))
                                ((CanonRule $cctx $cl $cr $ccrec) (rewrite:canon-rule-vars $rctx $nl $rr $rec)))
                           (if (rewrite:rule-exists? $r2 $cl $cr) $st2
                             (let* (($t3 (cons-atom ($nid2 $ccrec) $t2))
                                    ($nr (Rule $nid2 $cctx $cl $cr)))
                               ((union-atom $r2 (rewrite:one $nr)) $t3 (+ $nid2 1)))))
                         $st2))
                     $st2))
                  ($other $st2)))))))))))

(= (rewrite:derive-left-comm $rules $perms $table $next-id)
   (foldl-atom $perms ($perms $table $next-id) $st $peq
     (case (rewrite:comm-op? $peq)
       ((None $st)
        ((Found ($cid $op $cx $cy))
         (foldl-atom $rules $st $st2 $rule
           (let ($p2 $t2 $nid2) $st2
             (case (rewrite:assoc-rule? $op $rule)
               ((None $st2)
                ((Found ($aid $a $b $c $actx))
                 (let* (($lhs (App $op ((Var $a) (App $op ((Var $b) (Var $c))))))
                        ($rhs (App $op ((Var $b) (App $op ((Var $a) (Var $c)))))))
                   (if (rewrite:perm-exists? $p2 $lhs $rhs) $st2
                     (let* (($p-sym-assoc (rewrite:mk-sym (RecRef $aid (($a (Var $a)) ($b (Var $b)) ($c (Var $c))))))
                            ($p-comm-ab (RecRef $cid (($cx (Var $a)) ($cy (Var $b)))))
                            ($p-cong (rewrite:mk-cong $op ($p-comm-ab (RecRefl (Var $c)))))
                            ($p-assoc-ba (RecRef $aid (($a (Var $b)) ($b (Var $a)) ($c (Var $c)))))
                            ($lc-rec (rewrite:mk-trans $p-sym-assoc (rewrite:mk-trans $p-cong $p-assoc-ba)))
                            ($t3 (cons-atom ($nid2 $lc-rec) $t2))
                            ($new-peq (PermEq $nid2 $actx $lhs $rhs)))
                       ((union-atom $p2 (rewrite:one $new-peq)) $t3 (+ $nid2 1)))))))))))))))

(= (rewrite:orient-and-add $T $prec $rules $perms $table $pending $unoriented $next-id $init-fuel $cps $fuel $ctx $l1 $r1 $rec12)
   (let $dir (if (rewrite:lpo-gt $prec $l1 $r1) LtoR
               (if (rewrite:lpo-gt $prec $r1 $l1) RtoL None))
     (case $dir
       ((LtoR
         (let* (($lctx (rewrite:ctx-restrict (rewrite:term-vars $l1) $ctx))
                ($r-ok (rewrite:subset? (rewrite:term-vars $r1) (rewrite:term-vars $l1))))
           (if (not $r-ok)
             (rewrite:kb-loop $T $prec $rules $perms $table $pending
                              (union-atom $unoriented (rewrite:one (Unoriented $ctx $l1 $r1)))
                              $next-id $init-fuel (+ $cps 1) (- $fuel 1))
             (case (rewrite:close-recipe-vars $T $ctx $lctx $rec12)
               ((CannotClose
                 (rewrite:kb-loop $T $prec $rules $perms $table $pending
                                  (union-atom $unoriented (rewrite:one (Unoriented $ctx $l1 $r1)))
                                  $next-id $init-fuel (+ $cps 1) (- $fuel 1)))
                ((ClosedRecipe $cr-rec)
                 (let* (((CanonRule $cctx $cl $cr $ccrec) (rewrite:canon-rule-vars $lctx $l1 $r1 $cr-rec))
                        ($tbl1 (cons-atom ($next-id $ccrec) $table))
                        ($new (Rule $next-id $cctx $cl $cr)))
                   (case (rewrite:inter-reduce $prec $new $rules $tbl1 (+ $next-id 1) (- $fuel 1))
                     ((IROutOfFuel
                       (System $T $prec $rules $perms $table
                         (CompleteStats OutOfFuel $init-fuel (+ $cps 1) (size-atom $rules) (size-atom $perms))))
                      ((IRDone $kept $requeued $tbl2 $nid2 $rem1)
                       (let* (($rr-cps (rewrite:cp-against-all $T $new $kept))
                              ($pr-cps (rewrite:cp-perms-with-rule $T $perms $new))
                              ($next-pending
                                (rewrite:merge-pending
                                  (rewrite:merge-pending
                                    (rewrite:merge-pending $pending $requeued) $rr-cps) $pr-cps)))
                         (if (<= $rem1 0)
                           (System $T $prec (cons-atom $new $kept) $perms $tbl2
                             (CompleteStats OutOfFuel $init-fuel (+ $cps 1) (+ 1 (size-atom $kept)) (size-atom $perms)))
                           (rewrite:kb-loop $T $prec (cons-atom $new $kept) $perms $tbl2
                             $next-pending $unoriented $nid2 $init-fuel (+ $cps 1) (- $rem1 1))))))))))))))
        (RtoL
         (rewrite:orient-and-add $T $prec $rules $perms $table $pending $unoriented $next-id $init-fuel $cps $fuel
                                 $ctx $r1 $l1 (rewrite:mk-sym $rec12)))
        (None
         (let* (($vl (rewrite:term-vars $l1)) ($vr (rewrite:term-vars $r1))
                ($same-vars (and (rewrite:subset? $vl $vr) (rewrite:subset? $vr $vl)))
                ($lctx (rewrite:ctx-restrict $vl $ctx)))
           (if $same-vars
             (case (rewrite:close-recipe-vars $T $ctx $lctx $rec12)
               (((ClosedRecipe $cr-rec)
                 (let* (((CanonRule $cctx $cl $cr $ccrec) (rewrite:canon-rule-vars $lctx $l1 $r1 $cr-rec)))
                   (if (rewrite:perm-exists? $perms $cl $cr)
                     (rewrite:kb-loop $T $prec $rules $perms $table $pending $unoriented
                                      $next-id $init-fuel (+ $cps 1) (- $fuel 1))
                     (let* (($tbl1 (cons-atom ($next-id $ccrec) $table))
                            ($peq (PermEq $next-id $cctx $cl $cr))
                            ($perms1 (union-atom $perms (rewrite:one $peq)))
                            ($pr-cps (rewrite:cp-perm-with-rules $T $peq $rules))
                            ($next-pending (rewrite:merge-pending $pending $pr-cps)))
                       (rewrite:kb-loop $T $prec $rules $perms1 $tbl1 $next-pending $unoriented
                                        (+ $next-id 1) $init-fuel (+ $cps 1) (- $fuel 1))))))
                (CannotClose
                 (rewrite:kb-loop $T $prec $rules $perms $table $pending
                                  (union-atom $unoriented (rewrite:one (Unoriented $ctx $l1 $r1)))
                                  $next-id $init-fuel (+ $cps 1) (- $fuel 1)))))
             (rewrite:kb-loop $T $prec $rules $perms $table $pending
                              (union-atom $unoriented (rewrite:one (Unoriented $ctx $l1 $r1)))
                              $next-id $init-fuel (+ $cps 1) (- $fuel 1)))))))))

(= (rewrite:kb-loop $T $prec $rules $perms $table $pending $unoriented $next-id $init-fuel $cps $fuel)
   (if (<= $fuel 0)
     (System $T $prec $rules $perms $table
       (CompleteStats OutOfFuel $init-fuel $cps (size-atom $rules) (size-atom $perms)))
     (if (== $pending ())
       (let* ((($perms-final $tbl1 $nid1) (rewrite:derive-left-comm $rules $perms $table $next-id))
              (($rules-final $tbl-final $nid-final) (rewrite:derive-comm-inner $prec $rules $perms-final $tbl1 $nid1))
              ($spent (- $init-fuel $fuel))
              ($status (if (not (== $unoriented ())) Partial
                         (if (== $perms-final ()) Saturated SaturatedOrdered))))
         (System $T $prec $rules-final $perms-final $tbl-final
           (CompleteStats $status $spent $cps (size-atom $rules-final) (size-atom $perms-final))))
       (let (Picked (Pending $ctx $l $r $rec) $rest) (rewrite:pick-smallest $pending)
         (case (rewrite:norm-term $prec $rules () $l $fuel)
           (((NormOutOfFuel $lt $lp $ls)
             (System $T $prec $rules $perms $table
               (CompleteStats OutOfFuel $init-fuel $cps (size-atom $rules) (size-atom $perms))))
            ((NormDone $l1 $rl $ls $rem1)
             (case (rewrite:norm-term $prec $rules () $r $rem1)
               (((NormOutOfFuel $rt $rp $rs)
                 (System $T $prec $rules $perms $table
                   (CompleteStats OutOfFuel $init-fuel $cps (size-atom $rules) (size-atom $perms))))
                ((NormDone $r1 $rr $rs $rem2)
                 (if (== $l1 $r1)
                   (rewrite:kb-loop $T $prec $rules $perms $table $rest $unoriented $next-id
                                    $init-fuel (+ $cps 1) (- $rem2 1))
                   (let $rec12 (rewrite:mk-trans (rewrite:mk-sym $rl) (rewrite:mk-trans $rec $rr))
                     (rewrite:orient-and-add $T $prec $rules $perms $table $rest $unoriented $next-id
                                             $init-fuel $cps $rem2 $ctx $l1 $r1 $rec12)))))))))))))

(= (rewrite:complete $T $fuel)
   (if (not (rewrite:theory? $T))
     (RewriteError (NotATheory $T))
     (if (<= $fuel 0)
       (System $T (rewrite:build-prec $T) () () () (CompleteStats OutOfFuel 0 0 0 0))
       (let* (($prec (rewrite:build-prec $T))
              ($pending (map-atom (algebra:theory-eqs $T) $eq
                          (let (Eq $en $vars $l $r) $eq
                            (Pending $vars $l $r (RecAxiom $en (rewrite:id-subst $vars)))))))
         (rewrite:kb-loop $T $prec () () () $pending () 1 $fuel 0 $fuel)))))

; ============================================================================
; 8. Public normalization, automatic proving, calculational authoring, and maps
; ============================================================================

(= (rewrite:system-status (System $T $prec $rules $perms $table (CompleteStats $st $s $c $rc $pc))) $st)
(= (rewrite:system-rules (System $T $prec $rules $perms $table $stats)) $rules)
(= (rewrite:system-perms (System $T $prec $rules $perms $table $stats)) $perms)
(= (rewrite:system-stats (System $T $prec $rules $perms $table $stats)) $stats)
(= (rewrite:result-theorem (RewriteProved $thm $stats)) $thm)
(= (rewrite:result-stats (RewriteProved $thm $stats)) $stats)
(= (rewrite:result-stats (NotJoined $a $b $stats)) $stats)

(= (rewrite:normalize $system $raw-ctx $raw-term $fuel)
   (case $system
     (((System $T $prec $rules $perms $table $cstats)
       (if (<= $fuel 0)
         (OutOfFuel Normalize 0)
         (case (rewrite:norm-ctx $T $raw-ctx)
           (((CtxOk $ctx)
             (let $term (rewrite:term $T $ctx $raw-term)
               (case (algebra:term-sort $T $ctx $term)
                 (((Sort $s)
                   (case (rewrite:norm-term $prec $rules $perms $term $fuel)
                     (((NormOutOfFuel $cur $rec $steps) (OutOfFuel Normalize $steps))
                      ((NormDone $nf $rec $steps $rem)
                       (case (rewrite:expand-checked $table $rec)
                         (((ExpOk $proof $rem-budget)
                           (case (algebra:check-proof $T $ctx $term $nf $proof)
                             (((CheckedProof $ct $cc $cl $cr $cp $nodes)
                               (Normalized $nf $cp $steps $nodes))
                              ($err (RewriteError (ReconstructionCheckFailed $err))))))
                          ($err (RewriteError $err))))))))
                  ($err (RewriteError $err))))))
            ($err $err)))))
      ($bad (RewriteError (NotASystem $bad))))))

(= (rewrite:prove-with $system $thm-name $raw-ctx $raw-lhs $raw-rhs $fuel)
   (case $system
     (((System $T $prec $rules $perms $table $cstats)
       (if (<= $fuel 0)
         (OutOfFuel Prove 0)
         (case (rewrite:norm-ctx $T $raw-ctx)
           (((CtxOk $ctx)
             (case (rewrite:as-name $thm-name)
               (((NameOk $tname)
                 (let* (($lhs (rewrite:term $T $ctx $raw-lhs))
                        ($rhs (rewrite:term $T $ctx $raw-rhs)))
                   (case ((algebra:term-sort $T $ctx $lhs) (algebra:term-sort $T $ctx $rhs))
                     ((((Sort $sl) (Sort $sr))
                       (if (not (== $sl $sr))
                         (RewriteError (GoalSortMismatch $sl $sr))
                         (case (rewrite:norm-term $prec $rules $perms $lhs $fuel)
                           (((NormOutOfFuel $lt $lr $ls) (OutOfFuel ProveLeft $ls))
                            ((NormDone $nf1 $r1 $s1 $rem1)
                             (case (rewrite:norm-term $prec $rules $perms $rhs $rem1)
                               (((NormOutOfFuel $rt $rr $rs) (OutOfFuel ProveRight (+ $s1 $rs)))
                                ((NormDone $nf2 $r2 $s2 $rem2)
                                 (let $steps (+ $s1 $s2)
                                   (if (== $nf1 $nf2)
                                     (let $rec (rewrite:mk-trans $r1 (rewrite:mk-sym $r2))
                                       (case (rewrite:expand-checked $table $rec)
                                         (((ExpOk $proof $rem-budget)
                                           (case (algebra:prove $T $tname $ctx $lhs $rhs $proof)
                                             (((Theorem $tn $tT $tc $tl $tr $tp $nodes)
                                               (RewriteProved (Theorem $tn $tT $tc $tl $tr $tp $nodes)
                                                 (RewriteStats $steps (size-atom $rules) (size-atom $perms) $nodes)))
                                              ($err (RewriteError (CheckProofFailed $err))))))
                                          ($err (RewriteError $err)))))
                                     (NotJoined $nf1 $nf2
                                       (RewriteStats $steps (size-atom $rules) (size-atom $perms) 0))))))))))))
                      ($err (RewriteError (IllSortedGoal $err)))))))
                ($err $err))))
            ($err $err)))))
      ($bad (RewriteError (NotASystem $bad))))))

(= (rewrite:prove $T $thm-name $raw-ctx $raw-lhs $raw-rhs $fuel)
   (if (<= $fuel 0)
     (OutOfFuel Complete 0)
     (let $sys (rewrite:complete $T $fuel)
       (case $sys
         (((System $sT $prec $rules $perms $table (CompleteStats $status $csteps $cps $rc $pc))
           (if (== $status OutOfFuel)
             (OutOfFuel Complete $csteps)
             (let $rem (- $fuel $csteps)
               (if (<= $rem 0)
                 (OutOfFuel Prove $csteps)
                 (rewrite:prove-with $sys $thm-name $raw-ctx $raw-lhs $raw-rhs $rem)))))
          ($err $err))))))

; Validate direction, verify vars(rhs) <= vars(lhs), and close any proof-only
; variables before allowing a direct By/Use calculational rewrite.
(= (rewrite:prepare-direct $T $all-ctx $l $r $rec)
   (let* (($lvars (rewrite:term-vars $l))
          ($rvars (rewrite:term-vars $r)))
     (if (not (rewrite:subset? $rvars $lvars))
       (RewriteError (UnboundExtraVars $rvars $lvars))
       (let $lctx (rewrite:ctx-restrict $lvars $all-ctx)
         (case (rewrite:close-recipe-vars $T $all-ctx $lctx $rec)
           (((ClosedRecipe $crec) (DirectOk $lctx $l $r $crec))
            (CannotClose (RewriteError (CannotCloseProofVars $all-ctx)))))))))

(= (rewrite:direct-from-eq $T $eq-name $dir)
   (if (not (or (== $dir fwd) (== $dir bwd)))
     (RewriteError (InvalidDirection $dir))
     (case (algebra:find-eq $T $eq-name)
       ((None (RewriteError (UnknownAxiom $eq-name)))
        ((Found (Eq $en $vars $l $r))
         (let $ax (RecAxiom $en (rewrite:id-subst $vars))
           (if (== $dir bwd)
             (rewrite:prepare-direct $T $vars $r $l (rewrite:mk-sym $ax))
             (rewrite:prepare-direct $T $vars $l $r $ax))))))))

(= (rewrite:direct-from-thm $T $thm $dir)
   (if (not (or (== $dir fwd) (== $dir bwd)))
     (RewriteError (InvalidDirection $dir))
     (if (not (if (rewrite:expr? $thm)
                (or (== (car-atom $thm) Theorem) (== (car-atom $thm) TransportedTheorem))
                False))
       (RewriteError (NotATheorem $thm))
       (let* (($tT (algebra:theorem-theory $thm))
              ($ctx (algebra:theorem-ctx $thm))
              ($l (algebra:theorem-lhs $thm))
              ($r (algebra:theorem-rhs $thm))
              ($p (algebra:theorem-proof $thm)))
         (if (not (== $tT $T))
           (RewriteError TheoremTheoryMismatch)
           (case (algebra:check-proof $T $ctx $l $r $p)
             (((CheckedProof $ct $cc $cl $cr $cp $n)
               (if (== $dir bwd)
                 (rewrite:prepare-direct $T $ctx $r $l (RecProof (rewrite:bp-sym $cp)))
                 (rewrite:prepare-direct $T $ctx $l $r (RecProof $cp))))
              ($err (RewriteError (TheoremRecheckFailed $err))))))))))

(= (rewrite:calc-step $system $ctx $cur-sort $cur $step $fuel)
   (let (System $T $prec $rules $perms $table $cstats) $system
     (if (<= $fuel 0)
       (OutOfFuel Calc 0)
       (case $step
         (((Step $raw-target)
           (let $target (rewrite:term $T $ctx $raw-target)
             (case (algebra:term-sort $T $ctx $target)
               (((Sort $ts)
                 (if (not (== $ts $cur-sort))
                   (RewriteError (GoalSortMismatch $cur-sort $ts))
                   (case (rewrite:norm-term $prec $rules $perms $cur $fuel)
                     (((NormOutOfFuel $t $r $s) (OutOfFuel Calc $s))
                      ((NormDone $nf1 $r1 $s1 $rem1)
                       (case (rewrite:norm-term $prec $rules $perms $target $rem1)
                         (((NormOutOfFuel $t $r $s) (OutOfFuel Calc (+ $s1 $s)))
                          ((NormDone $nf2 $r2 $s2 $rem2)
                           (if (== $nf1 $nf2)
                             (CalcOk $target (rewrite:mk-trans $r1 (rewrite:mk-sym $r2)) (+ $s1 $s2) $rem2)
                             (CalcFailed StepNotJoined $cur $target $nf1 $nf2))))))))))
                ($err (RewriteError $err))))))
          ((By $eq-name $dir)
           (case (rewrite:direct-from-eq $T $eq-name $dir)
             (((DirectOk $rctx $l $r $rec)
               (case (rewrite:step-direct $T $ctx $rctx $l $r $rec $cur)
                 (((Stepped $next $sr) (CalcOk $next $sr 1 (- $fuel 1)))
                  (NoStep (CalcFailed RuleDidNotMatch $eq-name $dir $cur)))))
              ($err $err))))
          ((Use $thm $dir)
           (case (rewrite:direct-from-thm $T $thm $dir)
             (((DirectOk $rctx $l $r $rec)
               (case (rewrite:step-direct $T $ctx $rctx $l $r $rec $cur)
                 (((Stepped $next $sr) (CalcOk $next $sr 1 (- $fuel 1)))
                  (NoStep (CalcFailed TheoremDidNotMatch (algebra:theorem-name $thm) $dir $cur)))))
              ($err $err))))
          ($bad (RewriteError (UnknownCalcStep $bad))))))))

(= (rewrite:calc $system $thm-name $raw-ctx $raw-start $steps $fuel)
   (case $system
     (((System $T $prec $rules $perms $table $cstats)
       (if (<= $fuel 0)
         (OutOfFuel Calc 0)
         (if (not (rewrite:seq? $steps))
           (RewriteError (ExpectedStepsSequence $steps))
           (case (rewrite:norm-ctx $T $raw-ctx)
             (((CtxOk $ctx)
               (case (rewrite:as-name $thm-name)
                 (((NameOk $tname)
                   (let $start (rewrite:term $T $ctx $raw-start)
                     (case (algebra:term-sort $T $ctx $start)
                       (((Sort $s)
                         (let $res
                           (foldl-atom $steps (CalcAcc $start () 0 $fuel) $st $step
                             (case $st
                               (((CalcAcc $cur $recs $cnt $rem)
                                 (case (rewrite:calc-step $system $ctx $s $cur $step $rem)
                                   (((CalcOk $next $sr $sc $rem1)
                                     (CalcAcc $next (cons-atom $sr $recs) (+ $cnt $sc) $rem1))
                                    ($fail $fail))))
                                ($fail $fail))))
                           (case $res
                             (((CalcAcc $end $recs $cnt $rem)
                               (let $rec (rewrite:mk-chain $start (reverse $recs))
                                 (case (rewrite:expand-checked $table $rec)
                                   (((ExpOk $proof $rem-budget)
                                     (case (algebra:prove $T $tname $ctx $start $end $proof)
                                       (((Theorem $tn $tT $tc $tl $tr $tp $nodes)
                                         (RewriteProved (Theorem $tn $tT $tc $tl $tr $tp $nodes)
                                           (RewriteStats $cnt (size-atom $rules) (size-atom $perms) $nodes)))
                                        ($err (RewriteError (CheckProofFailed $err))))))
                                    ($err (RewriteError $err))))))
                              ($fail $fail)))))
                        ($err (RewriteError $err))))))
                  ($err $err))))
              ($err $err))))))
      ($bad (RewriteError (NotASystem $bad))))))

; Strictly validate sort-map and op-map entry shapes before delegating to algebra.
; Uses short-circuiting if (never strict and) before size-atom / index-atom / foldl-atom.
(= (rewrite:valid-sort-map? $sm)
   (if (not (rewrite:seq? $sm)) False
     (foldl-atom $sm True $ok $entry
       (if $ok
         (if (rewrite:expr? $entry)
           (if (== (size-atom $entry) 2)
             (and (rewrite:string? (index-atom $entry 0))
                  (rewrite:string? (index-atom $entry 1)))
             False)
           False)
         False))))

(= (rewrite:valid-op-map? $om)
   (if (not (rewrite:seq? $om)) False
     (foldl-atom $om True $ok $entry
       (if $ok
         (if (rewrite:expr? $entry)
           (if (== (size-atom $entry) 4)
             (if (== (car-atom $entry) OpImage)
               (if (rewrite:string? (index-atom $entry 1))
                 (if (rewrite:seq? (index-atom $entry 2))
                   (foldl-atom (index-atom $entry 2) True $pok $p
                     (if $pok (rewrite:string? $p) False))
                   False)
                 False)
               False)
             False)
           False)
         False))))

; Pre-validate src-T, dst-T, map name, sort-map, and op-map before spending
; completion fuel, then synthesize every obligation proof and certify via algebra:check-map.
(= (rewrite:check-map $src-T $dst-T $raw-name $sort-map $op-map $fuel)
   (if (not (rewrite:theory? $src-T))
     (RewriteError (NotATheory $src-T))
     (if (not (rewrite:theory? $dst-T))
       (RewriteError (NotATheory $dst-T))
       (case (rewrite:as-name $raw-name)
         (((NameOk $name)
           (if (<= $fuel 0)
             (OutOfFuel MapComplete 0)
             (if (not (and (rewrite:valid-sort-map? $sort-map) (rewrite:valid-op-map? $op-map)))
               (RewriteError MalformedMapSpec)
               (case (algebra:check-sort-map (algebra:theory-sorts $src-T) (algebra:theory-sorts $dst-T) $sort-map)
                 ((Ok
                   (case (algebra:check-op-map (algebra:theory-ops $src-T) $dst-T $sort-map $op-map)
                     ((Ok
                       (let $sys (rewrite:complete $dst-T $fuel)
                         (case $sys
                           (((System $sT $prec $rules $perms $table (CompleteStats $status $csteps $cps $rc $pc))
                             (if (== $status OutOfFuel)
                               (OutOfFuel MapComplete $csteps)
                               (let* (($rem (- $fuel $csteps))
                                      ($src-eqs (algebra:theory-eqs $src-T))
                                      ($obls
                                        (foldl-atom $src-eqs (OblSynth () $rem) $st $eq
                                          (case $st
                                            (((OblSynth $acc $rf)
                                              (let* (((Eq $en $vars $l $r) $eq)
                                                     ($dctx (algebra:map-ctx $sort-map $vars))
                                                     ($dl (algebra:map-term $op-map $l))
                                                     ($dr (algebra:map-term $op-map $r)))
                                                (case (rewrite:prove-with $sys $en $dctx $dl $dr $rf)
                                                  (((RewriteProved $thm (RewriteStats $ns $rc2 $pc2 $nodes))
                                                    (OblSynth (union-atom $acc (rewrite:one (Obligation $en (algebra:theorem-proof $thm))))
                                                              (- $rf (+ $ns 1))))
                                                   ($fail (OblSynthFailed $en $fail))))))
                                             ($fail $fail))))))
                                 (case $obls
                                   (((OblSynth $synthesized $rf-end)
                                     (algebra:check-map $src-T $dst-T (MapSpec $name $sort-map $op-map $synthesized)))
                                    ($fail $fail))))))
                            ($err $err)))))
                      ($err $err))))
                  ($err $err))))))
          ($err $err))))))
