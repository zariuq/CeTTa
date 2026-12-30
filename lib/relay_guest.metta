; In-memory front end to the shared, scoped GSLT compiler. The reader
; takes text, never an ambient path or a sequence of host commands.
; Only a single complete parse selects a declaration tree.
!(import! &self langdef)
!(import! &self reader)
!(import! &self theory)
!(import! &self syntax)
!(import-as! &self equations eqs)
!(import-as! &self numerals nat)

; Read a closed ordinary expression into the Program sort. An entry
; records the target binder for a source variable. A fn extends both
; scopes. A let activates an existing schematic slot just in its body.
; Named equations travel in a lexical name-to-level table, so bound fn
; parameters automatically shadow equation names via scope:view.
; Guard raw user terms before scope:generalize: never open native Lam
; binders with car-atom, and reject internal Contextual/lam/idx heads.
(= (guest:source-term? $term)
   (case (get-metatype $term)
     ((Variable True)
      (Expression
        (if (== $term ()) True
          (let $head (car-atom $term)
            (if (== (get-metatype $head) Symbol)
              (if (or (== $head idx) (or (== $head lam) (== $head Contextual)))
                False
                (if (== $head Lam)
                  True
                  (foldl-atom $term True $ok $child
                    (and $ok (guest:source-term? $child)))))
              (foldl-atom $term True $ok $child
                (and $ok (guest:source-term? $child)))))))
      ($leaf True))))

(= (guest:program $term)
   (if (not (guest:source-term? $term))
     (quote (Untranslated $term))
     (case (scope:generalize $term)
       (((Contextual $n $text)
         (let $open (map-atom (range-atom 0 $n) $i Free)
           (case (guest:expr (eqs:root) $open () (quote (Contextual $n $text)))
             (((Contextual 0 $p) (quote (Program $p)))
              ($bad (quote (Untranslated $term)))))))
        ($bad (quote (Untranslated $term)))))))

(= (guest:node $site $head $args)
   (if (foldl-atom $args True $ok $child
          (case $child (((Contextual $n $x) $ok) ($bad False))))
     (eqs:node $site $head $args)
     Unsupported))
(= (guest:one $site $head $x) (guest:node $site $head (cons-atom $x ())))
(= (guest:variable (Contextual $n $body) $level)
   (if (== $level Free) Unsupported
     (let $site (quote (Contextual $n $body))
       (guest:one $site Return (scope:make $site (Bound (- $n (+ $level 1))))))))
(= (guest:lookup-name $names $v)
   (foldl-atom $names None $hit $entry
     (case $hit
       ((None (case $entry
                (((Bind $name $level) (if (== $name $v) (Some $level) None))
                 ((Literal $value $term) (if (== $value $v) (Number $term) None))
                 ($other None))))
        ($found $found)))))
(= (guest:expr $site $env $names $source)
   (case (scope:view $source)
     (((Bound $i) (guest:variable $site (index-atom $env $i)))
      ((Leaf $v)
       (if (or (== $v zero) (or (== $v True) (== $v False)))
          (guest:one $site Return (eqs:symbol $site $v))
          (case (guest:lookup-name $names $v)
            (((Some $level) (guest:variable $site $level))
             ((Number $term)
              (let (Contextual $n $u) $site
                (guest:one $site Return
                  (foldl-atom (range-atom 0 $n) (quote (Contextual 0 $term)) $c $i (eqs:deeper $c)))))
             (None Unsupported)))))
      ((Children $xs)
       (if (== $xs ()) Unsupported
         (let ($op $args) (decons-atom $xs)
           (guest:operator $site $env $names $op $args))))
      ($bad Unsupported))))

(= (guest:env-set $env $slot $lvl)
   (map-atom (range-atom 0 (size-atom $env)) $i
     (if (== $i $slot) $lvl (index-atom $env $i))))

(= (guest:bind-slot $site $env $names $x $body)
   (case (scope:view $x)
     (((Bound $slot)
       (let* (((Contextual $n $ignore) $site)
              ($next (guest:env-set $env $slot $n)))
         (guest:one $site Lam (guest:expr (eqs:deeper $site) $next $names $body))))
      ($bad Unsupported))))

; Linear constructor-variable patterns over {zero, succ, True, False, Pair}
; and distinct schematic variables, nested arbitrarily.
(= (guest:parse-pat $node $used)
   (case (scope:view $node)
     (((Bound $slot)
       (if (guest:list-has $used $slot) Unsupported
         (PatOk (PatVar $slot) (union-atom $used (cons-atom $slot ())))))
      ((Leaf $sym)
       (if (== $sym zero) (PatOk PatZero $used)
         (if (== $sym True) (PatOk PatTrue $used)
           (if (== $sym False) (PatOk PatFalse $used) Unsupported))))
      ((Children $xs)
       (let $len (size-atom $xs)
         (if (== $len 2)
           (if (== (scope:view (index-atom $xs 0)) (Leaf succ))
             (case (guest:parse-pat (index-atom $xs 1) $used)
               (((PatOk $sub $used1) (PatOk (PatSucc $sub) $used1))
                ($bad Unsupported)))
             Unsupported)
           (if (== $len 3)
             (if (== (scope:view (index-atom $xs 0)) (Leaf Pair))
               (case (guest:parse-pat (index-atom $xs 1) $used)
                 (((PatOk $p1 $used1)
                   (case (guest:parse-pat (index-atom $xs 2) $used1)
                     (((PatOk $p2 $used2) (PatOk (PatPair $p1 $p2) $used2))
                      ($bad Unsupported))))
                  ($bad Unsupported)))
               Unsupported)
             Unsupported))))
      ($bad Unsupported))))

; Compile a sequence of (Task $lvl $pat) checks into one contextual Clause
; with native HOAS binders for succ and Pair fields.
(= (guest:compile-tasks $site $env $names $tasks $rhs)
   (if (== $tasks ())
     (guest:one $site Accept (guest:expr $site $env $names $rhs))
     (let* ((($task $rest) (decons-atom $tasks))
            ((Task $lvl $pat) $task)
            ((Contextual $w $ignore) $site)
            ($subj (scope:make $site (Bound (- $w (+ $lvl 1))))))
       (case $pat
         (((PatVar $slot)
           (guest:compile-tasks $site (guest:env-set $env $slot $lvl) $names $rest $rhs))
          (PatZero
           (guest:node $site OnZero ($subj (guest:compile-tasks $site $env $names $rest $rhs))))
          (PatTrue
           (guest:node $site OnTrue ($subj (guest:compile-tasks $site $env $names $rest $rhs))))
          (PatFalse
           (guest:node $site OnFalse ($subj (guest:compile-tasks $site $env $names $rest $rhs))))
          ((PatSucc $sub)
           (let* (($site1 (eqs:deeper $site))
                  ($next-tasks (cons-atom (Task $w $sub) $rest))
                  ($inner (guest:compile-tasks $site1 $env $names $next-tasks $rhs)))
             (guest:node $site OnSucc ($subj (guest:one $site Lam $inner)))))
          ((PatPair $p1 $p2)
           (let* (($site1 (eqs:deeper $site))
                  ($site2 (eqs:deeper $site1))
                  ($w1 (+ $w 1))
                  ($next-tasks (cons-atom (Task $w $p1) (cons-atom (Task $w1 $p2) $rest)))
                  ($inner (guest:compile-tasks $site2 $env $names $next-tasks $rhs)))
             (guest:node $site OnPair ($subj (guest:one $site Lam (guest:one $site1 Lam $inner))))))
          ($bad Unsupported))))))

(= (guest:combine-clauses $site $head $clauses)
   (let $m (size-atom $clauses)
     (if (== $m 1)
       (index-atom $clauses 0)
       (foldl-atom (range-atom 0 (- $m 1)) (index-atom $clauses (- $m 1)) $acc $step
         (let $idx (- (- $m 2) $step)
           (guest:node $site $head ((index-atom $clauses $idx) $acc)))))))

; Explicit case evaluates the scrutinee once, commits on the first matching arm,
; and fails with Fail (NoneLeft) if no arm matches.
(= (guest:case-expr $site $env $names $scrutinee $arms)
   (case (scope:view $arms)
     (((Children $arm-list)
       (if (== $arm-list ()) Unsupported
         (let* (((Contextual $n $ignore) $site)
                ($body-site (eqs:deeper $site))
                ($v-prog (guest:expr $site $env $names $scrutinee))
                ($compiled-arms
                  (map-atom $arm-list $arm
                    (case (scope:view $arm)
                      (((Children ($pat-src $rhs-src))
                        (case (guest:parse-pat $pat-src ())
                          (((PatOk $pat $used)
                            (guest:compile-tasks $body-site $env $names
                              (cons-atom (Task $n $pat) ()) $rhs-src))
                           ($bad Unsupported))))
                       ($bad Unsupported)))))
                ($decision (guest:combine-clauses $body-site FirstOf $compiled-arms))
                ($dispatched (guest:node $body-site Dispatch ($decision (eqs:symbol $body-site Fail)))))
           (guest:node $site LetValue ($v-prog (guest:one $site Lam $dispatched))))))
      ($bad Unsupported))))

(= (guest:operator $site $env $names $op $args)
   (let (Contextual $n $ignore) $site
     (case ((scope:view $op) $args)
       ((((Leaf Lam) ($body))
          (let $p (guest:expr (eqs:deeper $site) (cons-atom $n $env) $names $body)
            (guest:one $site Return (guest:one $site Fn (guest:one $site Lam $p)))))
        (((Leaf let) ($x $v $body))
          (guest:node $site LetValue
            ((guest:expr $site $env $names $v) (guest:bind-slot $site $env $names $x $body))))
        (((Leaf case) ($v $arms)) (guest:case-expr $site $env $names $v $arms))
        (((Leaf empty) ()) (eqs:symbol $site Fail))
        ($other
          (let* (($fields (map-atom $args $a (guest:expr $site $env $names $a)))
                 ($tag (case ((scope:view $op) (size-atom $args))
                         ((((Leaf App) 2) Call) (((Leaf Pair) 2) Together)
                          (((Leaf succ) 1) Next) (((Leaf if) 3) Select)
                          (((Leaf +) 2) (if (== (guest:lookup-name $names +) None) Plus Other))
                          (((Leaf amb) 2) Choose) ($call Other)))))
             (if (== $tag Other)
                (if (== $fields ()) Unsupported
                   (foldl-atom $fields (guest:expr $site $env $names $op) $f $v
                     (guest:node $site Call ($f $v))))
                (guest:node $site $tag $fields))))))))

; A recursive equation receives its own function as the outer Rec binder,
; its first parameter as the inner Rec binder, and any trailing parameters
; via curried Return(Fn(Lam ...)) binders in native contextual scope.
(= (guest:ordinary-name $x)
   (if (== (get-metatype $x) Symbol)
     (if (or (== $x idx) (or (== $x lam) (== $x Contextual)))
       False
       (case $x ((zero False) (succ False) (let False) (case False) (App False)
                 (Pair False) (if False) (amb False) (empty False) (Lam False)
                 (= False) (fn False) (quote False) (True False) (False False)
                 ($other True))))
     False))

(= (guest:list-has $xs $x)
   (foldl-atom $xs False $ok $y (or $ok (== $x $y))))
(= (guest:list-add $xs $x)
   (if (guest:list-has $xs $x) $xs (union-atom $xs (cons-atom $x ()))))
(= (guest:list-union $xs $ys)
   (foldl-atom $ys $xs $acc $y (guest:list-add $acc $y)))

(= (guest:space? $s)
   (if (== (get-metatype $s) Grounded)
     (case (type:infer $s)
       (((Residual opaque-value $x) True)
        ($other False)))
     False))

; Parse a parameter pattern list left-to-right, rejecting repeated variables
; both within a single nested pattern and across distinct argument positions.
(= (guest:parse-clause-params $params)
   (if (== $params ()) Unsupported
     (foldl-atom $params (PatsOk () ()) $acc $p
       (case $acc
         (((PatsOk $pats $used)
           (case (guest:parse-pat $p $used)
             (((PatOk $pat $next-used)
               (PatsOk (union-atom $pats (cons-atom $pat ())) $next-used))
              ($bad Unsupported))))
          ($err $err))))))

; Parse an already-generalized Contextual site (internal use for Space rows
; and post-generalize raw equations). Public entry points always call
; scope:generalize and never trust caller-supplied Contextual terms.
(= (guest:parse-clause-site $site)
   (case (scope:view $site)
     (((Children ($eq $lhs $rhs))
       (case ((scope:view $eq) (scope:view $lhs))
         ((((Leaf =) (Children $parts))
           (if (< (size-atom $parts) 2) Unsupported
             (let ($op $params) (decons-atom $parts)
               (case (scope:view $op)
                 (((Leaf $name)
                   (if (guest:ordinary-name $name)
                     (let $arity (size-atom $params)
                       (case (guest:parse-clause-params $params)
                         (((PatsOk $pats $used)
                           (let (Contextual $n $ignore) $site
                             (ParsedClause $name $arity (ClauseRow $n $pats $rhs))))
                          ($bad Unsupported))))
                     Unsupported))
                  ($bad Unsupported))))))
          ($bad Unsupported))))
      ($bad Unsupported))))

(= (guest:parse-clause-raw $row)
   (if (not (guest:source-term? $row))
     Unsupported
     (guest:parse-clause-site (scope:generalize $row))))

(= (guest:all-var-pats? $pats)
   (foldl-atom $pats True $ok $p
     (if (not $ok) False
       (case $p (((PatVar $s) True) ($other False))))))

(= (guest:pat-disjoint? $p1 $p2)
   (case ($p1 $p2)
     ((((PatVar $a) $any) False)
      (($any (PatVar $b)) False)
      ((PatZero PatZero) False)
      ((PatTrue PatTrue) False)
      ((PatFalse PatFalse) False)
      (((PatSucc $a) (PatSucc $b)) (guest:pat-disjoint? $a $b))
      (((PatPair $a1 $a2) (PatPair $b1 $b2))
       (if (guest:pat-disjoint? $a1 $b1) True (guest:pat-disjoint? $a2 $b2)))
      (($x $y) True))))

(= (guest:pats-disjoint? $ps1 $ps2)
   (foldl-atom (range-atom 0 (size-atom $ps1)) False $found $j
     (if $found True
       (guest:pat-disjoint? (index-atom $ps1 $j) (index-atom $ps2 $j)))))

(= (guest:all-disjoint? $clauses)
   (let $m (size-atom $clauses)
     (foldl-atom (range-atom 0 $m) True $ok $i
       (if (not $ok) False
         (let (ClauseRow $n1 $ps1 $r1) (index-atom $clauses $i)
           (foldl-atom (range-atom (+ $i 1) $m) True $ok2 $j
             (if (not $ok2) False
               (let (ClauseRow $n2 $ps2 $r2) (index-atom $clauses $j)
                 (guest:pats-disjoint? $ps1 $ps2)))))))))

(= (guest:wrap-trailing $base-w $k $inner)
   (foldl-atom (range-atom 0 (- $k 1)) $inner $body $step
     (let* (($j (- (- $k 1) $step))
            ($s (eqs:site (+ $base-w (+ 1 $j)))))
       (guest:one $s Return (guest:one $s Fn (guest:one $s Lam $body))))))

(= (guest:wrap-rec $base-w $k $inner)
   (let* (($curried (guest:wrap-trailing $base-w $k $inner))
          ($s1 (eqs:site (+ $base-w 1)))
          ($s0 (eqs:site $base-w)))
     (guest:one $s0 Return (guest:one $s0 Rec (guest:one $s0 Lam (guest:one $s1 Lam $curried))))))

(= (guest:compile-var-body $body-w $base-w $k $names $src-n $pats $rhs)
   (let* (($open (map-atom (range-atom 0 $src-n) $i Free))
          ($env (foldl-atom (range-atom 0 $k) $open $acc $j
                  (case (index-atom $pats $j)
                    (((PatVar $slot) (guest:env-set $acc $slot (+ $base-w (+ 1 $j))))
                     ($other $acc))))))
     (guest:expr (eqs:site $body-w) $env $names $rhs)))

(= (guest:compile-clauses-body $body-w $base-w $k $names $clauses)
   (let* (($site (eqs:site $body-w))
          ($compiled
            (map-atom $clauses $cl
              (let* (((ClauseRow $src-n $pats $rhs) $cl)
                     ($open (map-atom (range-atom 0 $src-n) $i Free))
                     ($tasks (map-atom (range-atom 0 $k) $j
                               (Task (+ $base-w (+ 1 $j)) (index-atom $pats $j)))))
                (guest:compile-tasks $site $open $names $tasks $rhs))))
          ($head (if (guest:all-disjoint? $clauses) FirstOf AllOf))
          ($decision (guest:combine-clauses $site $head $compiled))
          ($held-call (foldl-atom (range-atom 0 $k) (guest:variable $site $base-w) $acc $j
                        (guest:node $site Call ($acc (guest:variable $site (+ $base-w (+ 1 $j)))))))
          ($fallback (guest:one $site Return (guest:one $site Held $held-call))))
     (guest:node $site Dispatch ($decision $fallback))))

(= (guest:compile-def-body $body-w $base-w $k $names $clauses)
   (if (== (size-atom $clauses) 1)
     (let (ClauseRow $src-n $pats $rhs) (index-atom $clauses 0)
       (if (guest:all-var-pats? $pats)
         (guest:compile-var-body $body-w $base-w $k $names $src-n $pats $rhs)
         (guest:compile-clauses-body $body-w $base-w $k $names $clauses)))
     (guest:compile-clauses-body $body-w $base-w $k $names $clauses)))

(= (guest:equation $row)
   (case (guest:parse-clause-raw $row)
     (((ParsedClause $name $k $cl)
       (let* (($names (quote ((Bind $name 0))))
              ($body (guest:compile-def-body (+ 1 $k) 0 $k $names (cons-atom $cl ()))))
         (case (guest:wrap-rec 0 $k $body)
           (((Contextual 0 $bound) (quote (Program $bound)))
            ($bad (quote (Untranslated $row)))))))
      ($bad (quote (Untranslated $row))))))

(= (guest:invoke-unary $row $argument)
   (case ((guest:equation $row) (guest:program $argument))
     ((((Program $f) (Program $x)) (quote (Program (Call $f $x))))
      ($bad (quote (Untranslated $row $argument))))))

(= (guest:invoke $row $argument)
   (if (== (get-metatype $argument) Expression)
     (if (== (size-atom $argument) 2)
       (let $head (car-atom $argument)
         (if (== (get-metatype $head) Symbol)
           (if (== $head Arguments)
             (guest:call $row (index-atom $argument 1))
             (guest:invoke-unary $row $argument))
           (guest:invoke-unary $row $argument)))
       (guest:invoke-unary $row $argument))
     (guest:invoke-unary $row $argument)))

(= (guest:program $source $goal) (guest:read-program $source $goal Plain))
(= (guest:program $source $goal $limit)
   (if (nat:integer? $limit)
     (guest:read-program $source $goal (Naturals $limit))
     (Outside budget)))
(= (guest:read-program $source $goal $mode)
   (if (== (get-metatype $source) Expression)
     (let $len (size-atom $source)
       (if (< $len 2)
         (quote (Untranslated $source $goal))
         (let $head (car-atom $source)
           (if (== (get-metatype $head) Symbol)
             (if (and (== $head Space) (== $len 2))
               (guest:from-space (index-atom $source 1) $goal $mode)
               (if (and (== $head Space) (== $len 3))
                 (guest:from-space-names (index-atom $source 1) (index-atom $source 2) $goal $mode)
                 (if (and (== $head Equations) (== $len 2))
                   (guest:compile-eq-rows (index-atom $source 1) False $goal $mode)
                   (quote (Untranslated $source $goal)))))
             (quote (Untranslated $source $goal))))))
     (quote (Untranslated $source $goal))))

(= (guest:call $row $args)
   (if (== (get-metatype $args) Expression)
     (if (== $args ())
       (quote (Untranslated $row $args))
       (case (guest:equation $row)
         (((Program $fn)
           (let $res
             (foldl-atom $args (Program $fn) $acc $arg
               (case $acc
                 (((Program $cur)
                   (case (guest:program $arg)
                     (((Program $v) (quote (Program (Call $cur $v))))
                      ($bad Invalid))))
                  ($err $err))))
             (case $res
               (((Program $p) (quote (Program $p)))
                ($bad (quote (Untranslated $row $args)))))))
          ($bad (quote (Untranslated $row $args))))))
     (quote (Untranslated $row $args))))

; Order the strongly connected components by their dependencies.
; A singleton needs one recursive binding. A mutual group abstracts
; each definition over the earlier functions, then binds the later
; functions inside its body. The body occurs once in the program.
; A definition may have one or more consistent-arity clauses over
; zero, succ, True, False, Pair and distinct variables, compiled via
; ordered FirstOf when pairwise disjoint or multi-route AllOf when overlapping.
(= (guest:defn-name $def)
   (case $def
     (((FnDef $name $ar $cls) $name)
      ($bad Unsupported))))

(= (guest:append-clause $defns $target $arity $cl)
   (case (foldl-atom $defns (Merged False ()) $acc $def
           (case $acc
             (((Merged $done $xs)
               (case $def
                 (((FnDef $nm $ar $cls)
                   (if (not (== $nm $target))
                     (Merged $done (union-atom $xs (cons-atom $def ())))
                     (if (== $ar $arity)
                       (Merged True (union-atom $xs (cons-atom (FnDef $nm $ar (union-atom $cls (cons-atom $cl ()))) ())))
                       Invalid)))
                  ($bad Invalid))))
              ($err $err))))
     (((Merged True $out) (Some $out))
      ($bad Unsupported))))

(= (guest:parse-all-eqs $rows $contextual)
   (if (not (== (get-metatype $rows) Expression)) Unsupported
     (foldl-atom $rows (Eqs () ()) $acc $row
       (case $acc
         (((Eqs $defns $names)
           (let $cl (if $contextual (guest:parse-clause-site $row) (guest:parse-clause-raw $row))
             (case $cl
               (((ParsedClause $name $ar $row-data)
                 (if (guest:list-has $names $name)
                   (case (guest:append-clause $defns $name $ar $row-data)
                     (((Some $next) (Eqs $next $names))
                      ($bad Unsupported)))
                   (Eqs (union-atom $defns (cons-atom (FnDef $name $ar (cons-atom $row-data ())) ()))
                        (union-atom $names (cons-atom $name ())))))
                ($bad Unsupported)))))
          ($err $err))))))

(= (guest:free-refs $defined $self $source)
   (case (scope:view $source)
     (((Bound $i) ())
      ((Leaf $v)
       (if (and (not (== $v $self)) (guest:list-has $defined $v)) (cons-atom $v ()) ()))
      ((Children $xs)
       (foldl-atom $xs () $acc $child
         (guest:list-union $acc (guest:free-refs $defined $self $child))))
      ($bad ()))))

(= (guest:defn-deps $defined $def)
   (case $def
     (((FnDef $name $ar $cls)
       (Deps $name
         (foldl-atom $cls () $acc $cl
           (let (ClauseRow $src-n $pats $rhs) $cl
             (guest:list-union $acc (guest:free-refs $defined $name $rhs))))))
      ($bad Unsupported))))

(= (guest:deps-of $deps $name)
   (foldl-atom $deps () $hit $row
     (case $row
       (((Deps $k $ds) (if (== $k $name) $ds $hit))
        ($other $hit)))))

(= (guest:reach $deps $count $start)
   (foldl-atom (range-atom 0 $count) (guest:deps-of $deps $start) $seen $i
     (foldl-atom $seen $seen $acc $node
       (guest:list-union $acc (guest:deps-of $deps $node)))))

(= (guest:reach-of $table $name)
   (foldl-atom $table () $hit $row
     (case $row
       (((Reach $k $rs) (if (== $k $name) $rs $hit))
        ($other $hit)))))

(= (guest:eq-by-name $parsed $name)
   (foldl-atom $parsed Unsupported $hit $eq
     (if (== (guest:defn-name $eq) $name) $eq $hit)))

(= (guest:partition-sccs $names $reach-table)
   (let (Parts $done $groups)
     (foldl-atom $names (Parts () ()) $acc $u
       (let (Parts $seen $groups) $acc
         (if (guest:list-has $seen $u) $acc
           (let* (($ru (guest:reach-of $reach-table $u))
                  ($comp (filter-atom $names $v
                           (or (== $u $v)
                               (and (guest:list-has $ru $v)
                                    (guest:list-has (guest:reach-of $reach-table $v) $u))))))
             (Parts (guest:list-union $seen $comp)
                    (union-atom $groups (cons-atom $comp ())))))))
     $groups))

(= (guest:scc-ready $comp $deps $placed)
   (foldl-atom $comp True $ok $u
     (and $ok
          (foldl-atom (guest:deps-of $deps $u) True $ok2 $d
            (and $ok2 (or (guest:list-has $comp $d) (guest:list-has $placed $d)))))))

(= (guest:topo-sccs $groups $deps)
   (let (Topo $placed $ordered)
     (foldl-atom (range-atom 0 (size-atom $groups)) (Topo () ()) $acc $step
       (foldl-atom $groups $acc $st $comp
         (let (Topo $done $out) $st
           (if (guest:list-has $done (car-atom $comp)) $st
             (if (guest:scc-ready $comp $deps $done)
                 (Topo (guest:list-union $done $comp)
                       (union-atom $out (cons-atom $comp ())))
                 $st)))))
     $ordered))

(= (guest:order-sccs $parsed $defined)
   (let* (($deps (map-atom $parsed $def (guest:defn-deps $defined $def)))
          ($count (size-atom $defined))
          ($reach-table (map-atom $defined $u (Reach $u (guest:reach $deps $count $u))))
          ($groups (guest:partition-sccs $defined $reach-table))
          ($sorted (guest:topo-sccs $groups $deps)))
     (map-atom $sorted $comp
       (map-atom $comp $nm (guest:eq-by-name $parsed $nm)))))

(= (guest:factory-level $factories $idx)
   (foldl-atom $factories Free $hit $row
     (case $row
       (((Factory $i $lvl) (if (== $i $idx) $lvl $hit))
        ($other $hit)))))

(= (guest:apply-factory $site $fac-lvl $arg-names $names)
   (foldl-atom $arg-names (guest:variable $site $fac-lvl) $acc $nm
     (case (guest:lookup-name $names $nm)
       (((Some $lvl) (guest:node $site Call ($acc (guest:variable $site $lvl))))
        (None Unsupported)))))

(= (guest:bind-factories $w $names $factories $prefix-names $start-idx $tail-eqs $cont)
   (if (== $tail-eqs ())
     (case $cont
       (((ContinueDef $base-w $k $clauses)
         (guest:compile-def-body $w $base-w $k $names $clauses))
        ((ContinueProg $rest-sccs $goal) (guest:compile-sccs $w $names $rest-sccs $goal))
        ($bad Unsupported)))
     (let* ((($eq $more) (decons-atom $tail-eqs))
            ($name (guest:defn-name $eq))
            ($s (eqs:site $w))
            ($fac-lvl (guest:factory-level $factories $start-idx))
            ($call (guest:apply-factory $s $fac-lvl $prefix-names $names))
            ($next-names (cons-atom (quote (Bind $name $w)) $names))
            ($next-prefix (union-atom $prefix-names (cons-atom $name ())))
            ($body (guest:bind-factories (+ $w 1) $next-names $factories
                                         $next-prefix (+ $start-idx 1) $more $cont)))
       (guest:node $s LetValue ($call (guest:one $s Lam $body))))))

(= (guest:compile-scc-member $w $names $factories $prefix-names $idx $eq $tail-eqs)
   (case $eq
     (((FnDef $name $k $clauses)
       (let* (($names-self (cons-atom (quote (Bind $name $w)) $names))
              ($prefix-self (union-atom $prefix-names (cons-atom $name ())))
              ($body-w (+ $w (+ 1 $k)))
              ($cont (ContinueDef $w $k $clauses))
              ($inner (guest:bind-factories $body-w $names-self $factories
                        $prefix-self (+ $idx 1) $tail-eqs $cont)))
         (guest:wrap-rec $w $k $inner)))
      ($bad Unsupported))))

(= (guest:wrap-fn-prefix $w $names $factories $prefix-names $rem-prefix $idx $eq $tail-eqs)
   (if (== $rem-prefix ())
     (guest:compile-scc-member $w $names $factories $prefix-names $idx $eq $tail-eqs)
     (let* ((($pnm $more) (decons-atom $rem-prefix))
            ($s (eqs:site $w))
            ($next-names (cons-atom (quote (Bind $pnm $w)) $names))
            ($inner (guest:wrap-fn-prefix (+ $w 1) $next-names $factories
                      $prefix-names $more $idx $eq $tail-eqs)))
       (guest:one $s Return (guest:one $s Fn (guest:one $s Lam $inner))))))

(= (guest:slice $xs $from $to)
   (map-atom (range-atom $from $to) $i (index-atom $xs $i)))

(= (guest:bind-all-factories $w $names $factories $scc $idx $rest-sccs $goal)
   (let $m (size-atom $scc)
     (if (== $idx 0)
       (let* (($e0 (index-atom $scc 0))
              ($n0 (guest:defn-name $e0))
              ($tail (guest:slice $scc 1 $m))
              ($s (eqs:site $w))
              ($def0 (guest:compile-scc-member $w $names $factories () 0 $e0 $tail))
              ($names0 (cons-atom (quote (Bind $n0 $w)) $names))
              ($after (guest:bind-factories (+ $w 1) $names0 $factories
                        (cons-atom $n0 ()) 1 $tail (quote (ContinueProg $rest-sccs $goal)))))
         (guest:node $s LetValue ($def0 (guest:one $s Lam $after))))
       (let* (($eq (index-atom $scc $idx))
              ($prefix-names (map-atom (guest:slice $scc 0 $idx) $d (guest:defn-name $d)))
              ($tail (guest:slice $scc (+ $idx 1) $m))
              ($s (eqs:site $w))
              ($fac (guest:wrap-fn-prefix $w $names $factories $prefix-names $prefix-names $idx $eq $tail))
              ($next-facs (cons-atom (quote (Factory $idx $w)) $factories))
              ($rest (guest:bind-all-factories (+ $w 1) $names $next-facs $scc (- $idx 1) $rest-sccs $goal)))
         (guest:node $s LetValue ($fac (guest:one $s Lam $rest)))))))

(= (guest:root $w $names (Root $form $scope))
   (case $scope
     (((Contextual $gn $gtext)
       (let* (($open (map-atom (range-atom 0 $gn) $i Free))
              ($site (eqs:site $w)))
         (if (== $form Column)
           (let (Children ($slot $body)) (scope:view $scope)
             (case (guest:parse-pat $slot ())
               (((PatOk (PatVar $i) $used)
                 (guest:expr $site (guest:env-set $open $i 0) $names $body))
                ((PatOk $pat $used)
                 (let $arm (guest:compile-tasks $site $open $names
                              (cons-atom (Task 0 $pat) ()) $body)
                   (guest:node $site Dispatch ($arm (eqs:symbol $site Fail)))))
                ($bad Unsupported))))
           (guest:expr $site $open $names $scope))))
      ($bad Unsupported))))

(= (guest:compile-sccs $w $names $sccs $goal)
   (if (== $sccs ())
     (guest:root $w $names $goal)
     (let ($scc $rest) (decons-atom $sccs)
       (if (== (size-atom $scc) 1)
         (let* (($eq (car-atom $scc))
                ($name (guest:defn-name $eq))
                ($s (eqs:site $w))
                ($def (guest:compile-scc-member $w $names () () 0 $eq ()))
                ($next-names (cons-atom (quote (Bind $name $w)) $names))
                ($after (guest:compile-sccs (+ $w 1) $next-names $rest $goal)))
           (guest:node $s LetValue ($def (guest:one $s Lam $after))))
         (guest:bind-all-factories $w $names () $scc (- (size-atom $scc) 1) $rest $goal)))))

; Charge the source occurrences before expanding any unary numeral.
; A literal has no lexical references and introduces no binder level.
(= (guest:digits $site)
   (case (scope:view $site)
     (((Leaf $x) (if (nat:integer? $x) (cons-atom $x ()) ()))
      ((Children $xs) (foldl-atom $xs () $ds $child (union-atom $ds (guest:digits $child))))
      ($other ()))))

(= (guest:literals $parsed $scope $mode)
   (case $mode
     ((Plain (Ready ()))
      (($form $limit)
        (let* (($ds (foldl-atom $parsed (guest:digits $scope)
                    $ns (FnDef $name $k $clauses)
                    (foldl-atom $clauses $ns $seen (ClauseRow $n $ps $rhs)
                       (union-atom $seen (guest:digits $rhs)))))
               ($cost (foldl-atom $ds 0 $sum $x (+ $sum $x))))
          (if (> $cost $limit) (NeedsExpansion $cost $limit)
            (Ready (map-atom (unique-atom $ds) $x (Literal $x (nat:term $x))))))))))

; Bind the selected value outside the equation groups. Transform can
; apply this abstraction directly. Ordinary can call the same body as
; a function without an extra wrapper call in the transmitted program.
(= (guest:close-program $literals $sccs $form $scope $refused)
   (let $root (Root $form $scope)
     (if (== $form Column)
       (case (guest:one (eqs:root) Lam (guest:compile-sccs 1 $literals $sccs $root))
         (((Contextual 0 $fn) (quote (Mapper $fn))) ($bad $refused)))
       (case (guest:compile-sccs 0 $literals $sccs $root)
         (((Contextual 0 $p) (quote (Program $p))) ($bad $refused))))))

(= (guest:compile-eq-rows $rows $contextual $goal $mode)
   (let $refused (quote (Untranslated $rows $goal))
     (if (not (guest:source-term? $goal)) $refused
       (case (guest:parse-all-eqs $rows $contextual)
         (((Eqs $parsed $defined)
           (let* (($scope (scope:generalize $goal))
                  ($form (case $mode (((Column $limit) Column) ($other Ordinary)))))
             (case (guest:literals $parsed $scope $mode)
               (((Ready $literals)
                 (guest:close-program $literals (guest:order-sccs $parsed $defined) $form $scope $refused))
                ($bad $bad)))))
          ($bad $refused))))))

; Extract a closed head symbol from a raw LHS before scope:generalize so
; selective Space loading still detects conflicting rows whose LHS or RHS
; contains a non-scopeable opaque value (where scope:generalize yields
; InvalidScope). Never open native Lam binders.
(= (guest:raw-lhs-head $lhs)
   (case (get-metatype $lhs)
     ((Symbol (Some $lhs))
      (Expression
        (if (== $lhs ()) None
          (let $head (car-atom $lhs)
            (if (== (get-metatype $head) Symbol)
              (if (== $head Lam) None (Some $head))
              None))))
      ($other None))))

; Inspect the head before opening any scope. Keep every selected
; occurrence, including an opaque sibling that invalidates a definition.
(= (guest:wanted All $h) True)
(= (guest:wanted (Only $names) (Some $name)) (guest:list-has $names $name))
(= (guest:wanted (Only $names) None) False)
(= (guest:match-equations $space $selection)
   (match $space (= $lhs $rhs)
     (let $h (guest:raw-lhs-head $lhs)
       (if (guest:wanted $selection $h)
         (SpaceRow $h
           (if (guest:source-term? (quote (= $lhs $rhs)))
             (scope:generalize (quote (= $lhs $rhs)))
             Unsupported))
         (empty)))))
(= (guest:space-rows $space $selection)
   (answers:values (reify (guest:match-equations $space $selection))))
(= (guest:from-space $space $goal $mode)
   (if (not (guest:space? $space))
     (quote (Untranslated (Space $space) $goal))
     (let $sites (map-atom (guest:space-rows $space All) $row
                   (case $row (((SpaceRow $h $site) $site) ($bad Unsupported))))
       (guest:compile-eq-rows $sites True $goal $mode))))

(= (guest:from-space-names $space $wanted $goal $mode)
   (if (or (not (guest:space? $space)) (not (== (get-metatype $wanted) Expression)))
     (quote (Untranslated $wanted $goal))
     (if (not (foldl-atom $wanted True $ok $nm (and $ok (guest:ordinary-name $nm))))
       (quote (Untranslated $wanted $goal))
       (if (not (== (size-atom (unique-atom $wanted)) (size-atom $wanted)))
         (quote (Untranslated $wanted $goal))
         (let* (($picked (if (== $wanted ()) () (guest:space-rows $space (Only $wanted))))
                ($found (map-atom $picked $row
                          (case $row
                            (((SpaceRow (Some $nm) $site) $nm)
                             ($other Missing)))))
                ($sites (map-atom $picked $row
                          (case $row
                            (((SpaceRow $h $site) $site)
                             ($other Unsupported)))))
                ($all-present (foldl-atom $wanted True $ok $nm
                                (and $ok (guest:list-has $found $nm)))))
           (if $all-present
               (guest:compile-eq-rows $sites True $goal $mode)
               (quote (Untranslated $wanted $goal))))))))

; Compile a reading of keyed columns. A Space supplies
; equations and occurrences, including equal copies. Only the shared
; machine opens the function body at a selected value.
(= (guest:tuple? $t $n)
   (if (== (get-metatype $t) Expression) (== (size-atom $t) $n) False))
(= (guest:port $op $pat)
   (if (and (== $op transform) (guest:tuple? $pat 2))
     (let ($mode $inner) $pat
       (if (or (== $mode read) (== $mode take))
         (quote (Port $mode $inner)) (quote (Port read $pat))))
     (quote (Port read $pat))))

; Keep one read set across the source rows, their join, and the named
; equations. A live caller may pause between any two of these reads.
; The collector refuses a changed revision before releasing the job.
(= (guest:project $source $query $limit)
   (reflect (reify (guest:prepare-projection $source $query $limit))))
(= (guest:prepare-projection $source $query $limit)
   (if (not (nat:integer? $limit)) (Outside budget)
    (if (not (guest:tuple? $source 3)) (Outside source)
     (if (not (and (guest:tuple? $query 4) (guest:source-term? $query))) (Outside query)
       (let* ((($kind $space $names) $source)
              (($operation $ref $pat $body) $query))
         (if (not (and (== $kind Space) (guest:space? $space))) (Outside source)
           (if (and (== $ref (quote &self)) (or (== $operation transform) (== $operation match)))
             (if (if (guest:tuple? $pat 3) (== (car-atom $pat) ,) False)
               (guest:joined $space $names
                 (guest:port $operation (index-atom $pat 1))
                 (guest:port $operation (index-atom $pat 2)) $body $limit)
               (let (Port $use $one) (guest:port $operation $pat)
                 (guest:column $space $names $one $body $use $limit)))
             (Outside query))))))))

; Generalize the value and body together. The same slot reader used
; for let introduces the input, leaving any unrelated slots free.
(= (guest:column $space $names $pat $body $use $limit)
   (if (not (guest:tuple? $pat 3)) (Outside pattern)
     (let ($tag $key $value) $pat
       (if (and (== (get-metatype $tag) Symbol)
                (and (== (get-metatype $key) Variable) (== (get-metatype $value) Variable)))
         (if (== (index-atom (scope:generalize (quote ($key $value))) 1) 2)
           (guest:project-column $space $names $tag $use (quote ($value $body)) $limit)
           (Outside pattern))
         (Outside pattern)))))

(= (guest:column-row $space $tag)
   (match $space ($tag $key $value)
     (case (scope:generalize (quote (Cell $key $value)))
       (((Contextual 0 $row) $row)
        ($other Open)))))

; Validate the whole payload before expanding a single numeral. Count
; the copies in the transmitted document, including the saved selection.
(= (guest:row-cost $a $b)
   (if (or (< $a 0) (< $b 0)) -1 (+ $a $b)))
(= (guest:payload-cost $x)
   (if (nat:integer? $x) $x
     (case $x
       ((True 0) (False 0)
        ((Pair $a $b) (guest:row-cost (guest:payload-cost $a) (guest:payload-cost $b)))
        ($bad -1)))))
(= (guest:payload $x)
   (case $x
     ((True True) (False False)
      ((Pair $a $b) (Pair (guest:payload $a) (guest:payload $b)))
      ($n (nat:term $n)))))
(= (guest:cost-rows $rows)
   (foldl-atom $rows 0 $sum $row
     (case $row
       (((Cell $key $v) (if (== (get-metatype $key) Symbol)
                          (guest:row-cost $sum (guest:payload-cost $v)) -1))
        ($bad -1)))))
(= (guest:items $rows)
   (map-atom $rows (Cell $key $v)
     (item (str:symbol->string $key) (theory:lower (guest:payload $v)))))
(= (guest:samples $name $rows)
   (map-atom (guest:items $rows) $item (quote (Record (sample $name $item)))))

(= (guest:project-column $space $names $tag $use $worker $limit)
   (let $rows (answers:values (reify (guest:column-row $space $tag)))
     (guest:projection $space $names $worker $limit (guest:cost-rows $rows)
                       (Single (str:symbol->string $tag) $use $rows))))

; Only a shared key and two distinct payload slots denote this join.
; Keep the same binder identities in the input pattern and its body.
(= (guest:joined $space $names (Port $first $a) (Port $second $b) $body $limit)
   (if (not (and (guest:tuple? $a 3) (guest:tuple? $b 3))) (Outside pattern)
     (let* ((($l $p $x) $a) (($r $q $y) $b))
       (if (and (and (== (get-metatype $l) Symbol) (== (get-metatype $r) Symbol))
                (and (foldl-atom (quote ($p $q $x $y)) True $ok $v
                       (and $ok (== (get-metatype $v) Variable)))
                  (and (== $p $q)
                       (== (index-atom (scope:generalize (quote ($p $x $y))) 1) 3))))
         (guest:project-join $space $names $l $r $first $second (quote ((Pair $x $y) $body)) $limit)
         (Outside pattern)))))

; Use the ordinary Space join once at entry. Self-joins share the live
; rows, even though each pair of matching occurrences has its own body.
(= (guest:joined-row $space $l $r)
   (match $space (, ($l $p $x) ($r $p $y)) (quote (Cell $p (Pair $x $y)))))
(= (guest:project-join $space $names $l $r $first $second $worker $limit)
   (let* (($xs (answers:values (reify (guest:column-row $space $l))))
          ($ys (if (== $l $r) () (answers:values (reify (guest:column-row $space $r)))))
          ($left (str:symbol->string $l))
          ($right (str:symbol->string $r))
          ($cost (guest:row-cost (guest:cost-rows $xs) (guest:cost-rows $ys))))
     (if (< $cost 0) (Outside column)
       (if (or (== $first take) (== $second take))
         (guest:projection $space $names $worker $limit (* 2 $cost)
           (Consuming $left $right $first $second $xs $ys))
         (let $rows (answers:values (reify (guest:joined-row $space $l $r)))
           (guest:projection $space $names $worker $limit
             (guest:row-cost $cost (guest:cost-rows $rows))
             (Joined $left $right $xs $ys $rows)))))))

(= (guest:projection $space $names $worker $limit $cost $selection)
   (if (< $cost 0) (Outside column)
     (if (> $cost $limit) (NeedsExpansion $cost $limit)
       (case (guest:from-space-names $space $names $worker (Column (- $limit $cost)))
         (((Mapper $fn) (guest:transfer $selection $fn))
          ((NeedsExpansion $n $rest) (NeedsExpansion (+ $cost $n) $limit))
          ((Untranslated $s $q) (Outside program))
          ($bad $bad))))))

(= (guest:transfer (Single $name $use $xs) $fn)
   (guest:script $name (guest:samples $name $xs) $fn
     (quote (collect (x. (sample $name x)) rows))
     (quote (whenever (k. (p. (v. (rest. (result. (clauses
       (take (post p v result rest k))
       ($use (sample $name (item p v)))
       (make (seen p result) (pending rest k))))))))))))

; Recheck both legs, spend any takes and publish in the same firing.
; The state after a post depends on whether we have a saved bag of
; readings or must choose the next pair of available occurrences.
(= (guest:join-post $l $r $first $second $next)
   (quote (whenever (k. (p. (a. (b. (rest. (result. (clauses
     (take (post p ("Pair" a b) result rest k))
     ($first (sample $l (item p a)))
     ($second (sample $r (item p b)))
     (make (seen p result) $next)))))))))))

(= (guest:transfer (Joined $l $r $xs $ys $rows) $fn)
   (let* (($name (columns $l $r))
          ($samples (union-atom (guest:samples $l $xs) (guest:samples $r $ys)))
          ($bag (cons-atom bag (guest:items $rows)))
          ($facts (cons-atom (quote (Record (selected $name $bag))) $samples)))
     (guest:script $name $facts $fn (quote (take (selected $name rows)))
       (guest:join-post $l $r read read (quote (pending rest k))))))

; Keep one private offer per source occurrence. The Transform matcher
; chooses distinct occurrences for a take and its partner. Only the
; successful continuation can spend the corresponding live samples.
(= (guest:offers $name $rows)
   (let $items (guest:items $rows)
     (union-atom (map-atom $items $v (quote (Record (sample $name $v))))
                 (map-atom $items $v (quote (Record (offer $name $v)))))))

; The primary port consumes one occurrence per pair. Its only possible
; partner on a singleton self-join is itself, so it has none. A count
; observes the entry store, including the offer being retired.
(= (guest:transfer (Consuming $l $r $first $second $xs $ys) $fn)
   (let* (($primary (if (== $first take) $l $r))
          ($partner (if (== $first take) $r $l))
          ($alone (if (== $l $r) 1 0))
          ($samples (union-atom (guest:offers $l $xs) (guest:offers $r $ys)))
          ($f (theory:lower $fn))
          ($post (guest:join-post $l $r $first $second (quote (choosing k))))
          ($steps (quote (
            (Record (request (columns $l $r) $f))
            (Record (await (k. (clauses
              (take (request (columns $l $r) k)) (make (choosing k))))))
            (Record (whenever (k. (p. (a. (b. (result. (clauses
              (take (choosing k))
              ($first (offer $l (item p a)))
              ($second (offer $r (item p b)))
              (make (goal (run ("EmptyTable") ("Start") (@apply k ("Pair" a b)) result)
                          (@ (post p ("Pair" a b) result (bag) k))))))))))))
            (Record $post)
            (Record (whenever (k. (p. (v. (clauses
              (take (choosing k))
              (take (offer $primary (item p v)))
              (count $alone (w. (offer $partner (item p w))))
              (make (choosing k))))))))
            (Record (await (k. (clauses
              (take (choosing k)) (count 0 (x. (offer $primary x))) (make (done))))))
            (Record (whenever (x. (clauses
              (read (done)) (take (offer $partner x))))))))))
     (guest:job $fn $samples $steps)))

; The one-shot receiver records every occurrence before any publication.
; Each remaining bag travels in the success continuation of the current
; goal. A blocked premise cannot manufacture a completion marker.
(= (guest:script $name $facts $fn $select $publish)
   (let* (($f (theory:lower $fn))
          ($steps (quote (
            (Record (request $name $f))
            (Record (await (k. (rows. (clauses
              (take (request $name k))
              $select
              (make (pending rows k)))))))
            (Record (whenever (k. (p. (v. (rest. (result. (clauses
              (take (pending (bag (item p v) (@rest rest)) k))
              (make (goal (run ("EmptyTable") ("Start") (@apply k v) result)
                          (@ (post p v result (bag (@rest rest)) k))))))))))))
            (Record $publish)
            (Record (whenever (k. (clauses
              (take (pending (bag) k)) (make (done))))))))))
     (guest:job $fn $facts $steps)))

(= (guest:job $fn $facts $steps)
   (let* (($source (cons-atom Source (union-atom $facts $steps)))
          ($text (source:write metta $source)))
     (if (== (source:read metta $text) $source)
       (quote (Projection (Return (Fn $fn)) $text)) (Outside command))))

; Only a terminal with the completion marker publishes a whole column.
(= (guest:has-row $state $kind)
   (not (== (filter-atom $state $entry (== (car-atom $entry) $kind)) ())))

(= (guest:reading-status $state)
   (if (or (guest:has-row $state goal) (guest:has-row $state under)) Unproved
     (if (guest:has-row $state post) Withheld
       (if (guest:has-row $state done) Delivered Waiting))))

(= (guest:published $state $view)
   (let $seen (filter-atom $state $x (== (car-atom $x) seen))
     (if (== $view Store)
       (Delivered $seen (Remaining (filter-atom $state $x (== (car-atom $x) sample))))
       (Delivered $seen))))

; A conclusion occupies the whole terminal state. Neither a goal waiting
; under a binder nor a reply beside unfinished work supplies an answer.
(= (guest:goal-state $state)
   (case $state
     ((((accepted)) (quote (accepted)))
      (($item)
        (case (car-atom $item)
          ((answer $item) (goal Unproved) (@scope Unproved) (@exit Unproved)
           (under Unproved) (return-values Unproved)
           ($other Waiting))))
      ($other Waiting))))
(= (guest:publication $state $view)
   (if (== $view Goals) (guest:goal-state $state)
     (case (guest:reading-status $state)
       ((Delivered (guest:published $state $view))
        ($other $other)))))

(= (guest:reading-report $trace $view)
   (let* (($end (index-atom $trace (- (size-atom $trace) 1)))
          ($outcomes (filter-atom $trace $entry (== (car-atom $entry) outcome))))
     (case $end
       (((explored (states $n) (work $w) (finished true) (cycle false))
         (let* (($groups (map-atom $outcomes $out
                    (guest:publication (cdr-atom $out) $view)))
                ($columns (filter-atom $groups $item (== (get-metatype $item) Expression))))
           (Report $columns
             (Unproved (size-atom (filter-atom $groups $g (== $g Unproved))))
             (Withheld (size-atom (filter-atom $groups $g (== $g Withheld))))
             (Waiting (size-atom (filter-atom $groups $g (== $g Waiting)))))))
        ((explored (states $n) (work $w) (finished $done) (cycle $cycle))
          (Pending $n $w $cycle))
        ($other (Outside observation))))))

; Both arguments are Transform documents. Only call this entry with
; the image and the job the recipient intends to execute together.
(= (guest:readings $image $job $budget)
   (guest:readings $image $job $budget Answers))
(= (guest:readings $image $job $budget $view)
   (if (or (== $view Answers) (== $view Store))
     (guest:receive $image $job $budget $view) (Outside observation)))
; Use the goal prepared by syntax:goals with its own theory's image.
; The returned fields are candidates for the original closed judgment.
(= (guest:replies $image $packet $budget)
   (case $packet
     (((Goal $page $text) (guest:receive $image $text $budget Goals))
      ($other $other))))
; Retain the same receiver-prepared question between state expansions.
; No outcome is final evidence while another alternative remains open.
(= (guest:frontier $image $packet $budget)
   (guest:frontier $image $packet $budget Outcomes))

(= (guest:frontier $image $packet $budget $mode)
   (case $packet
     (((Goal $page $text)
        (if (not (guest:quota $budget)) (Outside budget)
          (if (== $budget 0) (Pending budget)
            (if (and (compiler:is "string" $image) (compiler:is "string" $text))
              (if (or (== $mode Outcomes) (== $mode Probes))
                (transform:frontier (str:concat $image $text) $budget $mode)
                (Outside observation))
              (Outside document)))))
      ($other $other))))

(= (guest:visit $reader $advances)
   (if (not (guest:quota $advances)) (Outside advances)
     (case (take $reader 1 $advances)
       (((Page ($trace) complete) (guest:reading-report $trace Goals))
        ((Page ($trace) incomplete) (guest:reading-report $trace Goals))
        ($other $other)))))

(= (guest:receive $image $job $budget $view)
   (if (not (theory:budget $budget)) (Outside budget)
     (if (== $budget 0) (Pending budget)
       (if (and (compiler:is "string" $image) (compiler:is "string" $job))
         (let* (($profile (if (== $view Goals) "budget={},binders=indices" "budget={}"))
                ($trace (transform:outcomes (str:concat $image $job)
                                            (format-args $profile ($budget)))))
           (case $trace
             (((Error $what $why) $trace)
              ($ok (guest:reading-report $ok $view)))))
         (Outside document)))))

(= (compiler:type $x)
   (case (get-type $x) (((Typed $ty) $ty) ($other Unknown))))
(= (compiler:is "string" $x) (== (compiler:type $x) String))
(= (compiler:is "number" $x)
   (if (== (compiler:type $x) Number)
     (let $bits (integer:bit-length $x) (== (get-metatype $bits) Grounded))
     False))
(= (compiler:is "unsigned" $x)
   (if (compiler:is "number" $x) (>= $x 0) False))
(= (ast-internal:sym->str $x) (str:symbol->string $x))

; Import locations are exact keys in the supplied, closed catalog.
; They are not interpreted as paths. The shared module algebra handles
; qualification, lexical scope, joins and reuse of a named dependency.
(= (guest:catalog? $docs)
   (if (== (get-metatype $docs) Expression)
     (let $keys (map-atom $docs $row
       (case $row
         ((($k $v) (if (and (compiler:is "string" $k) (compiler:is "string" $v)) $k BadKey))
          ($bad BadKey))))
       (and (== (size-atom (unique-atom $keys)) (size-atom $keys))
            (== (filter-atom $keys $k (== $k BadKey)) ())))
     False))

(= (guest:lookup $docs $key)
   (foldl-atom $docs none $hit ($k $v) (if (== $key $k) (some $v) $hit)))
(= (gslt:import-path $docs $key $file)
   (if (== (guest:lookup $docs $file) none) none (some $file)))
(= (gslt:parse-module-file (Documents $parser $docs) $key $env)
   (let (some $text) (guest:lookup $docs $key)
     (case (guest:parse $parser $text)
       (((gslt:parsed-document $module LNil) (gslt:parsed $module $env))
        ((gslt:parsed-document $module $blocks) (Refused attached-strategy))
        ($bad $bad)))))
; A guest grants the stated inference parameters. Inferring another
; parameter from a misspelling can turn a diagonal into an arbitrary pair.
(= (undeclared:supply $_items $_written $_inferences $missing)
   (gslt:bad "a guest inference must declare its parameters" $missing))
(= (written:read-block $value $label $owner $n $rows $_scope)
   (gslt:bad "expected explicit rule syntax" $label))
(= (gslt:open-prepared-language $language) (gslt:prepare-language $language))
(= (gslt:ref-rules-of $id $label) (gslt:bad "foreign index" $label))
(= (gslt:ref-all-terms $id) (gslt:bad "foreign index" $id))
(= (gslt:read-token $sort $pattern) (gslt:bad "expected a constructor sort" $sort))
(= (compiler:token $rx) (gslt:bad "expected a constructor sort" $rx))

(= (guest:parse $parser $text)
   (case (reader:unique $parser $text)
     (((Parsed $tree) (gslt:decode-document $tree))
      ($bad $bad))))

; There are at most n+1 modules on a simple import path in a closed
; catalog of n documents and one root. No ambient search path is read.
(= (guest:resolve $parser $text $docs)
   (case (guest:parse $parser $text)
     (((gslt:parsed-document $module LNil)
        (let $depth (+ 1 (size-atom $docs))
          (case (gslt:theories-of (Documents $parser $docs) $docs (genv LNil) Main $module $depth)
            (((Scoped $env $scope) (Resolved $env $scope $module))
             ($bad $bad)))))
      ((gslt:parsed-document $module $blocks) (Refused attached-strategy))
      ($bad $bad))))

(= (guest:documents $text $docs)
   (if (not (and (compiler:is "string" $text) (guest:catalog? $docs))) (Outside documents)
     (let* (($parser (langdef:load-baked-parser "gslt-module-reader"))
            ($answer (guest:resolve $parser $text $docs))
            ($_ (langdef:close-parser $parser)))
       $answer)))

(= (guest:result $answer)
   (case $answer
     (((gslt:bad $reason $detail) (Refused formation $reason $detail))
      ((gslt:refused $reason $detail) (Refused formation $reason $detail))
      ($other $other))))

(= (guest:book $input)
   (if (not (theory:closed $input)) (Outside open)
     (let $result (case $input
         (((Bundle $text $docs) (guest:documents $text $docs))
          ($plain (guest:documents $plain ()))))
       (case $result
         (((Resolved $env $scope $module)
           (Book (fn job (guest:entry $env $scope $module job))))
          ($bad (guest:result $bad)))))))

(= (guest:entry $env $scope $module $job)
   (if (not (theory:closed $job)) (Outside open)
     (case $job
       (((Presentation $entry) (guest:build $env $scope $module $entry Presentation))
        ((Compile $entry) (guest:build $env $scope $module $entry))
        ((Firings $entry) (guest:build $env $scope $module $entry Firings))
        ((Firings $entry Proofs) (guest:build $env $scope $module $entry ProofFirings))
        ((Route $name $entry $links)
         (guest:route (fn key (guest:build $env $scope $module key)) $name $entry $links))
        ((Prepare $entry) (guest:service (guest:build $env $scope $module $entry) Prepare))
        ((Study $entry $sort $from $rel $to)
         (guest:service (guest:build $env $scope $module $entry)
            (quote (Study $sort $from $rel $to))))
        ((Open $entry) (guest:service (guest:build $env $scope $module $entry) Open))
        ((Scoped $entry $resets)
         (guest:service (guest:build $env $scope $module $entry) (Scoped $resets)))
        ($bad (Outside request))))))

; A route lives in the same resolved book as its entries. Keep mode,
; sort and context declarations fixed. Match the entire inference scheme
; up to bound and schematic names, retaining each rule's declared name.
(= (guest:station $entry $compiled)
   (case $compiled
     (((Compiled $n $frames $program)
       (let* (($forms (theory:records $program))
              ($fixed (filter-atom $forms $r (not (== (car-atom $r) infer))))
              ($rules (filter-atom $forms $r (== (car-atom $r) infer)))
              ($names (map-atom $rules $r (index-atom $r 1))))
         (if (not (foldl-atom $fixed True $ok $r
               (and $ok (guest:list-has
                  (quote (step native-binder result-sort congruence object-signature mode family context))
                  (car-atom $r)))))
           (Outside route-signature)
           (if (not (== (size-atom $rules) (size-atom (unique-atom $names))))
             (Rejected ambiguous-rule)
             (case (guest:load $program $forms (Scoped ()))
               (((Guest $id $v $ask) (quote (Station $entry $id $fixed $rules $names $ask)))
                ($bad $bad)))))))
      ($bad $bad))))

(= (guest:position $names $i $label)
   (if (and (< $i (size-atom $names)) (== (index-atom $names $i) $label)) $i
     (foldl-atom (range-atom 0 (size-atom $names)) -1 $j $k
       (if (== (index-atom $names $k) $label) $k $j))))

(= (guest:leg $kind (Station $a $left $before $xs $keys $source)
                    (Station $b $right $after $ys $names $target))
   (if (not (=alpha $before $after)) (Rejected signature)
     (let* (($plan (map-atom (range-atom 0 (size-atom $keys)) $i
               (let* (($label (index-atom $keys $i)) ($j (guest:position $names $i $label)))
                 (if (and (>= $j 0) (=alpha (index-atom $xs $i) (index-atom $ys $j)))
                     (To $label $j) (Missing $label)))))
            ($image (filter-atom $plan $move (== (car-atom $move) To))))
       (if (== $image ()) (Rejected disjoint)
         (if (and (not (== $kind Common)) (not (== $image $plan)))
           (Rejected uncovered)
           (if (and (== $kind Isomorphism) (not (== (size-atom $image) (size-atom $ys))))
             (Rejected extra-rules)
             (quote (Leg $kind $b $right $plan))))))))

(= (guest:extend-route $build $state $hop)
   (case $state
     (((Path $last $steps $checks)
       (case $hop
         ((($kind $entry)
            (if (not (guest:list-has (quote (Common Inclusion Isomorphism)) $kind))
              (Outside route-kind)
              (let $next (guest:station $entry ($build $entry))
                (case $next
                  (((Station $name $id $fixed $rs $labels $check)
                    (let $move (guest:leg $kind $last $next)
                      (case $move
                        (((Leg $mode $to $key $plan)
                          (let* (($longer (union-atom $steps (cons-atom $move ())))
                                 ($more (union-atom $checks (cons-atom $check ()))))
                            (quote (Path $next $longer $more))))
                         ($bad $bad)))))
                   ($bad $bad))))))
          ($bad (Outside route-leg)))))
      ($bad $bad))))

(= (guest:route $build $name $entry $links)
   (if (or (not (== (get-metatype $links) Expression)) (== $links ())) (Outside route)
     (let $first (guest:station $entry ($build $entry))
       (case $first
         (((Station $start $id $fixed $rs $labels $ask)
           (case (foldl-atom $links (quote (Path $first () ())) $state $hop
                   (guest:extend-route $build $state $hop))
             (((Path $last $steps $checks)
               (let $send (fn job (guest:carry $start $id $ask $steps $checks job))
                 (quote (RouteReady $name $start $id $steps $send))))
              ($bad $bad))))
          ($bad $bad))))))

; Replay the full question at the sender first. Only the rule ordinal
; moves. Assumptions refer to the unchanged context and parents to the
; same node positions. Each receiver rechecks the translated article.
(= (guest:relocate $to $plan $row)
   (case $row
     (((assumption $goal $i) $row)
      ((inference $goal $i $fresh $parents $reads $members)
       (case (index-atom $plan $i)
         (((To $label $j) (quote (inference $goal $j $fresh $parents $reads $members)))
          ((Missing $label) (Rejected (MissingRule $to $label)))
          ($bad (Outside rule)))))
      ($bad (Outside route-proof)))))

(= (guest:transfer $state (Leg $kind $to $id $plan) $check $goal $budget)
   (case $state
     (((Delivered $from $claim $article)
       (let* (($rows (map-atom (cdr-atom $article) $row (guest:relocate $to $plan $row)))
              ($blocked (filter-atom $rows $r
                 (not (guest:list-has (quote (inference assumption)) (car-atom $r))))))
         (if (== $blocked ())
           (let $proof (cons-atom derivation $rows)
             (case ($check (quote (Query (Replay $proof) $goal $budget)))
               (((Checked $key) (if (== $key $id) (quote (Delivered $id $goal $proof))
                                                  (Rejected receiver)))
                ($bad $bad))))
           (car-atom $blocked))))
      ($bad $bad))))

(= (guest:carry $start $id $ask $steps $checks $job)
   (if (not (theory:closed $job)) (Outside open)
     (case $job
       (((At $entry $query)
         (if (== $start $entry) ($ask $query)
           (let* (($names (map-atom $steps $leg (index-atom $leg 2)))
                  ($i (guest:position $names 0 $entry)))
             (if (< $i 0) (Outside entry)
               (let $use (index-atom $checks $i) ($use $query))))))
        ((Carry $claim $article $budget)
         (case ($ask (quote (Query (Replay $article) $claim $budget)))
           (((Checked $key)
             (if (not (== $key $id)) (Rejected sender)
               (foldl-atom (range-atom 0 (size-atom $steps))
                 (quote (Delivered $id $claim $article)) $state $i
                 (guest:transfer $state (index-atom $steps $i)
                                  (index-atom $checks $i) $claim $budget))))
            ($bad $bad))))
        ($bad (Outside request))))))

(= (guest:service $compiled $boundary)
   (case $compiled
     (((Compiled $rules $frames $program)
       (guest:load $program (theory:records $program) $boundary))
      ($bad $bad))))

(= (guest:build $env $scope $module $entry)
   (guest:build $env $scope $module $entry Inferences))
(= (guest:build $env $scope $module $entry $target)
   (guest:result
     (case (gslt:entry-in $env $scope $module $entry)
       (((gslt:theory-value $name $value)
         (case (gslt:read-presentation $name $value)
           (((Presentation $lang $named)
             (if (== $target Presentation) (Presented $name $lang $named)
                 (gslt:compile-judgment-theory $target $lang $named LNil LNil)))
            ($bad $bad))))
        ($bad $bad)))))

(= (guest:compile $input $entry)
   (case (guest:book $input)
     (((Book $select) ($select (quote (Compile $entry))))
      ($bad $bad))))
(= (guest:firings $input $entry)
   (case (guest:book $input)
     (((Book $select) ($select (quote (Firings $entry))))
      ($bad $bad))))
(= (guest:firings $input $entry Proofs)
   (case (guest:book $input)
     (((Book $select) ($select (quote (Firings $entry Proofs))))
      ($bad $bad))))
(= (guest:open $input $entry)
   (case (guest:book $input)
     (((Book $select) ($select (quote (Open $entry))))
      ($bad $bad))))
(= (guest:scoped $input $entry $resets)
   (case (guest:book $input)
     (((Book $select) ($select (quote (Scoped $entry $resets))))
      ($bad $bad))))

; The compiled program belongs to the receiver. Its vocabulary is a
; closed value with no rules and can be reused by an independent fold.
; Read the port sorts from the selected program, never from a claim.
; Drop the schematic variables in the modes before closing over them.
(= (guest:load $program $forms $boundary)
   (let* (($kinds (unique-atom (map-atom $forms $r (car-atom $r))))
          ($ok (foldl-atom $kinds True $valid $k
            (and $valid (not (== () (filter-atom
              (quote (step native-binder result-sort congruence object-signature mode family infer context rewrite equation))
              $label (== $label $k)))))))
          ($decls (filter-atom $forms $r
                    (or (== (car-atom $r) result-sort) (== (car-atom $r) congruence))))
          ($vocab (quote (Vocabulary $decls)))
          ($modes (filter-atom $forms $r (== (car-atom $r) mode)))
          ($ports (map-atom $modes $row
             (Ports (index-atom $row 1) (- (size-atom (index-atom $row 2)) 1)
                                        (- (size-atom (index-atom $row 3)) 1)
                                        (cdr-atom (index-atom $row 4))))))
     (if (not $ok) (Outside program)
      (case (syntax:describe $vocab ())
        (((Signature $v $ss $cs $hs)
          (let $id (GuestRules (sha256 $program))
            (if (== $boundary Prepare)
              (Prepared (fn job (guest:select $id $program $ports $vocab job)))
              (guest:select $id $program $ports $vocab $boundary))))
         ($bad $bad))))))

; A prepared entry shares the immutable compiled theory and declaration
; table. Each receiver still chooses its policy and issues its own checks.
(= (guest:select $id $program $ports $vocab $job)
   (if (not (theory:closed $job)) (Outside open)
     (case $job
       ((Open (guest:attach $id $program $ports $vocab Plain))
        ((Study $sort $from $rel $to)
         (if (guest:relation $sort $rel)
           (let $case (quote (Problem $id $program $vocab $sort $from $rel $to))
             (Study (fn request (guest:consider $case (Prior None () None) request))))
           (Outside relation)))
        ((Scoped $resets)
         (case (syntax:checker $vocab $resets)
           (((Ready $verify)
              (guest:attach (ScopedGuest $id $resets) $program $ports $vocab $verify))
            ($failure $failure))))
        ($bad (Outside request))))))

(= (guest:attach $id $program $ports $vocab $verify)
   (let $ask (fn q (guest:request $id $program $ports $verify q))
     (quote (Guest $id $vocab $ask))))

(= (guest:request $id $program $ports $verify $request)
   (if (not (theory:closed $request)) (Outside open)
     (case $request
       ((Ports $ports)
        ((Query $action $claim $budget)
         (case (theory:preflight $claim $budget)
           ((Ok (guest:ask $id $program $ports $verify $action $claim $budget))
            ($bad $bad))))
        ((Proof $action $sort $from $rel $to $budget)
         (guest:proof $id $program $verify $action $sort $from $rel $to $budget))
        ($bad (Outside request))))))

; At a scoped interface validate only the public terms. This is not a
; statement about intermediate premises of the guest's own derivation.
(= (guest:boundary $verify $head $sorts $args $start $budget)
   (if (== $verify Plain) Ok (syntax:ports $verify For $head $sorts $args $start $budget)))

(= (guest:ask $id $program $ports $verify $action $claim $budget)
   (if (or (not (== (get-metatype $claim) Expression)) (== $claim ())) (Outside judgment)
     (let* ((($op $args) (decons-atom $claim))
            ($n (size-atom $args))
            ($declared (filter-atom $ports (Ports $head $i $o $sorts)
               (and (== $head $op) (== $n (if (== $action Infer) $i (+ $i $o)))))))
       (case $declared
         ((((Ports $head $i $o $sorts))
           (if (not (== (size-atom $sorts) (+ $i $o))) (Outside ports)
             (case (guest:boundary $verify $head $sorts $args 0 $budget)
               ((Ok (guest:query $id $program $verify $action $claim $budget $sorts $i))
                ($failure $failure)))))
          ($bad (Outside judgment)))))))

(= (guest:query $id $program $verify $action $claim $budget $sorts $i)
   (let $goal (theory:goal $claim)
     (case $action
       ((Infer (guest:synthesize $id $program $verify $claim $goal $budget $sorts $i))
        (Check (theory:dispatch $id $claim $budget Check $program $goal))
        (Explain (theory:dispatch $id $claim $budget Explain $program $goal))
        ((Replay $article) (theory:inspect $id $program $goal $article $budget Check))
        ($bad (Outside operation))))))

; One proof per returned occurrence. The input-only query cannot
; certify an answer; replay a full question with the proposed outputs.
(= (guest:synthesize $id $program $verify $claim $goal $budget $sorts $i)
   (let $trace (theory:dispatch $id $claim $budget Infer $program $goal)
     (case (theory:from-trace $id $trace)
       (((Candidates $rows)
         (let* (($article (reflect $rows))
                ($answer (theory:conclusion-with theory:guest-result $claim $article))
                ($target (theory:goal $answer)))
           (case (theory:inspect $id $program $target $article $budget Check)
             (((Checked $key)
               (let ($head $args) (decons-atom $answer)
                 (if (not (== (size-atom $args) (size-atom $sorts))) (Outside ports)
                   (case (guest:boundary $verify $head $sorts $args $i $budget)
                     ((Ok (quote (Inferred $id $answer $article)))
                      ($failure $failure))))))
              ($bad $bad)))))
        ($bad $bad)))))

; A candidate supplies only a witness. Even the endpoint sort, both
; terms and the relation are reconstructed at the receiver's question.
(= (guest:relation $sort $rel)
   (and (compiler:is "string" $sort) (or (== $rel =) (or (== $rel ~>) (== $rel ~>*)))))

(= (guest:goal $verify $sort $from $rel $to $budget)
   (if (not (guest:relation $sort $rel)) (Outside relation)
     (case (theory:preflight (quote (Endpoints $from $to)) $budget)
       ((Ok
         (case (guest:boundary $verify Proof ($sort $sort) (quote ($from $to)) 0 $budget)
           ((Ok (let* (($x (theory:lower $from)) ($y (theory:lower $to)))
                   (quote (Goal (prove $sort $x $rel $y)))))
            ($failure $failure))))
        ($bad $bad)))))

(= (guest:proof $id $program $verify $action $sort $from $rel $to $budget)
   (case (guest:goal $verify $sort $from $rel $to $budget)
     (((Goal $goal)
       (case $action
       ((Find (guest:find $id $program $verify $goal $budget False))
        (Explore (guest:find $id $program $verify $goal $budget True))
        ((Replay $w) (guest:replay-verdict (guest:recheck $id $program $verify $goal $w $budget)))
        ($bad (Outside operation)))))
      ($other $other))))

; Walk the top-level states of the replayed path, not a purported
; reading supplied by the caller. A segment may itself have conversions.
(= (guest:state $verify $sort $t $index $budget)
   (case ($verify (quote (Image $sort $t $budget)))
     ((Ok Ok)
      ((Rejected scope) (quote (Blocked $index $sort $t)))
      ((Pending $why) (Pending (Scope Path $index $sort $why)))
      ($other $other))))

(= (guest:states $verify $sort $w $budget)
   (if (not (== (car-atom $w) witness)) (Outside path)
     (let (At $end $status)
       (foldl-atom (cdr-atom $w) (At 0 Ok) $prev $edge
         (let (At $i $ok) $prev
           (if (== $ok Ok)
             (At (+ 1 $i) (guest:edge $verify $sort $edge (+ 1 $i) $budget))
             $prev)))
       $status)))

; Index zero is the origin. A path segment can have more than one
; elementary motion. The ordinal inside such a segment is local to it.
(= (guest:edge $verify $sort $edge $i $budget)
   (case $edge
     (((prove $s $x $rel $y $w)
       (if (not (== $s $sort)) (Outside path-sort)
         (case (guest:state $verify $s $x (- $i 1) $budget)
           ((Ok (case (guest:state $verify $s $y $i $budget)
                  ((Ok (guest:states $verify $s $w $budget))
                   ($bad $bad))))
            ($bad $bad)))))
      ((structural $t) (guest:state $verify $sort $t $i $budget))
      ((symmetry $t $e)
       (case (guest:state $verify $sort $t $i $budget)
         ((Ok (guest:edge $verify $sort $e $i $budget))
          ($bad $bad))))
      ($other
       (if (or (== (car-atom $edge) forward)
               (or (== (car-atom $edge) reverse) (== (car-atom $edge) rewrite)))
         (let* (($place (index-atom $edge 2))
                ($next (index-atom $edge 3))
                ($rep (if (> (size-atom $place) 1) (index-atom $place 1) None))
                ($before (case $rep
                   (((in $t) (guest:state $verify $sort $t (- $i 1) $budget))
                    ($none Ok)))))
           (if (== $before Ok) (guest:state $verify $sort $next $i $budget) $before))
         (Outside path))))))

(= (guest:checked-path $id $verify (prove $s $x $rel $y $w) $budget)
   (case (guest:state $verify $s $x 0 $budget)
     ((Ok
       (case (guest:states $verify $s $w $budget)
         ((Ok (case (guest:state $verify $s $y (- (size-atom $w) 1) $budget)
                ((Ok (Checked $id))
                 ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (guest:recheck $id $program $verify $goal $w $budget)
   (if (not (and (== (get-metatype $w) Expression) (not (== $w ())))) (Outside witness)
     (if (not (== (car-atom $w) witness)) (Outside witness)
       (let* (($full (union-atom $goal (cons-atom $w ())))
               ($cmd (if (== $verify Plain) check-proof read-proof)))
         (case (theory:run-command $program (quote ($cmd $full)) $budget)
           ((((proof checked $work)) (if (== $verify Plain) (Checked $id) (Outside reading)))
            (((proof-reading $path) (proof checked $work))
              (guest:checked-path $id $verify $path $budget))
            (((proof invalid-witness $work)) (Rejected witness))
            (((proof unfinished $work)) (Pending replay))
            ($other (Outside response))))))))

; Replay is about this particular article. Discovery may learn a
; forbidden vertex from the receiver's own failed scope check, then
; try another path. A work cut or malformed witness teaches no such fact.
(= (guest:replay-verdict $result)
   (case $result
     (((Blocked $i $sort $t) (Rejected (Scope Path $i $sort)))
      ($other $other))))

(= (guest:find $id $program $verify $goal $budget $report)
   (let (Search $status $history $work)
        (guest:seek $id $program $verify $goal $budget $budget () Run)
     (if $report
       (let $why (map-atom $history (Blocked $i $sort $t) (Scope Path $i $sort))
         (quote (Search $status (Avoided $why) (Work $work))))
       $status)))

; Run and a sequence of slices consume the very same discovery
; question. A slice yields the cursor, never a proof from a status bit.
(= (guest:discover $program $request $left $mode)
   (case $mode
     ((Run
       (case (theory:run-command $program $request $left)
         ((($w (proof proved (work $n))) (quote (Candidate $w $n Run)))
          (((proof refused (work $n))) (End $n))
          (((proof unfinished (work $n))) (Cut $n))
          ($other (Outside response)))))
      ((Slice $steps)
       (case (theory:command-text $program $request)
         (((Command $text)
           (let $h (transform:frontier $text $left)
             (case $h
               (((Refused $reason) (Outside frontier))
                ($reader (guest:poll $reader $steps))))))
          ($bad $bad))))
      ((Resume $reader $steps) (guest:poll (work:fork $reader) $steps)))))

(= (guest:poll $reader $steps)
   (let* (((ProofFrontier $a $before $b $c $d) (work:view $reader))
          ((Page $xs $status) (take $reader 1 $steps))
          ((ProofFrontier $count $calls $spent $rest $state) (work:view $reader)))
     (case $status
       ((paused (Yield $reader $spent))
        (incomplete (Cut $spent))
        (complete
          (case $xs
            ((() (End $spent))
             (((prove $s $x $rel $y $w))
               (let $remain (- $steps (- $calls $before))
                 (quote (Candidate $w $spent (Slice $remain)))))
             ($bad (Outside response)))))
        ($other (Outside response))))))

(= (guest:seek $id $program $verify $goal $budget $left $history $mode)
   (if (== $left 0) (Search (Pending search) $history $budget)
     (let* (($cuts (map-atom $history (Blocked $i $s $x) (quote (at $s $x))))
            ($request (if (== $cuts ()) $goal
                        (union-atom $goal (cons-atom (cons-atom avoiding $cuts) ())))))
       (case (guest:discover $program $request $left $mode)
         (((Candidate $w $n $next)
           (let* (($rest (- $left $n)) ($spent (- $budget $rest)))
             (case (guest:recheck $id $program $verify $goal $w $budget)
               (((Checked $owner) (quote (Search (Proved $id $w) $history $spent)))
                ((Blocked $i $sort $t)
                 (let $key (quote (at $sort $t))
                   (if (or (<= $n 0) (not (== (filter-atom $cuts $k (== $k $key)) ())))
                     (Search (Pending representation) $history $spent)
                     (guest:seek $id $program $verify $goal $budget $rest
                        (union-atom $history (quote ((Blocked $i $sort $t)))) $next))))
                ($bad (Search $bad $history $spent))))))
          ((End $n) (Search (NotDerived $id) $history (+ (- $budget $left) $n)))
          ((Cut $n) (Search (Pending search) $history (+ (- $budget $left) $n)))
          ((Yield $reader $n)
           (Search (Paused $reader $left) $history (+ (- $budget $left) $n)))
          ($other (Search $other $history Unknown)))))))

; A book owner can compare receiving policies for a fixed question.
; A scoped Guest has no operation for weakening its own boundary.
(= (guest:consider $problem $prior $request)
   (if (not (theory:closed $request)) (Outside open)
     (case $request
       (((Under $cuts $budget) (guest:under $problem $prior $cuts $budget Run))
        ((Under $cuts $budget $steps)
          (if (guest:quota $steps)
            (guest:under $problem $prior $cuts $budget (Slice $steps))
            (Outside advances)))
        ($bad (Outside request))))))

(= (guest:quota $n)
   (if (theory:budget $n) (<= $n 9223372036854775807) False))

(= (guest:under $problem $prior $cuts $budget $mode)
   (if (and (not (== $mode Run)) (not (guest:quota $budget))) (Outside budget)
     (let (Problem $rule $program $vocab $sort $from $rel $to) $problem
       (case (syntax:checker $vocab $cuts)
         (((Ready $verify)
            (case (guest:goal $verify $sort $from $rel $to $budget)
              (((Goal $goal)
                (guest:continue $problem $prior (ScopedGuest $rule $cuts)
                                $verify $goal $budget $mode))
               ($bad $bad))))
          ($other $other))))))

; Only a renewed refusal earns a cut at a different policy. An
; inconclusive retest therefore costs work but cannot eliminate a route.
(= (guest:refresh $verify $history $budget)
   (filter-atom $history (Blocked $i $sort $x)
     (== ($verify (quote (Image $sort $x $budget))) (Rejected scope))))

(= (guest:resume $id $program $verify $goal $budget $kept $last $mode)
   (case $last
     (((Proof $w)
        (case (guest:recheck $id $program $verify $goal $w $budget)
          (((Checked $same) (quote (Search (Proved $id $w) $kept 0)))
           ((Blocked $i $sort $t)
            (guest:seek $id $program $verify $goal $budget $budget
               (union-atom $kept (quote ((Blocked $i $sort $t)))) $mode))
           ($bad (Search $bad $kept 0)))))
      (None (guest:seek $id $program $verify $goal $budget $budget $kept $mode)))))

(= (guest:continue $problem (Prior $old $history $last) $id $verify $goal $budget $mode)
   (let* (($program (index-atom $problem 2))
          ($kept (if (== $id $old) $history (guest:refresh $verify $history $budget)))
          ($result (guest:resume $id $program $verify $goal $budget $kept $last $mode)))
     (guest:deliver $problem $id $verify $goal $budget $last
                    (size-atom $history) (size-atom $kept) $result)))

; Work is cumulative within one Under request. An Advance forks
; the saved reader, so this same continuation can be used again.
(= (guest:more $problem $id $verify $goal $budget $prior $reader $left $request)
   (if (not (theory:closed $request)) (Outside open)
     (case $request
       (((Advance $steps)
         (if (not (guest:quota $steps)) (Outside advances)
           (let* (((Prior $old $history $last) $prior)
                  ($program (index-atom $problem 2))
                  ($count (size-atom $history))
                  ($result (guest:seek $id $program $verify $goal $budget $left $history
                              (Resume $reader $steps))))
             (guest:deliver $problem $id $verify $goal $budget $last $count $count $result))))
        (View (work:view $reader))
        ($other (guest:consider $problem $prior $request))))))

(= (guest:deliver $problem $id $verify $goal $budget $last $before $reused
                  (Search $answer $cuts $work))
   (let* (($proof (case $answer
             (((Proved $key $w) (quote (Proof $w)))
              ((Pending $which) (if (== $work 0) $last None))
              ($other None))))
          ($state (quote (Prior $id $cuts $proof)))
          ($learned (- (size-atom $cuts) $reused))
          ($forgot (- $before $reused)))
     (case $answer
       (((Paused $reader $left)
          (Pass (Pending frontier) (Kept $reused) (Removed $forgot) (Learned $learned) (Work $work)
            (fn request (guest:more $problem $id $verify $goal $budget $state $reader $left request))))
        ($other
          (Pass $answer (Kept $reused) (Removed $forgot) (Learned $learned) (Work $work)
            (fn request (guest:consider $problem $state request))))))))
