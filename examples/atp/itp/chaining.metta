!(import! &self ./ordered.metta)
!(import! &self ./congruence.metta)

; The obligation of a centre clause C is to derive the empty clause
; from it. A binary inference consumes the cost of the entire
; side derivation and leaves one new obligation. Applications carry
; explicit parent instantiations and a literal position in each parent.
;
; In chain mode every side is an input. In tree mode every new centre
; can serve as a lemma. Dispatch pairs when the later centre opens.
; This covers both orientations and fresh self-inferences.
(= (spn:publish $kb $id $clause $vars $op $ps $size $eq)
   (let* (($_c (add-atom $kb (clause $id $clause)))
          ($_why (add-atom $kb (step $id (Recipe $vars $op) $ps)))
          ($_price (add-atom $kb (Price $id $size $eq))))
      $id))
; A goal-directed option for conditional equations. Resolve the guards
; with unit facts. A fully discharged equation can then rewrite any
; negative goal. Only instantiate guards inside the input vocabulary.
; This intentionally trades coverage for a much smaller lemma table.
(= (spn:role $clause)
   (if (foldl-atom $clause True $ok $l (and $ok (gc:negative? $l))) Full
       (if (== (size-atom $clause) 1) Fact Guard)))
(= (spn:vocabulary $words $cs)
   (collapse
     (let* (($clause (superpose $cs)) (($_sign $atom) (superpose $clause))
            ((Hole $sub $_h $_ctx) (gc:atom-holes $atom)))
        (if (matrix:ground $sub) (add-atom $words (Word $sub)) (empty)))))
(= (spn:allowed $words (Parent $_ $_p $args))
   (foldl-atom $args True $ok $a
      (if $ok (if (gc:var? $a) True
                  (if (matrix:ground $a)
                      (== (collapse (match $words (Word $a) yes)) (yes)) False)) False)))
(= (spn:admit? $context $op $clause)
   (case $context
     (((Guarded $words)
        (if (== (spn:role $clause) Full) True
            (case $op
              (((Resolve $a $b) (and (spn:allowed $words $a) (spn:allowed $words $b)))
               ($_other True)))))
      ($_other True))))
(= (spn:index $kb $mode $i)
   (let* (($c (match $kb (clause $i $v) $v))
          ($xs (matrix:parameters $c ()))
          ($role (case $mode ((guarded (spn:role $c)) (congruence UnitHorn) ($_other Full)))))
      (collapse (spx:positions $kb $i $xs $c $role))))
(= (spn:seed $kb $front $cal $mode $d $q $i $c)
   (let* (($args (matrix:parameters $c ()))
          ($_add (spn:publish $kb $i $c $args (Input $i) () 1 0))
          ($_side (if (not (== (get-metatype $mode) Expression)) ()
                      (let $_v (spn:index $kb $mode $i)
                        (add-atom $kb (active $i)))))
          ($focus (case $mode ((tree True) (guarded True) (congruence True) ((chain $roots) (matrix:has $i $roots)))))
          ($_work (if (and $focus (spn:possible? $cal $c $d $q))
                     (let $_mark (add-atom $kb (Centre $i))
                       (add-atom $front ((Need $d 1 $q ((Close $i))) ())))
                     ())))
      (+ $i 1)))

; In the ordered calculus each positive equation weighs two, every
; other literal one. Each negative predicate also needs a resolution
; and the last positive literal needs a binary step. The final positive
; equation requires at least one rewrite. The remaining node allowance
; includes the already reserved centre. See SuperpositionBudget.lean.
(= (spn:bound (Debt $n $pos $eq) ($sign $atom))
   (let* (($p (== $sign gc:pos)) ($e (gc:equation? $atom))
          ($cost (if (== $p $e) 2 1)))
     (Debt (+ $n $cost) (or $pos $p) (or $eq (and $p $e)))))
(= (spn:possible? $cal $c $d $q)
   (if (== $c ()) True
       (if (<= $d (size-atom $c)) False
           (case $cal
             (((Calculus kbo $_)
                (let* (((Debt $w $pos $eq) (foldl-atom $c (Debt 0 False False)
                                                 $m $lit (spn:bound $m $lit)))
                       ($need (if $pos (+ $w 1) $w)))
                   (and (> $d $need) (or (not $eq) (> $q 0)))))
              ($_other True))))))

; Test budgets together. A longer proof with fewer rewrites can be the
; only usable one. Recover the uninstantiated clause before comparing
; sharing. A unifiable clause need not be a variant.
(= (spn:dominated $kb $c $size $eq)
   (let $hits (collapse (match $kb (clause $i $c) $i))
     (if (== $hits ()) False
         (not (== () (collapse (once
           (let $id (superpose $hits)
             (match $kb (, (Centre $id) (Price $id $s $q) (clause $id $old))
               (if (and (<= $s $size) (<= $q $eq))
                   (if (=alpha $c $old) yes (empty))
                   (empty)))))))))))
(= (spn:cost $kb $i ($p)) (Spend 1 0))
(= (spn:cost $kb $i ($a $b))
   (let $side (if (== $i $a) $b $a)
      (match $kb (Price $side $n $q) (Spend (+ 1 $n) $q))))
(= (spn:charge (Super $_from $_dir $_into $_path)) 1)
(= (spn:charge (Resolve $_a $_b)) 0)
(= (spn:charge (Delete $_p)) 0)
(= (spn:charge (Factor $_p $_second)) 0)
(= (spn:charge (EqFactor $_p $_a $_second $_b)) 0)

; D includes the one node reserved for the centre's input. When the
; residual is empty, discharge that last obligation immediately.
(= (spn:edge $kb $cal $context $i $d $q $size $eq (Make $op $ps $c))
   (let* (((Spend $l $u) (spn:cost $kb $i $ps))
          ($charge (+ $u (spn:charge $op)))
          ($last (== $c ()))
          ($len (if $last (+ $l 1) $l))
          ($arity (if $last 0 1))
          ((Next $e $k $r) (nc:permit $d 1 $q $len $arity $charge))
          (True (spn:possible? $cal $c $e $r))
          (True (spn:admit? $context $op $c))
          ($s (+ $size $l))
          ($w (+ $eq $charge)))
      (if (spn:dominated $kb $c $s $w) (empty)
          (let* (($id (match $kb (Cursor $j) $j))
                 ($_prior (remove-atom $kb (Cursor $id)))
                 ($new (+ $id 1))
                 ($_advance (add-atom $kb (Cursor $new)))
                 ($xs (matrix:parameters $c ()))
                 ($_record (spn:publish $kb $id $c $xs $op $ps $s $w))
                 ($_mark (add-atom $kb (Centre $id))))
             (if $last (Move $e $k $r () ($id))
                 (Move $e $k $r ((Close $id)) ()))))))
(= (spn:activate $kb $mode $i $size)
   (if (not (== (get-metatype $mode) Expression))
       (let $_added (spn:index $kb $mode $i) (add-atom $kb (active $i)))
       (if (> $size 1) (spn:index $kb $mode $i) ())))
(= (spn:move (Run $kb $cal $mode $context) $d 1 $q (Close $i))
   (if (== (collapse (match $kb (clause $i ()) empty-clause)) ())
       (if (< $d 2) (empty)
           (let* (((Price $s $w) (match $kb (Price $i $a $b) (Price $a $b)))
                  ($_ready (spn:activate $kb $mode $i $s))
                  ($next (if (== $d 2) (spx:unary $kb $cal $i)
                             (spx:infer $kb $cal $i (Limit $d $q)))))
              (spn:edge $kb $cal $context $i $d $q $s $w $next)))
       (let (Next $e $k $u) (nc:permit $d 1 $q 1 0 0)
          (Move $e $k $u () ($i)))))

(= (spn:search $kb $mode $cal $cs $d $q)
   (let* (($front (new-space map replace))
          ($n (foldl-atom $cs 0 $i $c (spn:seed $kb $front $cal $mode $d $q $i $c)))
          ($_init (add-atom $kb (Cursor $n)))
          ($context (if (== $mode guarded)
                        (let* (($words (new-space set))
                               ($_build (spn:vocabulary $words $cs))) (Guarded $words)) Full))
          ($steps (Generate spn:move (Run $kb $cal $mode $context)))
          ($result (nc:layers $steps $front))
          ($count (match $kb (Cursor $nxt) $nxt)))
      (case $result
        ((Miss (if (== $mode congruence) (ccp:finish $kb 0 $count $d $q)
                   (NoProofWithin $d $q $count)))
         ((Path ($root) $rounds)
           (let* ((($cost $uses) (match $kb (Price $root $s $e) ($s $e)))
                  ($article (spx:article $kb $root)))
              (Found $cost $uses (Proof $rounds $count $root $article))))))))
(= (spn:mode? congruence $n) (> $n 0))
(= (spn:mode? guarded $n) True)
(= (spn:mode? tree $n) True)
(= (spn:mode? (chain $ids) $n)
   (if (== (get-metatype $ids) Expression)
       (foldl-atom $ids True $ok $i
          (if (langdef:natural-budget? $i) (and $ok (< $i $n)) False))
       False))
(= (spn:request? $mode $cs)
   (if (== (spn:mode? $mode (size-atom $cs)) True)
       (if (== $mode congruence)
           (if (matrix:ground $cs)
               (case (car-atom $cs) ((((gc:neg (gc:eq $_l $_r))) True) ($_bad False)))
               False)
           True)
       False))
(= (plan:chain (Request $policy $raw))
   (plan:chain (Request ordinary $policy $raw)))
(= (plan:chain (Request $view ($mode $order $select $size $quota) $raw))
   (case (gc:clauses $raw)
     (((Refused $why) (Refused $why))
      ($initial
       (if (and (and (langdef:natural-budget? $size) (langdef:natural-budget? $quota))
                (and (spx:view? $view)
                     (and (gc:policy? (lightest $order $select)) (spn:request? $mode $initial))))
           (if (== $size 0) (NoProofWithin 0 $quota 0)
               (let* (($kb (new-space))
                      ($_view (add-atom $kb (View $view)))
                      ($_a (add-atom $kb (opposite (gc:pos $x) (gc:neg $x))))
                      ($_b (add-atom $kb (opposite (gc:neg $y) (gc:pos $y))))
                      ($_ranks (gc:rank-symbols $kb $order $initial))
                      ($cal (gc:calculus-of $order $select none)))
                 (spn:search $kb $mode $cal $initial $size $quota)))
           InvalidPolicy)))))
