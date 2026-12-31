; A finite frame and the requested formula are fixed by the receiver.
; Proof rows select terms, positions and branches. They cannot change
; the carrier, the transition relation or the proposed theorem.
!(import! &self json)
!(import! &self guest (book))
!(import! &self str)
!(import! &self nat)
!(import! &self empty (Void))
!(import! &self hedberg (Found Excluded))

; A list of obligations is a family indexed by position. Each pick
; advances the position, consumes a proof at that position, and
; decreases both the remaining length and the required count.
(: entry (Definition
  (Pi A (Sort 0) (Pi rest (Pi i Nat (Sort 0)) (Pi i Nat (Sort 0))))
  (fn A (fn rest (fn i (IndG Nat (Params) (fn j (Sort 0))
     (Cases (Case zero A) (Case succ (fn j (fn ih (App rest j)))))
     (Indices) i))))))

(: Picks (Inductive 1
  (Pi test (Pi i Nat (Sort 0)) (Pi offset Nat (Pi width Nat (Pi need Nat (Sort 0)))))
  (Constructors
    (enough (Pi test (Pi i Nat (Sort 0)) (Pi b Nat (Pi n Nat (Picks test b n zero)))))
    (useHere (Pi test (Pi i Nat (Sort 0)) (Pi b Nat (Pi n Nat (Pi k Nat
       (Pi item (App test b) (Pi next (Picks test (succ b) n k)
          (Picks test b (succ n) (succ k)))))))))
    (skipHere (Pi test (Pi i Nat (Sort 0)) (Pi b Nat (Pi n Nat (Pi k Nat
       (Pi next (Picks test (succ b) n k) (Picks test b (succ n) k))))))))))

!(import! &self family-equations (tel:fresh tel:bind))
; A zero mark excludes the point. A positive mark includes it. A
; recursive premise in an inductive proof must strictly decrease the
; mark, while a coinductive proof only requires another included point.
(: Marked (Inductive 0 (Pi n Nat (Sort 0))
   (Constructors (marked (Pi k Nat (Marked (succ k)))))))
(: lowerBy (Definition (Pi n Nat (Pi gap Nat Nat))
   (fn n (fn gap (IndG Nat (Params) (fn m Nat)
     (Cases (Case zero n) (Case succ (fn m (fn total (succ total)))))
     (Indices) gap)))))
(: Below (Inductive 0 (Pi child Nat (Pi parent Nat (Sort 0)))
   (Constructors (lower (Pi k Nat (Pi gap Nat
       (Below (succ k) (succ (succ (Ref lowerBy k gap))))))))))

(: required (Definition (Pi n Nat (Pi obligation (Sort 0) (Sort 0)))
   (fn n (fn obligation (IndG Nat (Params) (fn i (Sort 0))
     (Cases (Case zero Unit) (Case succ (fn i (fn ih obligation))))
     (Indices) n)))))
(: atMark (Definition (Pi n Nat (Pi rest (Pi i Nat Nat) (Pi i Nat Nat)))
   (fn n (fn rest (fn i (IndG Nat (Params) (fn j Nat)
      (Cases (Case zero n) (Case succ (fn j (fn ih (App rest j)))))
      (Indices) i))))))

; A name is a string in the frame. Ordinals come from declaration
; order. Parallel labels may have the same endpoints.
(= (name $x) (if (== (get-metatype $x) Symbol) (str:symbol->string $x) $x))
(= (text? $x) (and (== (get-type $x) (Typed String)) (not (== $x ""))))
(= (has $xs $x) (foldl-atom $xs False $found $y (or $found (== $x $y))))
(= (distinct $xs) (== (size-atom $xs) (size-atom (unique-atom $xs))))
(= (position $xs $x)
   (let ($i) (filter-atom (range-atom 0 (size-atom $xs)) $k (== (index-atom $xs $k) $x)) $i))
(= (keyed $entries $s)
   (let ($v) (filter-atom $entries $p (== (index-atom $p 1) $s)) $v))
; Ground terms use a constructor name for a constant and a nonempty
; tuple of arguments after the name for a proper application. The wire
; spelling parenthesizes even a constant.
(= (key $id $args) (if (== $args ()) $id (cons-atom $id $args)))
(= (head-name $x) (if (== (get-metatype $x) Expression) (car-atom $x) $x))
(= (wire-term $x)
   (if (text? $x) (cons-atom $x ())
      (cons-atom (car-atom $x) (map-atom (cdr-atom $x) $a (wire-term $a)))))

(= (point $sorts $i ($n $s))
   (let* (($k (position $sorts $s)) ($wire (repr (wire-term $n))))
     (Point $n $s $wire $i $k)))
(= (read-frame (Frame $name $sorts $vertices $steps))
   (let* (((Contextual 0 $_closed) (scope:generalize ($name $sorts $vertices $steps)))
          ($signature (map-atom $vertices ($x $s)
                        (let True (text? $x) (Ctor $x $s ())))))
      (frame-model $name $sorts $vertices $steps $signature)))

(= (frame-model $name $sorts $vertices $steps $signature)
   (let* ((True (text? $name))
          (True (distinct $sorts))
          (True (foldl-atom $sorts True $ok $s (and $ok (text? $s))))
          ($points (map-atom (range-atom 0 (size-atom $vertices)) $i
                    (point $sorts $i (index-atom $vertices $i))))
          (True (distinct (map-atom $points $p (index-atom $p 1))))
          (True (distinct $steps))
          ($links (map-atom $steps ($r $x $y)
                   (let True (text? $r) (Link $r (keyed $points $x) (keyed $points $y)))))
          (True (== (size-atom $links) (size-atom $steps))))
     (Model $name $sorts $points $links $signature)))

; A closed page denotes the initial finite model of its selected
; declarations. Preserve the list of sorts, including empty ones.
; The typed presentation and the authored compiler receive two jobs
; in the same resolved book. Neither receives a proposed proof.
(= (declared LNil) ())
(= (declared (LCons $x $xs)) (cons-atom $x (declared $xs)))

(= (item-data (item (origin $site $origin $_original) (lbl $kind $_key) $body))
   (let True (and (nat:integer? $site) (== $origin $kind))
     (case $body
       (((dsort $id none) (let "sort" (name $kind) (SortName $id)))
        ((dterm $ctor) (let "term" (name $kind) (Constructor $ctor)))
        ((drewrite $step) (let "rewrite" (name $kind) (Rule $step)))
        ($_ (fail))))))

(= (items-of $entries $tag)
   (map-atom (filter-atom $entries $item (== (car-atom $item) $tag)) $r (index-atom $r 1)))

(= (constructor $types (grule $id $sort $fields none bare))
   (let* ((True (text? $id)) (True (has $types $sort))
          ($params (declared $fields))
          (True (distinct (map-atom $params $p (index-atom $p 1))))
          ($args (map-atom $params (psimple $name (tbase $domain))
             (let* ((True (text? $name)) (True (has $types $domain))) $domain))))
     (Ctor $id $sort $args)))

(= (ground (apply $id $args))
   (key $id (map-atom (declared $args) $x (ground $x))))
(= (named-step (rewrite $id LNil LNil $from $to none))
   ($id (ground $from) (ground $to)))

; Count every constructor occurrence in the expanded carrier before
; allocating any tuple. For an existing product with n choices and t
; nodes in all, extending by m choices of weight u gives nm choices of
; total weight tm + nu. A zero factor makes the whole product empty.
(= (extent $known $args $budget)
   (let $cols (map-atom $args $sort (keyed $known $sort))
     (if (foldl-atom $cols False $empty $col (or $empty (== (index-atom $col 3) 0)))
       (Size 0 0)
       (foldl-atom $cols (Size 1 1) (Size $n $t) (Ready $_s $_cs $m $u)
         (let* (($w (+ (* $t $m) (* $n $u))) (True (<= $w $budget)))
           (Size (* $n $m) $w))))))

; A sort can be closed only after all of its argument sorts. Failure
; to find one means the presentation contains a dependency cycle.
(= (ready $closed (Group $_s $ctors))
   (foldl-atom $ctors True $ok (Ctor $_id $_t $args)
      (and $ok (foldl-atom $args True $seen $arg (and $seen (has $closed $arg))))))

(= (measure $pending $known $budget)
   (if (== $pending ()) $known
     (let* (($closed (map-atom $known $k (index-atom $k 1)))
            ($next (filter-atom $pending $g (ready $closed $g)))
            (False (== $next ()))
            ((Group $s $ctors) (car-atom $next))
            ((Size $n $w) (foldl-atom $ctors (Size 0 0) (Size $how $used) (Ctor $_ $_t $args)
               (let* (((Size $count $cost) (extent $known $args (- $budget $used)))
                      ($weight (+ $used $cost)) (True (<= $weight $budget)))
                 (Size (+ $how $count) $weight))))
            ($more (filter-atom $pending $g (not (== (index-atom $g 1) $s))))
            ($now (union-atom $known ((Ready $s $ctors $n $w)))))
       (measure $more $now (- $budget $w)))))

(= (tuples $columns)
   (if (== $columns ()) (())
      (let $tail (tuples (cdr-atom $columns))
        (foldl-atom (car-atom $columns) () $tuples $x
          (union-atom $tuples (map-atom $tail $rest (cons-atom $x $rest)))))))
(= (instances $domains (Ctor $id $_s $args))
   (let $columns (map-atom $args $sort (index-atom (keyed $domains $sort) 2))
     (if (has $columns ()) ()
       (map-atom (tuples $columns) $tuple (key $id $tuple)))))

(= (carrier $types $signature $budget)
   (let* (($pending (map-atom $types $s
              (Group $s (filter-atom $signature $c (== (index-atom $c 2) $s)))))
          ($order (measure $pending () $budget))
          ($domains (foldl-atom $order () $done (Ready $s $ctors $n $_cost)
             (let* (($keys (foldl-atom $ctors () $all $c (union-atom $all (instances $done $c))))
                    (True (== $n (size-atom $keys))))
               (cons-atom (Domain $s $keys) $done)))))
     (foldl-atom $types () $all $s
       (union-atom $all (map-atom (index-atom (keyed $domains $s) 2) $k ($k $s))))))

(= (literal-words $written)
   (foldl-atom (declared $written) True $ok $entry
     (case $entry
       ((((origin $_site $kind $_key) $words)
         (and $ok (and (== (name $kind) "term")
             (foldl-atom (declared $words) True $literal $word
               (case $word (((note:word $_text) $literal) ($_ False)))))))
        ($_ False)))))

(= (page-frame $budget (Presented $id (language $name $sorts $terms LNil $rules)
                  (gvalue $items $_exports $_origins LNil (Notation LNil LNil $words LNil))))
   (let* ((True (== $name $id))
          (True (literal-words $words))
          ($basis (map-atom (declared $items) $row (item-data $row)))
          ($types (declared $sorts))
          ($ops (declared $terms))
          ($rewrites (declared $rules))
          (True (== (size-atom $basis)
                   (+ (size-atom $types) (+ (size-atom $ops) (size-atom $rewrites)))))
          (True (== $types (items-of $basis SortName)))
          (True (== $ops (items-of $basis Constructor)))
          (True (== $rewrites (items-of $basis Rule)))
          (True (distinct $types))
          ($signature (map-atom $ops $x (constructor $types $x)))
          (True (distinct (map-atom $signature $c (index-atom $c 1))))
          ($points (carrier $types $signature $budget))
          ($steps (map-atom $rewrites $x (named-step $x)))
          (True (distinct (map-atom $steps $r (car-atom $r)))))
     (frame-model $name $types $points $steps $signature)))

; Reconstruct every allowed record from the declarations. An equation,
; guard, binding, executable query or extra operational option cannot
; grant an edge or enlarge the finite carrier.
(= (constructor-records (Ctor $id $sort $args))
   (let $cols (map-atom (range-atom 0 (size-atom $args)) $i
          (let $domain (index-atom $args $i)
             (quote (Record (congruence $id $i $domain)))))
      (cons-atom (quote (Record (result-sort $id $sort))) $cols)))

(= (edge-record (Link $id (Point $x $a $_u $_i $_s) (Point $y $b $_v $_j $_t)))
   (let* (($domain (if (== $a $b) $a (quote (sorts $a $b))))
          ($src (wire-term $x)) ($dst (wire-term $y)))
     (quote (Record (rewrite $id (at $domain $src ~> $dst))))))

(= (compiled-frame (Model $_name $_sorts $_points $links $signature) (Compiled $count 0 $program))
   (let* ((True (== $count (size-atom $links)))
          ($constructors (foldl-atom $signature () $records $c
                            (union-atom $records (constructor-records $c))))
          ($edges (map-atom $links $e (edge-record $e)))
          ($begin (quote ((Record (step one)) (Record (native-binder lam)))))
          ($end (quote ((Record (object-signature)))))
          ($records (union-atom $begin (union-atom $constructors (union-atom $edges $end))))
          ($expected (cons-atom Source $records)))
     (== (source:read metta $program) $expected)))

(= (read-page $select $entry $budget)
   (let* (((Typed String) (get-type $entry))
          (True (nat:integer? $budget))
          ($decls (App $select (quote (Presentation $entry))))
          ($frame (page-frame $budget $decls))
          ((Model $name $_s $_p $_e $_signature) $frame)
          (True (or (== $entry "") (== $name $entry)))
          (True (compiled-frame $frame (App $select (quote (Compile $entry))))))
     $frame))

(= (receiver-models $input)
   (case $input
     (((Frame $_name $_sorts $_points $_steps) (answers:values (reify (read-frame $input))))
      ((Page $source $entry Closed)
       (receiver-models (Page $source $entry Closed (Expand 256))))
      ((Page $source $entry Closed (Expand $budget))
       (case (book $source)
          (((Book $select) (answers:values (reify (read-page $select $entry $budget))))
           ($_ ()))))
      ($_ ()))))

(= (root) (Point "" "" "()" 0 0))
(= (formal $sort) (Point "" $sort "" 0 0))

; Formal points check formation in an uninhabited fiber. Their plans
; are discarded after checking and never supply a witness.
(= (term $g $env $arg)
   (case $arg
     (((var $x) (let (Bound $p) (foldl-atom $env Missing $prev ($key $value)
                    (if (== $x $key) (Bound $value) $prev)) $p))
      ($literal
       (let (Model $_ $_s $points $_links $signature) $g
         (if (== (get-metatype $literal) Expression)
            (let* ((($f $args) (decons-atom $literal))
                   ((Ctor $id $sort $fields) (keyed $signature (name $f)))
                   ($parts (map-atom $args $a (term $g $env $a)))
                   (True (== $fields (map-atom $parts $p (index-atom $p 2))))
                   ($keys (map-atom $parts $p (index-atom $p 1))))
              (if (has $keys "") (formal $sort) (keyed $points (key $id $keys))))
            (keyed $points (name $literal))))))))

(= (point-input $text)
   (let $literal (str:trim $text)
     (if (or (str:starts-with $literal "(") (str:starts-with $literal "\""))
       (parse $literal) $literal)))

(= (endpoints (Link $r $x $y) $back)
   (if $back (Link $r $y $x) (Link $r $x $y)))
(= (outgoing (Model $_ $_s $_p $steps $_signature) $here $back $rule)
   (let $directed (map-atom $steps $edge (endpoints $edge $back))
     (filter-atom $directed (Link $label $x $y)
       (and (== $x $here) (or (== $rule Any) (== $label $rule))))))

; A Plan stores the expected operator, current point and modal depth.
; Its children come entirely from the receiver. Local variables shadow
; earlier bindings. A value from a different domain cannot witness a test.
(= (domain $graph $here $env $depth $op $var $sort $count $body)
   (case $sort
     (((where $s $guard)
       (let (Bind $_x) $var
        (let $filtered (if (== $op "forall") (quote (or (not $guard) $body))
                                            (quote (and $guard $body)))
         (domain $graph $here $env $depth $op $var $s $count $filtered))))
      ($plain
       (let* (((Model $_ $sorts $points $_links $_signature) $graph)
              ($key (name $plain)) (True (has $sorts $key)) (True (nat:integer? $count))
              ($universal (or (== $op "forall") (== $op "everyOf")))
              ($values (filter-atom $points $p (== (index-atom $p 2) $key)))
              ; Check the body even for an empty sort. Its formal
              ; parameter contributes no element to the domain.
              ($checked (if (== $values ()) (cons-atom (formal $key) ()) $values))
              ($items (map-atom $checked $point
                 (let $scope (case $var
                    ((Unbound $env)
                     ((Bind $x) (let Symbol (get-metatype $x) (union-atom $env (($x $point)))))))
                   (expand $graph $body $point $scope $depth)))))
         (Plan $op $here $depth (Finite States $universal $count (if (== $values ()) () $items))))))))

(= (direction $op)
   (if (or (== $op "before") (== $op "alwaysBefore")) backward forward))
(= (modal $graph $here $env $depth $op $count $dir $label $body)
   (let* ((True (has ("box" "dia" "before" "alwaysBefore" "atLeast" "allButFewer") $op))
          (True (nat:integer? $count)) (True (not (== $here (root))))
          (True (has (forward backward) $dir))
          ($rule (case $label
                  ((any Any)
                   ((rule $r) (let* (((Model $_ $_s $_p $steps $_signature) $graph) ($s (name $r))
                                     (True (has (map-atom $steps $e (index-atom $e 1)) $s))) $s))
                   ($_ (fail)))))
          ($all (has ("box" "alwaysBefore" "allButFewer") $op))
          ($back (== $dir backward))
          ($links (outgoing $graph $here $back $rule))
          ($targets (unique-atom (map-atom $links $e (index-atom $e 3))))
          ($checked (if (== $targets ()) (cons-atom (formal "") ()) $targets))
          ($items (map-atom $checked $point (expand $graph $body $point $env (- $depth 1)))))
     (Plan $op $here $depth (Finite (Edges $back) $all $count (if (== $targets ()) () $items)))))

(= (constructor-query? $q)
   (if (== (get-metatype $q) Expression)
      (if (> (size-atom $q) 1) (has (built everyBuilt) (car-atom $q)) False)
      False))

; In a free signature each application has exactly one decomposition.
; A successful built requires all fields. Its dual everyBuilt requires
; at least one, or holds vacuously when the head is different.
(= (constructor-query $g $q $here $env $d)
   (let* (((Model $_ $_s $points $_links $signature) $g)
          (False (== $here (root)))
          ($op (car-atom $q)) ($dual (== $op everyBuilt))
          ((Ctor $id $_result $fields) (keyed $signature (name (index-atom $q 1))))
          ($predicates (cdr-atom (cdr-atom $q)))
          (True (== (size-atom $fields) (size-atom $predicates)))
          ($key (index-atom $here 1))
          ($same (== (head-name $key) $id)))
     (if (== $fields ())
       (object-test $g $here $d () (name $op) $id (not $dual))
       (let* (($parts (if $same (map-atom (cdr-atom $key) $a (keyed $points $a))
                                (map-atom $fields $sort (formal $sort))))
              ($items (map-atom (range-atom 0 (size-atom $fields)) $i
                       (expand $g (index-atom $predicates $i) (index-atom $parts $i) $env $d))))
         (Plan (name $op) $here $d
             (if $same (Finite Positions (not $dual) 1 $items) (Compare 0 0 $dual)))))))

(= (expand $g $q $here $env $d)
   (if (constructor-query? $q) (constructor-query $g $q $here $env $d)
       (expand-at $g $q $here $env $d)))
(= (expand-at $g $q $here $env $d)
   (let (Model $_ $sorts $_points $_links $_signature) $g
     (case $q
       ((top (Plan "top" $here $d (Compare 0 0 True)))
        (bot (Plan "bot" $here $d (Compare 0 0 False)))
        ((mu $x $body) (fixed $g $here $env $d False $x $body))
        ((nu $x $body) (fixed $g $here $env $d True $x $body))
        ((is $x) (object-test $g $here $d $env "is" $x True))
        ((isNot $x) (object-test $g $here $d $env "isNot" $x False))
        ((typed $s) (sort-test $sorts $here $d "typed" $s True))
        ((untyped $s) (sort-test $sorts $here $d "untyped" $s False))
        ((equal $x $y)
          (let* (((Point $a $s $_aw $i $_as) (term $g $env $x))
                 ((Point $b $t $_bw $j $_bs) (term $g $env $y))
                 (True (== $s $t)))
            (Plan "equal" $here $d (Compare $i $j True))))
        ((not $p) (Plan "not" $here $d (One False (expand $g $p $here $env $d))))
        ((at $x $p) (Plan "at" $here $d (One True (expand $g $p (term $g $env $x) $env $d))))
        ((and $p $r) (Plan "and" $here $d (Finite Positions True 1
                           ((expand $g $p $here $env $d) (expand $g $r $here $env $d)))))
        ((or $p $r) (Plan "or" $here $d (Finite Positions False 1
                           ((expand $g $p $here $env $d) (expand $g $r $here $env $d)))))
        ((implies $s $p $r) (expand $g (quote (everyOf $s (or (not $p) $r))) $here $env $d))
        ((inhabited $s $p) (expand $g (quote (someOf $s $p)) $here $env $d))
        ((everyOf $s $p) (domain $g $here $env $d "everyOf" Unbound $s 1 $p))
        ((someOf $s $p) (domain $g $here $env $d "someOf" Unbound $s 1 $p))
        ((forall $x $s $p) (domain $g $here $env $d "forall" (Bind $x) $s 1 $p))
        ((exists $x $s $p) (domain $g $here $env $d "exists" (Bind $x) $s 1 $p))
        ((countOf $k $x $s $p) (domain $g $here $env $d "countOf" (Bind $x) $s $k $p))
        ((atLeast $k $x $s $p)
          (if (has (forward backward) $x)
            (modal $g $here $env $d "atLeast" $k $x $s $p)
            (domain $g $here $env $d "countOf" (Bind $x) $s $k $p)))
        ((allButFewer $k $dir $label $p) (modal $g $here $env $d "allButFewer" $k $dir $label $p))
        (($op $k $a $p)
          (let True (has (atLeast allButFewer) $op)
            (if (has (forward backward) $a)
                (modal $g $here $env $d (name $op) $k $a any $p)
                (modal $g $here $env $d (name $op) $k forward $a $p))))
        (($op $a $p)
          (if (has (atLeast allButFewer) $op)
              (modal $g $here $env $d (name $op) $a forward any $p)
              (modal $g $here $env $d (name $op) 1 (direction (name $op)) $a $p)))
        (($op $p)
          (let True (has (dia box before alwaysBefore) $op)
            (modal $g $here $env $d (name $op) 1 (direction (name $op)) any $p)))
        ($x (let* ((Symbol (get-metatype $x)) (True (has $env ((Rec $x) ()))))
               (Plan (name $x) $here $d (VariableAt (index-atom $here 4)))))))))

(= (object-test $g $here $d $env $op $arg $same)
   (let* ((True (not (== $here (root)))) ($other (term $g $env $arg)))
      (Plan $op $here $d (Compare (index-atom $here 4) (index-atom $other 4) $same))))
(= (sort-test $sorts $here $d $op $s $same)
   (let True (not (== $here (root)))
      (Plan $op $here $d (Compare (index-atom $here 5) (position $sorts (name $s)) $same))))

; A binder owns the formula names in its body. Object variables
; introduced by quantifiers keep their separate lexical slots.
(= (positive $x $p $sign)
   (if (constructor-query? $p)
      (foldl-atom (cdr-atom (cdr-atom $p)) True $ok $part (and $ok (positive $x $part $sign)))
      (positive-in $x $p $sign)))
(= (positive-in $x $p $sign)
   (if (== $p $x) $sign
     (case $p
       (((not $a) (positive $x $a (not $sign)))
        ((and $a $b) (and (positive $x $a $sign) (positive $x $b $sign)))
        ((or $a $b) (and (positive $x $a $sign) (positive $x $b $sign)))
        ((implies $_s $a $b) (and (positive $x $a (not $sign)) (positive $x $b $sign)))
        (($op $_v (where $_s $guard) $b)
          (and (positive $x $guard (if (== $op forall) (not $sign) $sign)) (positive $x $b $sign)))
        (($_op $_k $_v (where $_s $guard) $b)
          (and (positive $x $guard $sign) (positive $x $b $sign)))
        (($op $a)
          (if (has (is isNot typed untyped) $op) True (positive $x $a $sign)))
        (($op $_ $b) (if (== $op equal) True (positive $x $b $sign)))
        (($_op $_a $_b $c) (positive $x $c $sign))
        (($_op $_a $_b $_c $d) (positive $x $d $sign))
        ($_ True)))))

(= (fixed $graph $here $env $depth $great $var $body)
   (let* (((Model $_ $_s $points $_e $_signature) $graph)
          (True (not (== $here (root))))
          (Symbol (get-metatype $var)) (False (has (top bot) $var))
          (True (positive $var $body True))
          ; Keep object bindings. A live recursive binder in the
          ; environment would require a nested fixed-point proof.
          (True (not (== $points ())))
          (True (foldl-atom $env True $ok ($key $_) (and $ok (== (get-metatype $key) Symbol))))
          ($scope (union-atom $env (((Rec $var) ()))))
          ($cases (map-atom $points $p (expand $graph $body $p $scope $depth))))
     (Plan (if $great "nu" "mu") $here $depth (Fixed $great $var $body $cases))))

(= (question $g (Expect $_query $subject $rounds $verdict) (Raw $q $focus))
   (let* (((Model $_ $_s $points $_l $_signature) $g)
          ((Contextual 0 $_closed) (scope:generalize ($q $focus $rounds $verdict)))
          (True (nat:integer? $rounds)) (True (has ("established" "refuted") $verdict))
          ($task (if (== $subject "")
                    (case $q
                       (((holds $term $p) (expand $g $p (term $g () $term) () $rounds))
                        ($_ (expand $g $q (root) () $rounds))))
                    (expand $g $q (term $g () $focus) () $rounds))))
     (Goal $task (== $verdict "established"))))

; A positive universal counts all positions. Its refutation needs
; one counterexample. In general, failure to find k successes out
; of n is certified by n-k+1 distinct failures.
(= (need $width $all $k $positive)
   (if (== $all $positive)
       (if (> $k $width) 0 (- (+ $width 1) $k))
       $k))

(= (family $items $positive)
   (if (== $items ()) (quote (fn i Void))
     (let* (($A (claim (car-atom $items) $positive))
            ($rest (family (cdr-atom $items) $positive)))
       (quote (Ref entry $A $rest)))))

(= (claim (Plan $_op $point $_depth $rule) $positive)
   (case $rule
     (((Fixed $great $_x $_body $entries)
       (fixed-type (index-atom $point 4) $entries $great $positive))
      ((EvidenceAt $want $descending $child $parent)
        (let True (== $want $positive)
          (if $descending (quote (Below $child $parent)) (quote (Marked $child)))))
      ((Compare $i $j $same)
       (if (== $positive $same) (quote (Id Nat $i $j)) (quote (Pi p (Id Nat $i $j) Void))))
      ((One $keep $item) (claim $item (== $positive $keep)))
      ((Finite $_ $all $k $items)
       (let* (($n (size-atom $items)) ($hits (need $n $all $k $positive))
              ($test (family $items $positive)))
         (quote (Picks $test 0 $n $hits)))))))

(= (compare-proof $i $j)
   (case (type:normal (Ref nat:compare-nat $i $j))
     (((Normal $_ (Found $_t $proof)) $proof)
      ((Normal $_ (Excluded $_t $proof)) $proof)
      ($_ (fail)))))

; Proposals use only the branch positions supplied in the proof.
; Advancing over a position with no evidence cannot pay for a hit.
(= (pack $test $candidates $i $n $k)
   (if (== $k 0) (quote (enough $test $i $n))
     (let* ((True (<= $k $n)) ($next (+ $i 1)) ($rest (- $n 1)))
       (case (filter-atom $candidates $r (== (car-atom $r) $i))
         ((()
           (let $tail (pack $test $candidates $next $rest $k)
             (quote (skipHere $test $i $rest $k $tail))))
          ((($_ $p))
           (let* (($fewer (- $k 1)) ($tail (pack $test $candidates $next $rest $fewer)))
             (quote (useHere $test $i $rest $fewer $p $tail)))))))))

(= (proposal (Compare $x $y $_same) $_value ()) (compare-proof $x $y))
(= (proposal (One $keep $_target) $value ((Child $_pos $other $p $_seen)))
   (let True (== $other (== $keep $value)) $p))
; The serial checker can close a box on top, a diamond on bottom,
; or a request for two distinct copies of a single value without
; listing any steps. Supply the corresponding local equality proofs.
(= (direct $mode $all $k $items $children)
   (if (or (not (== $children ())) (== $items ())) $children
     (let* (($op (index-atom (car-atom $items) 1))
            ($unit (if $all (== $op "top") (== $op "bot")))
            ($single (if $all (== $op "isNot") (has ("is" "built") $op)))
            ($modal (case $mode (((Edges $_) True) ($_ False)))))
       (if (and $modal (or $unit (and (> $k 1) $single)))
         (map-atom (range-atom 0 (size-atom $items)) $i
           (let (Plan $_ $_p $_d (Compare $x $y $same)) (index-atom $items $i)
             (Child $i (== (== $x $y) $same) (compare-proof $x $y) ())))
         $children))))

(= (proposal (Finite $mode $all $k $items) $value $children)
   (let* (($n (size-atom $items)) ($hits (need $n $all $k $value))
          ($test (family $items $value))
          ($evidence (direct $mode $all $k $items $children))
          ($agree (filter-atom $evidence $c (== (index-atom $c 2) $value)))
          ($reasons (map-atom $agree (Child $i $_v $p $_seen) (quote ($i $p)))))
     (pack $test $reasons 0 $n $hits)))

; The goal is a dependent pair. Its first component assigns a
; natural number to each point. The second proves root membership
; and the local obligation at every marked point of the frame.
(= (mark-at (Variable $slots) $i)
   (let $f (car-atom $slots) (quote (App $f $i))))
(= (mark-at (Numbers $numbers) $i) (index-atom $numbers $i))

(= (annotate (Plan $op $p $d $rule) $marks $above $descending $bit)
   (let $new (case $rule
      (((VariableAt $index)
        (EvidenceAt $bit $descending (mark-at $marks $index) $above))
       ((One $keep $item) (One $keep (annotate $item $marks $above $descending $bit)))
       ((Finite $mode $all $k $items)
         (Finite $mode $all $k
            (map-atom $items $item (annotate $item $marks $above $descending $bit))))
       ($_ $rule)))
     (Plan $op $p $d $new)))

(= (obligations $entries $marks $descending $bit)
   (if (== $entries ()) Unit
     (let* (($item (car-atom $entries))
            ($ordinal (index-atom (index-atom $item 2) 4))
            ($rank (mark-at $marks $ordinal))
            ($test (claim (annotate $item $marks $rank $descending $bit) $bit))
            ($rest (obligations (cdr-atom $entries) $marks $descending $bit)))
       (quote (Sigma step (Ref required $rank $test) $rest)))))

(= (fixed-type $start $entries $great $bit)
   (let* (($slots (tel:fresh 1))
          ($marks (Variable $slots))
          ($first (mark-at $marks $start))
          ($tests (obligations $entries $marks (not (== $great $bit)) $bit))
          ($predicate (tel:bind $slots 0 (quote (Sigma begin (Marked $first) $tests)))))
     (quote (Sigma rho (Pi i Nat Nat)
        (App (Ann (Pi rs (Pi i Nat Nat) (Sort 0)) $predicate) rho)))))

(= (mark-map $numbers)
   (if (== $numbers ()) (quote (fn i zero))
     (let* (($n (car-atom $numbers)) ($rest (mark-map (cdr-atom $numbers))))
       (quote (Ref atMark $n $rest)))))

; Construct a proof of the required polarity. An absent recursive
; hypothesis cannot be used, even as the last member of a cycle.
(= (support (Plan $_op $_point $_depth $rule) $bit)
   (case $rule
      (((Compare $i $j $same)
         (if (== (== $i $j) (== $same $bit)) (Some (compare-proof $i $j)) None))
       ((EvidenceAt $want $descending $child $parent)
         (if (and (== $want $bit) (> $child 0))
            (let $prior (- $child 1)
              (if $descending
                 (if (< $child $parent)
                    (let $gap (- (- $parent $child) 1) (quote (Some (lower $prior $gap))))
                    None)
                 (quote (Some (marked $prior)))))
            None))
       ((One $keep $item) (support $item (== $bit $keep)))
       ((Finite $_ $all $k $items)
         (let* (($n (size-atom $items)) ($hits (need $n $all $k $bit))
                ($valid (foldl-atom (range-atom 0 $n) () $acc $i
                  (case (support (index-atom $items $i) $bit)
                    (((Some $term) (cons-atom (quote ($i $term)) $acc)) (None $acc))))))
           (if (>= (size-atom $valid) $hits)
              (Some (pack (family $items $bit) $valid 0 $n $hits))
              None))))))

(= (marked-rows $entries $marks $descending $bit)
   (if (== $entries ()) ()
     (let* (($item (car-atom $entries))
            ($rank (mark-at $marks (index-atom (index-atom $item 2) 4)))
            ($term (if (== $rank 0) ()
               (let (Some $reason) (support (annotate $item $marks $rank $descending $bit) $bit)
                 $reason)))
            ($tail (marked-rows (cdr-atom $entries) $marks $descending $bit)))
       (quote (Pair $term $tail)))))

(= (rank-proof (Plan $_op $point $_d (Fixed $great $_x $_body $entries)) $bit $numbers)
   (let* ((True (== (size-atom $entries) (size-atom $numbers)))
          ($root (index-atom $numbers (index-atom $point 4)))
          (True (> $root 0))
          ($n (- $root 1))
          ($rank (mark-map $numbers))
          ($fields (marked-rows $entries (Numbers $numbers) (not (== $great $bit)) $bit)))
     (quote (Pair $rank (Pair (marked $n) $fields)))))

; Every submitted term and edge has a unique receiver-side reading.
; A proof string is compared as data and is never executed.
(= (fields (JsonObject $pairs) $names)
   (let $keys (map-atom $pairs (JsonPair $key $_value) $key)
      (and (distinct $keys)
        (and (== (size-atom $keys) (size-atom $names))
             (foldl-atom $names True $ok $name (and $ok (has $keys $name)))))))
(= (array $doc $key) (let (JsonArray $xs) (json:get $doc $key) $xs))
(= (point-at $points $wire)
   (let ($one) (filter-atom $points $p (== (index-atom $p 3) $wire)) $one))
(= (proof-term $points (JsonArray ($sort $wire)))
   (let* (($one (point-at (cons-atom (root) $points) $wire))
          (True (== (index-atom $one 2) $sort))) $one))

(= (proof-edge (Link $label (Point $_x $s $src $_i $_u) (Point $_y $t $dst $_j $_v)))
   (let* (($name (json:stringify $label))
          ($left (json:stringify $s)) ($right (json:stringify $t))
          ($kind (if (== $s $t) $left (format-args "(sorts {} {})" ($left $right))))
          ($edge (format-args "(edge (prove {} {} ~> {} (witness (rewrite {} (at) {}))))"
                              ($kind $src $dst $name $dst))))
     ($dst $edge)))

(= (observation $g $record)
   (let* ((True (fields $record ("term" "direction" "complete" "status" "edges" "targets")))
          (("(derivations" "complete" "(work" $last) (str:split " " (json:get $record "status")))
          (($spent "" "") (str:split ")" $last))
          (True (and (text? $spent) (str:is-all-in digit $spent)))
          ((Model $_ $_s $points $_links $_signature) $g)
          ($here (point-at $points (json:get $record "term")))
          (True (json:get $record "complete"))
          ($dir (json:get $record "direction"))
          (True (has ("backward" "forward") $dir))
          ($back (== $dir "backward"))
          ($expected (map-atom (outgoing $g $here $back Any) $e (proof-edge $e)))
          ($targets (array $record "targets")) ($edges (array $record "edges"))
          ($n (size-atom $targets)) (True (== $n (size-atom $edges)))
          (True (== $n (size-atom $expected)))
          ($actual (map-atom (range-atom 0 $n) $i ((index-atom $targets $i) (index-atom $edges $i))))
          (True (distinct $actual))
          (True (foldl-atom $actual True $ok $pair (and $ok (has $expected $pair)))))
     (Listing $here $back)))

(= (lookup $ids $i)
   (let* ((True (nat:integer? $i)) (True (> $i 0)) (True (<= $i (size-atom $ids))))
     (index-atom $ids (- $i 1))))
(= (proof-row $ops $terms $i (JsonArray $data))
   (let* ((True (>= (size-atom $data) 4))
          (True (foldl-atom $data True $ok $x (and $ok (nat:integer? $x))))
          ($op (index-atom $data 0)) ($point (index-atom $data 1))
          ($depth (index-atom $data 2)) ($status (index-atom $data 3))
          (True (has (0 2) $status))
          ($refs (cdr-atom (cdr-atom (cdr-atom (cdr-atom $data)))))
          (True (foldl-atom $refs True $ok $ref (and $ok (< $ref $i)))))
     (Node $op $point (lookup $ops $op) (lookup $terms $point) $depth (== $status 2) $refs)))

; The native fixed point may have a compressed proof. Recognize its
; root rule separately from the semantic obligations in fixed-type.
(= (progress-mode $great $x $part)
   (let* (($next (if $great (quote (dia $x)) (quote (box $x))))
          ($blocked (if $great (quote (box bot)) (quote (dia top))))
          ($join (if $great or and)))
     (if (== $part $next) (Advance False)
       (if (or (== $part (quote ($join $blocked $next))) (== $part (quote ($join $next $blocked))))
         (Advance True) Other))))

(= (independent $x $p) (and (positive $x $p True) (positive $x $p False)))
(= (scan-rule $great $x $advance $test)
   (if (independent $x $test)
     (if (== $advance (if $great (quote (box $x)) (quote (dia $x))))
        (Scan True False (Test $test))
        (case (progress-mode $great $x $advance)
          (((Advance $required) (Scan False $required (Test $test))) ($_ Other))))
     Other))
(= (shape $great $x $body)
   (case (progress-mode $great $x $body)
      (((Advance $required) (Scan False $required NoTest))
       ($_ (case $body
         ((($op $a $b)
            (if (== $op (if $great and or))
              (case (scan-rule $great $x $a $b)
                ((Other (scan-rule $great $x $b $a)) ($rule $rule)))
              Other))
          ($_ Other)))))))

(= (field? $obj $key) (not (== (json:get-first $obj $key) JsonMissingV1)))
(= (packet-fields $packet $fixed)
   (let* (($required ("theory" "proof" "input" "sort" "rounds" "answer" "visits" "observations"))
          ($extra (if $fixed ("path" "progress" "terminal_head" "serial_sort"
                             "reactive_embedding" "absent_constructor") ("terminal_head")))
          ($added (filter-atom $extra $key (field? $packet $key))))
     (fields $packet (union-atom $required $added))))

(= (numbers $doc $key)
   (let* (($items (array $doc $key))
          (True (foldl-atom $items True $ok $x (and $ok (nat:integer? $x)))))
      $items))

; observation has already checked every labelled edge and the entire
; frontier against the frame. Only its permutation is needed here.
(= (listed $g $packet $here)
   (let* ((($record) (filter-atom (array $packet "observations") $r
             (and (== (json:get $r "term") (index-atom $here 3))
                  (== (json:get $r "direction") "forward"))))
          ($links (outgoing $g $here False Any)))
     (map-atom (array $record "edges") $edge
        (let ($one) (filter-atom $links $e (== (index-atom (proof-edge $e) 1) $edge)) $one))))

(= (test-row $job $point $depth $refs)
   (let (Job $g $_packet $graph $_seek $test $great) $job
     (case $test
       ((NoTest (Tested False $refs ()))
        ((Test $formula)
           (let* ((($id $rest) (decons-atom $refs))
                  ($plan (expand $g $formula $point () $depth))
                  ((Proved $bit $_p $seen) (visit $graph $id $plan (0))))
             (Tested (not (== $bit $great)) $rest $seen)))))))

; Each point enters the queue once, at its greatest remaining depth.
; A zero-depth boundary with an actual outgoing edge stays open.
(= (scan $job $queue $i $refs $records $seen)
   (if (== $i (size-atom $queue))
     (let () $refs (Scanned $records $seen))
     (let* (((Job $g $packet $_graph $seek $_test $_great) $job)
            ((Pending $p $d) (index-atom $queue $i))
            ((Tested $stop $left $used) (test-row $job $p $d $refs))
            ($visits (union-atom $seen $used))
            ($closed (or $stop (or (> $d 0) (== (outgoing $g $p False Any) ()))))
            ($read (and (not $stop) (> $d 0)))
            ($links (if $read (listed $g $packet $p) ()))
            ($update (union-atom $records ((At $p $d $stop $closed $read $links)))))
       (if (and $seek $stop)
         (let () $left (Scanned $update $visits))
         (let $next (foldl-atom $links $queue $todo (Link $_label $_from $q)
               (if (has (map-atom $todo $r (index-atom $r 1)) $q)
                 $todo (union-atom $todo ((Pending $q (- $d 1))))))
           (scan $job $next (+ $i 1) $left $update $visits))))))

(= (account-scan (Graph $rows $listings) $records $seen)
   (let* (($scanned (map-atom (filter-atom $records $r (index-atom $r 5))
                     $entry (Listing (index-atom $entry 1) False)))
          ($other (filter-atom $listings $x (not (has $scanned $x)))))
     (account (Graph $rows $other) $seen)))

(= (at-point $records $p)
   (let ($entry) (filter-atom $records $r (== (index-atom $r 1) $p)) $entry))
; A test inside the fixed point may itself have inspected a terminal
; point at zero depth. The actual frame, never the printed name, decides
; whether the outgoing relation is empty there.
(= (terminal $world $packet $records (Graph $rows $_listings))
   (let $head (foldl-atom $records Missing $prev (At $p $d $stop $closed $_read $_links)
                 (if (and (and (== $d 0) $closed) (not $stop)) (head-name (index-atom $p 1)) $prev))
     (if (field? $packet "terminal_head")
       (let* (($name (json:get $packet "terminal_head"))
              (True (text? $name))
              ((Model $_n $_s $_p $links $_signature) $world)
              (True (foldl-atom $links True $ok (Link $_label $src $_dst)
                 (and $ok (not (== (head-name (index-atom $src 1)) $name))))))
         (or (== $head $name)
            (foldl-atom $rows False $ok (Node $_f $_t $op $p $d $_bit $_refs)
              (or $ok (and (== $d 0) (and (== (head-name (index-atom $p 1)) $name)
                       (has ("box" "dia" "atLeast" "allButFewer") $op)))))))
       (== $head Missing))))

; A path refers to actual edge positions, including repeated endpoints
; with different labels. A lasso closes at the earlier occurrence of
; the same point. A finite counterexample must end at a real dead end.
(= (last-item $xs) (index-atom $xs (- (size-atom $xs) 1)))
(= (walk-one $records $trail $entry $index)
   (let* ((True (distinct $trail))
          (True (fields $entry ("edge" "rule" "to")))
          (True (== $index (json:get $entry "edge")))
          ($here (last-item $trail))
          ((At $_p $_d False True True $edges) (at-point $records $here))
          (True (< $index (size-atom $edges)))
          ((Link $rule $_src $target) (index-atom $edges $index))
          (True (== (json:get $entry "rule") $rule))
          (True (== (json:get $entry "to") (index-atom $target 3))))
     (union-atom $trail (cons-atom $target ()))))

(= (path-marks $points $path $walk $records $positive $seek $move)
   (let* (($head (car-atom $records))
          ($root (index-atom $head 1))
          ($loop (field? $path "loop_to"))
          ($base ("kind" "length" "shortest" "start" "steps"))
          (True (fields $path (if $loop (cons-atom "loop_to" $base) $base)))
          (True (== (json:get $path "kind") (if $positive "witness" "counterexample")))
          (True (== (json:get $path "start") (index-atom $root 3)))
          (True (== (json:get $path "shortest") $seek))
          ($steps (array $path "steps"))
          ($n (size-atom $walk))
          (True (== $n (size-atom $steps))) (True (== $n (json:get $path "length")))
          ($trail (foldl-atom (range-atom 0 $n) (cons-atom $root ()) $xs $i
                    (walk-one $records $xs (index-atom $steps $i) (index-atom $walk $i))))
          ($end (last-item $trail))
          ($final (at-point $records $end))
          ((At $_p $depth $stop $closed $_read $edges) $final)
          (True (== $stop $seek)))
      (if $seek
        (let* ((False $loop) (True (== $final (last-item $records)))
               (True (== $n (- (index-atom $head 2) $depth))))
           (map-atom $points $p (if (has $trail $p) (- (+ $n 1) (position $trail $p)) 0)))
        (let True (if $loop
                     (let $where (json:get $path "loop_to")
                       (if (nat:integer? $where)
                         (if (< $where $n) (== $end (index-atom $trail $where)) False) False))
                     (and (and $move $closed) (and (== $edges ()) (distinct $trail))))
           (members $points $trail)))))

(= (members $points $inside)
   (map-atom $points $p (if (has $inside $p) 1 0)))

; Equivalent nonminimal ranks are welcome. Compress their order to
; small positive marks only after matching the two submitted tables.
(= (ordinal $order $n) (+ 1 (size-atom (filter-atom $order $k (< $k $n)))))

(= (rank-marks $points $summary $ranks $records $move)
   (let* ((True (fields $summary ("require_move" "bound" "ranks")))
          (True (== (json:get $summary "require_move") $move))
          ($table (array $summary "ranks"))
          ($n (size-atom $records))
          (True (== $n (size-atom $ranks))) (True (== $n (size-atom $table)))
          (True (== (car-atom $ranks) (json:get $summary "bound")))
          ($vertices (map-atom $records $r (index-atom $r 1)))
          (True (foldl-atom (range-atom 0 $n) True $ok $i
            (let* (((At $p $_d $stop True $_read $links) (index-atom $records $i))
                   ($r (index-atom $ranks $i)) ($entry (index-atom $table $i))
                   (True (fields $entry ("term" "rank")))
                   (True (== (json:get $entry "term") (index-atom $p 3)))
                   (True (== (json:get $entry "rank") $r)))
              (and $ok (or $stop (and (or (not $move) (not (== $links ())))
                (foldl-atom $links True $lower (Link $_label $_from $q)
                   (and $lower (< (index-atom $ranks (position $vertices $q)) $r)))))))))
          ($order (unique-atom $ranks)))
     (map-atom $points $p
       (if (has $vertices $p)
         (ordinal $order (index-atom $ranks (position $vertices $p)))
         0))))

(= (closed-marks $points $records)
   (let True (foldl-atom $records True $ok (At $_p $_d $stop $closed $_read $_links)
                 (and $ok (and (not $stop) $closed)))
      (members $points (map-atom $records $r (index-atom $r 1)))))

(= (read-scan $world $packet $graph $plan $positive $method $refs $start $tags $walk $ranks)
   (let* (((Model $_name $_sorts $points $_edges $_signature) $world)
          ((Plan $_op $point $depth (Fixed $great $_x $_body $_entries)) $plan)
          ((Scan $seek $move $test) $method)
          ($job (Job $world $packet $graph $seek $test $great))
          ((Scanned $records $seen) (scan $job ((Pending $point $depth)) 0 $refs () $start))
          (True (terminal $world $packet $records $graph))
          (True (account-scan $graph $records $seen))
          (True (== (size-atom $seen) (json:get $packet "visits")))
          ($descending (not (== $great $positive))))
      (if (== $seek $descending)
        (let* ((("path") $tags) (() $ranks))
           (path-marks $points (json:get $packet "path") $walk $records $positive $seek $move))
        (let () $walk
           (if $seek
              (let* ((() $tags) (() $ranks)) (closed-marks $points $records))
              (let ("progress") $tags
                  (rank-marks $points (json:get $packet "progress") $ranks $records $move)))))))

; An uncompressed proof unrolls a positive binder. Its recurrence
; row may close only at a point on the current stack, in the polarity
; of the binder. Other calls must supply a new body proof at that point.
(= (unfold-child $job $index $ref $item $path $offset $stack)
   (let (Read $bit $used) (unfold $job $ref $item $path $offset $stack)
      (Branch $index $bit $used)))

(= (unfold-many $job $mode $point $all $k $items $path $offset $stack $bit $refs)
   (let* (((Trace $graph $_cases $_great $_depth $_anchor) $job)
          ($sites (premise-sites $graph $point $mode $items $refs $path))
          ($results (map-atom $sites (Site $pos $ref $item $where)
                      (unfold-child $job $pos $ref $item $where $offset $stack)))
          ($readings (direct $mode $all $k $items $results))
          ($hits (filter-atom $readings $r (== (index-atom $r 2) $bit)))
          (True (>= (size-atom $hits) (need (size-atom $items) $all $k $bit))))
     (foldl-atom $results () $acc (Branch $_i $_v $seen) (union-atom $acc $seen))))

(= (unfold $job $id $item $path $offset $stack)
   (let* (((Trace (Graph $rows $_listings) $cases $great $initial $anchor) $job)
          ((Plan $operator $point $depth $rule) $item)
          ((Node $tag $_subject $op $here $d $bit $refs) (index-atom $rows $id))
          (True (== ($operator $point (- $depth $offset)) ($op $here $d)))
          ($source (case $rule
                    (((Finite (Edges $back) $_a $_b $_items) (Listing $here $back))
                     ((VariableAt $_) Call)
                     ($_ None))))
          ($used (case $rule
            (((Compare $x $y $same)
              (let* ((() $refs) (True (== $bit (== $same (== $x $y))))) ()))
             ((One $keep $sub)
              (let* ((($child) $refs)
                     ((Read $v $seen) (unfold $job $child $sub (cons-atom 0 $path) $offset $stack))
                     (True (== $bit (== $v $keep)))) $seen))
             ((Finite $mode $all $k $items)
              (unfold-many $job $mode $point $all $k $items $path $offset $stack $bit $refs))
             ((VariableAt $i)
              (if (has $stack $point)
                (let* ((() $refs) (True (== $bit $great))) ())
                (let* ((($child) $refs)
                       ((Read $v $seen)
                        (unfold $job $child (index-atom $cases $i) $anchor (- $initial $d)
                                (cons-atom $point $stack)))
                       (True (== $v $bit))) $seen)))))))
     (Read $bit (cons-atom (Use $id $path $tag $source) $used))))

; The earliest body proof for a point only cites smaller row
; numbers. These numbers suggest marks. The dependent checker
; independently tests whether every marked point really works.
(= (proof-marks $points $rows $seen $root $positive)
   (map-atom $points $p
     (foldl-atom $seen 0 $best (Use $id $_path $_tag $source)
       (let (Node $_f $_t $_op $q $_d $value $refs) (index-atom $rows $id)
         (if (and (or (== $id $root) (== $source Call))
                  (and (not (== $refs ())) (and (== $value $positive) (== $p $q))))
            (if (or (== $best 0) (< $id $best)) (+ $id 1) $best)
            $best)))))

(= (unroll $graph $id $plan $positive $refs $start $path)
   (let* (((Plan $_op $point $depth (Fixed $great $_x $_body $cases)) $plan)
          ((Graph $rows $_listings) $graph)
          (($child) $refs)
          ($body (index-atom $cases (index-atom $point 4)))
          ($anchor (cons-atom 0 $path))
          ($job (Trace $graph $cases $great $depth $anchor))
          ((Read $bit $visited) (unfold $job $child $body $anchor 0 (cons-atom $point ())))
          (True (== $positive $bit))
          ($seen (union-atom $start $visited))
          ($points (map-atom $cases $case (index-atom $case 2)))
          ($marks (proof-marks $points $rows $seen $id $positive))
          ($order (unique-atom (filter-atom $marks $n (> $n 0))))
          ($numbers (map-atom $marks $n (if (== $n 0) 0 (if (== $positive $great) 1 (ordinal $order $n))))))
      (Unrolled $numbers $seen)))

(= (read-unfolding $packet $graph $plan $positive $refs $start)
   (let* (((Graph $rows $_listings) $graph)
          ($root (- (size-atom $rows) 1))
          ((Unrolled $numbers $seen) (unroll $graph $root $plan $positive $refs $start ()))
          (True (== (size-atom $seen) (json:get $packet "visits")))
          (True (account $graph $seen)))
      $numbers))

(= (avoids $id $key)
   (if (text? $key) (not (== $id $key))
      (foldl-atom (cdr-atom $key) (not (== $id (car-atom $key))) $ok $child
          (and $ok (avoids $id $child)))))

; A producer may give a structural invariant in place of a traversal.
; In a free acyclic signature a same-sort embedding can only be a loop.
(= (read-invariant $world $packet $graph $plan $positive $tags)
   (let* (((Model $_name $_s $points $links $_signature) $world)
          ((Plan $_op $point $_depth (Fixed $great $x $body $_cases)) $plan)
          ((Graph (($_node $_f $_t $_op2 $_p $_d $_b ())) $listings) $graph)
          (1 (json:get $packet "visits"))
          (True (== $great $positive))
          (False (field? $packet "terminal_head"))
          ($step (if $great (quote (dia $x)) (quote (box $x))))
          ($other (if $great (quote (box $x)) (quote (dia $x)))))
     (case $tags
       ((("serial_sort")
         (let* ((() $listings)
                ($s (json:get $packet "serial_sort"))
                (True (== $s (index-atom $point 2)))
                ($serial (if $great (quote (and (dia top) $other)) (quote (or (box bot) $other))))
                (True (or (== $body $step) (== $body $serial)))
                ($group (filter-atom $points $p (== (index-atom $p 2) $s)))
                (True (foldl-atom $group True $ok $p
                  (let $next (outgoing $world $p False Any)
                    (and $ok (and (not (== $next ()))
                       (foldl-atom $next True $inside (Link $_edge $_from $q) (and $inside (has $group $q)))))))))
           (members $points $group)))
        (("reactive_embedding")
         (let* ((True (== $body $step))
                (True (== $listings ((Listing $point False))))
                (True (== (json:get $packet "reactive_embedding") (index-atom $point 3)))
                (True (foldl-atom $links False $loop (Link $_label $a $b)
                    (or $loop (and (== $a $point) (== $b $point))))))
           (members $points (cons-atom $point ()))))
        (("absent_constructor")
         (let* ((() $listings)
                (($join ($op $target) $jump) $body)
                (True (== $join (if $great and or)))
                (True (== $op (if $great isNot is))) (True (== $jump $other))
                ($id (json:get $packet "absent_constructor"))
                (True (== $id (head-name (index-atom (term $world () $target) 1))))
                (True (avoids $id (index-atom $point 1)))
                (True (foldl-atom $links True $ok (Link $_r $_a $b) (and $ok (avoids $id (index-atom $b 1))))))
           (members $points (filter-atom $points $p (avoids $id (index-atom $p 1))))))
        ($_ (fail))))))

(= (fixed-proof $world $packet $graph $plan $positive $last)
   (let* (((Plan $op $point $depth (Fixed $great $x $body $_cases)) $plan)
          ((Graph $rows $_listings) $graph)
          ((Node 1 1 $label $p $d $value $refs) (index-atom $rows $last))
          (True (== ($op $point $depth $positive) ($label $p $d $value)))
          ($proof (json:get $packet "proof"))
          ($ranks (numbers $proof "ranks")) ($walk (numbers $proof "walk"))
          ($tags (filter-atom ("path" "progress" "absent_constructor" "reactive_embedding" "serial_sort")
                              $key (field? $packet $key)))
          ($start ((Use $last () 1 None)))
          ($marks (case (shape $great $x $body)
             ((Other
                (let* ((() $walk) (() $ranks) (() $tags) (True (terminal $world $packet () $graph)))
                  (read-unfolding $packet $graph $plan $positive $refs $start)))
              ($method
                (if (or (== $tags ()) (has ("path" "progress") (car-atom $tags)))
                   (read-scan $world $packet $graph $plan $positive $method $refs $start $tags $walk $ranks)
                   (let* ((() $walk) (() $ranks))
                      (read-invariant $world $packet $graph $plan $positive $tags)))))))
          ($term (rank-proof $plan $positive $marks))
          ($target (claim $plan $positive))
          ((Checked $_) (type:check $term $target)))
     (Evidence $term)))

(= (read-graph $g $request $packet $fixed)
   (let* (((Model $name $_s $points $_steps $_signature) $g)
          ((Expect $query $subject $rounds $verdict) $request)
          ; A record carrying assumptions or equations needs a different
          ; interpretation. This frame is closed and uses literal identity.
          (True (packet-fields $packet $fixed))
          (True (== $name (json:get $packet "theory")))
          (True (== $verdict (json:get $packet "answer")))
          (True (== $rounds (json:get $packet "rounds")))
          ($input (json:get $packet "input"))
          (True (fields $input ("formula" "subject")))
          (True (== $subject (json:get $input "subject")))
          (True (== $query (json:get $input "formula")))
          ($proof (json:get $packet "proof"))
          (True (fields $proof ("format" "work" "height" "walk" "ranks" "nodes" "operators" "terms")))
          ($work (json:get $proof "work")) (True (nat:integer? $work)) (True (> $work 0))
          ("oslf-proof/1" (json:get $proof "format"))
          (0 (json:get $proof "height"))
          (True (or $fixed (and (== (numbers $proof "walk") ()) (== (numbers $proof "ranks") ()))))
          ($ops (array $proof "operators"))
          ($terms (map-atom (array $proof "terms") $t (proof-term $points $t)))
          (True (distinct $terms))
          ($data (array $proof "nodes"))
          ($n (size-atom $data)) (True (> $n 0))
          ($rows (map-atom (range-atom 0 $n) $i (proof-row $ops $terms $i (index-atom $data $i))))
          (True (== (size-atom (unique-atom (map-atom $rows $r (index-atom $r 1)))) (size-atom $ops)))
          (True (== (size-atom (unique-atom (map-atom $rows $r (index-atom $r 2)))) (size-atom $terms)))
          ($listings (map-atom (array $packet "observations") $r (observation $g $r)))
          (True (distinct $listings))
          ($graph (Graph $rows $listings))
          (True (or $fixed (terminal $g $packet () $graph))))
      $graph))

; Connect each premise to the actual position it proves. Reused rows
; are checked again at every occurrence, including the local bindings.
(= (location $mode $rows $ref $index $items)
   (if (== $mode Positions) $index
      (let $point (index-atom (index-atom $rows $ref) 4)
         (position (map-atom $items $item (index-atom $item 2)) $point))))

(= (child $graph $ref $pos $plan $path)
   (let (Proved $bit $term $seen) (visit $graph $ref $plan $path)
      (Child $pos $bit $term $seen)))

(= (premises $graph $here (Compare $_x $_y $_b) () $_path) ())
(= (premises $graph $here (One $_b $item) ($ref) $path)
   (cons-atom (child $graph $ref 0 $item (cons-atom 0 $path)) ()))
(= (premises $graph $here (Finite $mode $_all $_k $items) $refs $path)
   (let $sites (premise-sites $graph $here $mode $items $refs $path)
     (map-atom $sites (Site $pos $ref $item $where) (child $graph $ref $pos $item $where))))

(= (premise-sites (Graph $rows $listings) $here $mode $items $refs $path)
   (let* ((True (<= (size-atom $refs) (size-atom $items)))
          (True (case $mode
                     (((Edges $back) (or (== $refs ()) (has $listings (Listing $here $back))))
                      ($_ True))))
          ($sites (map-atom (range-atom 0 (size-atom $refs)) $i
            (let* (($ref (index-atom $refs $i))
                   ($pos (location $mode $rows $ref $i $items))
                   ($branch (if (== $mode Positions) $pos 0)))
              (Site $pos $ref (index-atom $items $pos) (cons-atom $branch $path)))))
          (True (distinct (map-atom $sites $site (index-atom $site 1)))))
     $sites))

; A binder under another connective uses the ordinary unfolded
; proof graph. Retain the outer lexical path on recursive calls.
(= (local-evidence $graph $id $plan $path $refs $tag $value)
   (let (Plan $_op $here $_d $rule) $plan
     (case $rule
       (((Fixed $_great $_var $_body $_entries)
         (let (Unrolled $marks $seen) (unroll $graph $id $plan $value $refs ((Use $id $path $tag None)) $path)
           (Local (rank-proof $plan $value $marks) $seen)))
        ($_ (let* (($children (premises $graph $here $rule $refs $path))
                   ($proof (proposal $rule $value $children))
                   ($entry (case $rule
                             (((Finite (Edges $back) $_a $_b $_items) (Listing $here $back))
                              ($_ None))))
                   ($used (foldl-atom $children ((Use $id $path $tag $entry)) $xs (Child $_n $_v $_p $ys)
                            (union-atom $xs $ys))))
              (Local $proof $used)))))))

(= (visit $graph $id $plan $path)
   (let* (((Graph $rows $_observations) $graph)
          ((Plan $operator $point $depth $_rule) $plan)
          ((Node $tag $_subject $op $here $d $value $refs) (index-atom $rows $id))
          (True (== ($operator $point $depth) ($op $here $d)))
          ((Local $proof $used) (local-evidence $graph $id $plan $path $refs $tag $value))
          ($goal (claim $plan $value))
          ((Checked $_) (type:check $proof $goal)))
     (Proved $value $proof $used)))

; One lexical occurrence has one operator number throughout the proof.
; A row can have several incoming references, but none may be orphaned.
(= (account (Graph $rows $listings) $seen)
   (let* (($entries (unique-atom (map-atom $seen (Use $_id $p $tag $_e) ($p $tag))))
          ($count (size-atom $entries))
          ($uses (map-atom $seen $u (index-atom $u 4))))
     (and (== (size-atom $rows) (size-atom (unique-atom (map-atom $seen $u (index-atom $u 1)))))
       (and (== $count (size-atom (unique-atom (map-atom $entries $e (car-atom $e)))))
         (and (== $count (size-atom (unique-atom (map-atom $entries $e (index-atom $e 1)))))
              (foldl-atom $listings True $ok $listing (and $ok (has $uses $listing))))))))

(= (submit $g $request $raw $packet)
   (let* (((Goal $plan $positive) (question $g $request $raw))
          ($graph (read-graph $g $request $packet (case (index-atom $plan 4)
                    (((Fixed $_g $_x $_b $_items) True) ($_ False)))))
          ((Graph $rows $_listings) $graph)
          ($last (- (size-atom $rows) 1))
          ((Node 1 1 $_op $_point $_depth $_b $_refs) (index-atom $rows $last))
          (True (== (index-atom (index-atom $plan 2) 2) (json:get $packet "sort"))))
     (case (index-atom $plan 4)
       (((Fixed $_g $_x $_b $_items) (fixed-proof $g $packet $graph $plan $positive $last))
        ($_ (let* (((Proved $result $proof $seen) (visit $graph $last $plan ()))
                   (True (== $result $positive))
                   (True (== (size-atom $seen) (json:get $packet "visits")))
                   (True (account $graph $seen)))
             (Evidence $proof)))))))

(= (assemble $graph $request $raw $text)
   (case (answers:values (reify (submit $graph $request $raw (json:parse $text))))
     ((((Evidence $proof)) (Evidence $proof))
      ($_ Rejected))))

; A separate process can receive only the term. It constructs its
; target independently from the question and checks the term there.
(= (check-term $graph $request $raw $proof)
   (case (answers:values (reify
           (let* (((Goal $plan $pos) (question $graph $request $raw))
                  ($goal (claim $plan $pos))
                  ((Checked $_) (type:check $proof $goal)))
             (Checked (index-atom $request 4)))))
     ((((Checked $result)) (Checked $result))
      ($_ Rejected))))

(= (receive $mode $input $request $data)
   (case (scope:generalize (quote ($input $request $data)))
      (((Contextual 0 $_) (receive-closed $mode $input $request $data))
       ($_ Rejected))))

(= (receive-closed $mode $input $request $data)
   (case $request
      (((Expect $query $subject $_n $_value)
        (case (receiver-models $input)
          ((($model)
            (let $raw (Raw (parse $query) (point-input $subject))
              (if (== $mode Term)
                 (check-term $model $request $raw $data)
                 (case (assemble $model $request $raw $data)
                   (((Evidence $proof) (if (== $mode Proposal) (Evidence $proof)
                                           (check-term $model $request $raw $proof)))
                    ($_ Rejected))))))
           ($_ Rejected))))
       ($_ Rejected))))

(= (propose $input $request $text) (receive Proposal $input $request $text))
(= (check $input $request $proof) (receive Term $input $request $proof))
(= (replay $input $request $text) (receive Receipt $input $request $text))
