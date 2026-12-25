; Observed types: sets of values from an infinite model, seen through a
; finite table. Uses the Relay
; prelude and the finite-model library and changes no rule of the language.
;
; A world is (World SIG SEE LAWS).
;   SIG   (Signature CONSTRUCTORS TESTS), each entry a name and an arity:
;         (Signature ((ask 0) (then 2)) ((Consented 1))).
;   SEE   an ordinary function on ONE constructor whose children have
;         already been replaced by what was seen in them. It may answer
;         Skip: there is no such value. This gives a world several sorts.
;   LAWS  which values count as equal: unit clauses ((Pos (eq l r))) with
;         $x for "any value", the format of relay_model and
;         relay_model_reading.
; A type is a TEST on what SEE returns, or And, Or, Not, Any, None of
; types, or (Before f T): the values that program f sends into T.
; Assumes pure constructor data and a deterministic, total algebra on
; reachable tuples (including any explicit Skip). Types concern raw
; values. Check lawfulness separately before descending to a quotient.
!(import-as! &self finite-model fm)
!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self clause-check check)

; ---------------------------------------------------------------- values
(= (obs:head $t) (if (== (get-metatype $t) Expression) (car-atom $t) $t))
(= (obs:kids $t) (if (== (get-metatype $t) Expression) (cdr-atom $t) ()))
(= (obs:node $c $kids) (if (== $kids ()) $c (cons-atom $c $kids)))
(= (obs:has $xs $x) (foldl-atom $xs False $ok $y (or $ok (== $x $y))))
(= (obs:append $xs $ys) (cl:append $xs $ys))
(= (obs:distinct $xs)
   (if (== $xs ()) True
     (let ($x $more) (decons-atom $xs)
       (if (obs:has $more $x) False (obs:distinct $more)))))
(= (obs:arity $w $c)
   (let (World (Signature $fs $ps) $see $laws) $w
     (foldl-atom $fs None $n ($d $k) (if (== $c $d) $k $n))))
(= (obs:test? $w $T)
   (let (World (Signature $fs $ps) $see $laws) $w
     (foldl-atom $ps False $ok ($p $k) (or $ok (== $p $T)))))

; ------------------------------------------------- reading a program text
; The checker reads the equations of a program from the current Space. A
; program here takes one value.
(= (obs:clause $f)
   (let $c (match &self (= ($f $x) $b) (quote (Clause $x $b)))
     (scope:generalize $c)))
(= (obs:reserved $f)
   (let $c (match &self (= ($f $x) $b) (quote (Clause $x $b)))
     (if (> (cl:occurs Hole $c) 0) Reserved (fail))))
(= (obs:clauses $f)
   (map-atom (answers:values (reify (obs:clause $f))) $c (obs:open $c)))
(= (obs:open $clause)
   (let (Contextual $n $body) $clause
     (let $marks (map-atom (range-atom 0 $n) $i (Hole $i))
       (let (quote $c) (cons-atom ctx (cons-atom $clause $marks)) $c))))

; A clause is readable when it takes one constructor apart (or nothing)
; and its result is built from constructors, the parts, calls of programs
; on the parts, and type tests on the parts. Anything else could look
; inside a part, so the table could not stand for it: Outside, no verdict.
(= (obs:hole $t) (== (obs:head $t) Hole))
(= (obs:flat $w $p)
   (if (obs:hole $p) True
     (let $kids (obs:kids $p)
       (and (== (obs:arity $w (obs:head $p)) (size-atom $kids))
            (and (foldl-atom $kids True $ok $k (and $ok (obs:hole $k)))
                 (obs:distinct $kids))))))
; A type test inside a program must ask about this same world, and ask
; something the table itself can answer.
(= (obs:asks $w $t)
   (case $t
     (((is? $v (Hole $i) $T)
        (let (World $sig $see $laws) $w
          (case (run $v)
            (((World $sig2 $see2 $laws2)
               (and (== (obs:plan $w $T) Base) (and (== $sig $sig2) (== $see $see2))))
             ($no-world False)))))
      ($other False))))
(= (obs:plain $w $b)
   (if (obs:hole $b) True
     (let* (($h (obs:head $b)) ($kids (obs:kids $b)))
       (if (== (obs:arity $w $h) (size-atom $kids))
         (foldl-atom $kids True $ok $k (and $ok (obs:plain $w $k)))
         (case $b
           (((if $test $yes $no)
              (and (obs:asks $w $test) (and (obs:plain $w $yes) (obs:plain $w $no))))
            ($call (if (== (size-atom $kids) 1) (obs:hole (car-atom $kids)) False))))))))
(= (obs:calls $w $b)
   (if (obs:hole $b) ()
     (let* (($h (obs:head $b)) ($kids (obs:kids $b)))
       (if (or (== $h if) (== (obs:arity $w $h) (size-atom $kids)))
         (foldl-atom $kids () $acc $k (obs:append (obs:calls $w $k) $acc))
         (if (== $h is?) () (cons-atom $h ()))))))
; One clause for the whole value, or exactly one for every constructor.
(= (obs:whole $rows)
   (if (== (size-atom $rows) 1)
     (let (Clause $p $b) (car-atom $rows) (obs:hole $p)) False))
(= (obs:layered $w $rows)
   (let (World (Signature $fs $ps) $see $laws) $w
     (and (== (size-atom $rows) (size-atom $fs))
          (foldl-atom $fs True $ok ($c $k)
            (and $ok (foldl-atom $rows False $hit (Clause $p $b)
                       (or $hit (== (obs:head $p) $c))))))))
; A whole-value program may not come back to itself on the same value.
(= (obs:loops $w $f $path)
   (foldl-atom (obs:clauses $f) False $bad (Clause $p $b)
     (if $bad True
       (if (obs:hole $p)
         (foldl-atom (obs:calls $w $b) False $x $g
           (if $x True
             (if (obs:has $path $g) True (obs:loops $w $g (cons-atom $g $path)))))
         False))))
(= (obs:readable $w $f)
   (let $rows (obs:clauses $f)
     (if (and (== (count (reify (obs:reserved $f))) 0)
              (if (obs:whole $rows) (not (obs:loops $w $f ($f))) (obs:layered $w $rows)))
         (foldl-atom $rows True $ok (Clause $p $b)
            (and $ok (and (obs:flat $w $p) (obs:plain $w $b))))
         False)))
; A program together with every program it calls.
(= (obs:family $w $todo $done)
   (if (== $todo ()) $done
     (let ($f $more) (decons-atom $todo)
       (if (obs:has $done $f) (obs:family $w $more $done)
         (let $next (foldl-atom (obs:clauses $f) () $acc (Clause $p $b)
                      (obs:append (obs:calls $w $b) $acc))
           (obs:family $w (obs:append $more $next)
                       (obs:append $done (cons-atom $f ()))))))))
; Constructors are data. An equation for one of them would let a finished
; value change again, behind the table's back.
(= (obs:equations $c $k)
   (case $k
     ((0 (match &self (= $c $b) found))
      (1 (match &self (= ($c $x) $b) found))
      (2 (match &self (= ($c $x $y) $b) found))
      (3 (match &self (= ($c $x $y $z) $b) found))
      ($more (superpose ())))))
(= (obs:active $w)
   (let (World (Signature $fs $ps) $see $laws) $w
     (foldl-atom $fs () $acc ($c $k)
       (if (or (> $k 3) (> (count (reify (obs:equations $c $k))) 0)) (cons-atom $c $acc) $acc))))
(= (obs:via $w $f $a)
   (let* (($fs (obs:family $w (cons-atom $f ()) ()))
          ($bad (obs:append (obs:active $w)
                  (filter-atom $fs $g (not (obs:readable $w $g))))))
     (if (== $bad ())
       (Via (filter-atom $fs $g (not (obs:whole (obs:clauses $g))))
            (filter-atom $fs $g (obs:whole (obs:clauses $g))) $a)
       (Outside $bad))))

; At the public algebra boundary require one actual result, not a
; stuck call or a choice of two (even two identical answers). A missing
; test must not make its negation universally true.
(= (obs:bits $w $v)
   (let (World (Signature $fs $ps) $see $laws) $w
     (foldl-atom $ps True $ok ($p $k)
       (if (and $ok (== $k 1))
         (case (answers:values (reify ($p $v)))
           (((True) True) ((False) True) ($other False))) False))))
; Direct evaluation checks the path it takes. Closure checks a constructor
; once per reachable tuple and each test once per newly admitted row. Only
; after closing Base may a product or table reuse its pure callbacks.
(= (obs:base $mode $w $node)
   (let (World $sig $see $laws) $w
     (if (== $mode Closed) ($see $node)
       (case (answers:values (reify ($see $node)))
         (((Skip) Skip)
          (($v)
           (if (or (== $v (quote ($see $node))) (not (sp:closed $v))) Stuck
             (if (== $mode Opening) $v (if (obs:bits $w $v) $v Stuck))))
          ($bad Stuck))))))

; --------------------------------------------- what an observer remembers
; Base            see itself
; (Both A B)      two observers side by side: (Two a b)
; (Via LS HS A)   A on a value x, and A on f(x) for every program f:
;                 (Thru a (b ...)), constructor-by-constructor programs LS
;                 first, then whole-value programs HS.
; Each is again a function of one constructor and what was seen below it.
(= (obs:transition $mode $w $o $c $vs)
   (if (obs:has $vs Skip) Skip
     (case $o
       ((Base (obs:base $mode $w (obs:node $c $vs)))
        ((Both $a $b)
          (let* (($l (obs:transition $mode $w $a $c (map-atom $vs (Two $x $y) $x)))
                 ($r (obs:transition $mode $w $b $c (map-atom $vs (Two $x $y) $y))))
            (if (or (== $l Skip) (== $r Skip)) Skip (Two $l $r))))
        ((Via $ls $hs $a)
          (let $in (obs:transition $mode $w $a $c (map-atom $vs (Thru $x $ys) $x))
            (if (or (== $in Stuck) (== $in Skip)) $in
              (let* (((World $sig $see $laws) $w)
                     ($node (obs:node $c (map-atom $vs (Thru $x $ys) (Seen $see $a $x $ys))))
                     ($ys (map-atom $ls $f (obs:input $mode $w $ls $a ($f $node))))
                     ($self (Seen $see $a $in $ys))
                     ($all (obs:append $ys (map-atom $hs $f (obs:input $mode $w $ls $a ($f $self))))))
                (if (obs:has $all Stuck) Stuck (Thru $in $all))))))))))
; The program itself ran on a constructor with unknown parts. Relay left
; the calls it could not run as data; the table supplies their answers.
; Anything else left over is Stuck, and then there is no table.
(= (obs:input $mode $w $ls $a $t)
   (case $t
     (((Seen $id $b $x $ys) $x)
      (($f (Seen $id $b $x $ys))
        (if (obs:has $ls $f) (obs:pick $ls $ys $f)
            (obs:construct $mode $w $a $f (cons-atom $x ()))))
      ($node (obs:construct $mode $w $a (obs:head $node)
               (map-atom (obs:kids $node) $k (obs:input $mode $w $ls $a $k)))))))
(= (obs:construct $mode $w $a $c $vs)
   (if (or (obs:has $vs Stuck) (not (== (obs:arity $w $c) (size-atom $vs)))) Stuck
       (obs:transition $mode $w $a $c $vs)))
(= (obs:pick $fs $ys $f)
   (let* ((($g $gs) (decons-atom $fs)) (($y $rest) (decons-atom $ys)))
     (if (== $f $g) $y (obs:pick $gs $rest $f))))
; What a finished value looks like. Stuck: not built from this signature.
(= (obs:look $w $o $t)
   (obs:construct Direct $w $o (obs:head $t) (map-atom (obs:kids $t) $k (obs:look $w $o $k))))

; --------------------------------------------------- the reachable table
; Rows are (At seen example size). Repeatedly add the smallest new
; example; stop when no constructor leads to anything unseen. The closed
; table then speaks for every value. Skipped terms are not values.
(= (obs:tuples $rows $k)
   (if (== $k 0) (())
     (foldl-atom (obs:tuples $rows (- $k 1)) () $acc $tail
       (foldl-atom $rows $acc $all $r (cons-atom (cons-atom $r $tail) $all)))))
(= (obs:row $w $o $c $tuple)
   (At (obs:transition (if (== $o Base) Opening Closed) $w $o $c (map-atom $tuple (At $v $t $n) $v))
       (obs:node $c (map-atom $tuple (At $v $t $n) $t))
       (foldl-atom $tuple 1 $s (At $v $t $n) (+ $s $n))))
(= (obs:known $rows $v)
   (foldl-atom $rows (== $v Skip) $ok (At $u $t $n) (if $ok True (== $u $v))))
(= (obs:smaller $best (At $v $t $n))
   (case $best
     ((None (At $v $t $n))
      ((At $u $s $m) (if (< $n $m) (At $v $t $n) $best)))))
; The queue keeps one smallest example per value not in the table yet.
(= (obs:enqueue $rows $queue (At $v $t $n))
   (if (obs:known $rows $v) $queue
     (let (Queue $hit $rest)
          (foldl-atom $queue (Queue None ()) (Queue $found $others) (At $u $s $m)
            (if (== $u $v) (Queue (At $u $s $m) $others)
                (Queue $found (cons-atom (At $u $s $m) $others))))
       (cons-atom (obs:smaller $hit (At $v $t $n)) $rest))))
; Tuples of length K that use the newest row at least once: only those can
; lead to anything new.
(= (obs:newest $old $new $k)
   (if (== $k 0) ()
     (obs:append
       (map-atom (obs:tuples (cons-atom $new $old) (- $k 1)) $t (cons-atom $new $t))
       (foldl-atom (obs:newest $old $new (- $k 1)) () $acc $t
         (foldl-atom $old $acc $all $r (cons-atom (cons-atom $r $t) $all))))))
(= (obs:grow $w $o $rows $queue $limit)
   (let $next (foldl-atom $queue None $best $r (obs:smaller $best $r))
     (case $next
       ((None (Rows $rows))
        ((At $v $t $n)
          (if (if (== $v Stuck) True (if (== $o Base) (not (obs:bits $w $v)) False))
              (Outside (cons-atom $t ()))
          (if (>= (size-atom $rows) $limit) (TooMany $limit)
            (let* (($more (obs:append $rows (cons-atom $next ())))
                   ($rest (filter-atom $queue (At $u $s $m) (not (== $u $v))))
                   ((World (Signature $fs $ps) $see $laws) $w))
              (obs:grow $w $o $more
                (foldl-atom $fs $rest $q ($c $k)
                  (foldl-atom (obs:newest $rows $next $k) $q $queued $tuple
                    (obs:enqueue $more $queued (obs:row $w $o $c $tuple))))
                $limit)))))))))
(= (obs:limit) 200)
(= (obs:rows $w $o) (obs:bounded $w $o (obs:limit)))
(= (obs:bounded $w $o $limit)
   (case $w
     (((World $sig $see $laws)
        (if (and (cl:signature $sig) (cl:arity $limit))
            (case $o
              (((Outside $why) (Outside $why))
               (Base (obs:closure $w Base $limit))
               ($compound (case (obs:closure $w Base $limit)
                 (((Rows $rs) (obs:closure $w $o $limit)) ($stop $stop))))))
            (Outside signature)))
      ($bad (Outside world)))))
(= (obs:closure $w $o $limit)
   (case $o
     (((Outside $why) (Outside $why))
      ($ok (let* (((World (Signature $fs $ps) $see $laws) $w)
                  ($bare (World (Signature $fs $ps) $see ())))
        (obs:grow $bare $o ()
          (foldl-atom $fs () $acc ($c $k)
            (if (== $k 0) (cons-atom (obs:row $bare $o $c ()) $acc) $acc))
          $limit))))))

; The same table as an ordinary finite Model of the signature, elements
; numbered in row order. relay_model and relay_model_reading accept it.
; If some combinations are skipped, one last element stands for them.
(= (obs:index $rows $v)
   (let (Pos $i $at) (foldl-atom $rows (Pos 0 None) (Pos $j $hit) (At $u $t $n)
                       (Pos (+ $j 1) (if (== $u $v) $j $hit)))
     $at))
(= (obs:model $w $o $given)
   (let* (((World (Signature $fs $ps) $see $laws) $w)
          ($gaps (foldl-atom $fs False $gap ($c $k)
                   (if $gap True (foldl-atom (obs:tuples $given $k) False $hit $tuple
                     (if $hit True (== Skip (obs:transition Closed $w $o $c (map-atom $tuple (At $v $t $n) $v))))))))
          ($rows (if $gaps (obs:append $given ((At Skip Skip 0))) $given)))
     (Model (size-atom $rows)
       (map-atom $fs ($c $k)
         (cons-atom $c (cons-atom
           (map-atom (obs:digits $rows $k) $tuple
             (obs:index $rows (obs:transition Closed $w $o $c (map-atom $tuple (At $v $t $n) $v))))
           ())))
       (map-atom $ps ($p $k)
         (cons-atom $p (cons-atom
           (map-atom $rows (At $v $t $n)
             (if (== $v Skip) False (obs:in $p $o $v))) ()))))))
; Tuples in the order of relay_model: the leftmost argument moves slowest.
(= (obs:digits $rows $k)
   (if (== $k 0) (())
     (let $tails (obs:digits $rows (- $k 1))
       (foldl-atom $rows () $acc $r
         (obs:append $acc (map-atom $tails $t (cons-atom $r $t)))))))

; ----------------------------------------------------------------- types
; The least observer that can answer a type, and how to join two.
(= (obs:plan $w $T)
   (case $T
     (((And $a $b) (obs:join (obs:plan $w $a) (obs:plan $w $b)))
      ((Or $a $b) (obs:join (obs:plan $w $a) (obs:plan $w $b)))
      ((Not $a) (obs:plan $w $a))
      ((Before $f $a)
        (case (obs:plan $w $a) (((Outside $why) (Outside $why)) ($p (obs:via $w $f $p)))))
      (Any Base)
      (None Base)
      ($test (if (obs:test? $w $test) Base (Outside (cons-atom $test ())))))))
(= (obs:join $a $b)
   (case ($a $b)
     ((((Outside $why) $y) (Outside $why))
      (($x (Outside $why)) (Outside $why))
      ($fine (if (obs:inside $a $b) $b (if (obs:inside $b $a) $a (Both $a $b)))))))
(= (obs:inside $a $b)
   (if (== $a $b) True
     (case $b
       (((Via $ls $hs $c) (obs:inside $a $c))
        ((Both $c $d) (or (obs:inside $a $c) (obs:inside $a $d)))
        ($base False)))))
(= (obs:project $o $want $v)
   (if (== $o $want) $v
     (case $o
       (((Via $ls $hs $a) (let (Thru $x $ys) $v (obs:project $a $want $x)))
        ((Both $a $b) (let (Two $x $y) $v
          (if (obs:inside $want $a) (obs:project $a $want $x)
              (obs:project $b $want $y))))))))
; A type with its observers looked up once: (Through P f T) for (Before f T).
(= (obs:ready $w $T)
   (case $T
     (((And $a $b) (And (obs:ready $w $a) (obs:ready $w $b)))
      ((Or $a $b) (Or (obs:ready $w $a) (obs:ready $w $b)))
      ((Not $a) (Not (obs:ready $w $a)))
      ((Before $f $a) (Through (obs:plan $w $T) $f (obs:ready $w $a)))
      ($test $test))))
; Membership, from the seen value alone.
(= (obs:in $T $o $v)
   (case $T
     (((And $a $b) (and (obs:in $a $o $v) (obs:in $b $o $v)))
      ((Or $a $b) (or (obs:in $a $o $v) (obs:in $b $o $v)))
      ((Not $a) (not (obs:in $a $o $v)))
      (Any True)
      (None False)
      ((Through (Via $ls $hs $c) $f $a)
        (let* (((Thru $x $ys) (obs:project $o (Via $ls $hs $c) $v))
               ($y (obs:pick (obs:append $ls $hs) $ys $f)))
          (if (== $y Skip) False (obs:in $a $c $y))))
      ($test (== True ($test (obs:project $o Base $v)))))))

; ------------------------------------------------------------- questions
; Is one value a member of a type? A part that a program knows only by
; its table entry gets the table's answer, so programs can branch on it.
(= (is? $w $t $T)
   (case (obs:plan $w $T)
     (((Outside $why) (Outside $why))
      ($p (case $t
        (((Seen $id $o $x $ys)
           (let (World $sig $see $laws) $w
             (if (and (== $id $see) (obs:inside $p $o))
                 (obs:in (obs:ready $w $T) $o $x) (Unanswered $T))))
         ($value
           (case (obs:look $w $p $t)
             ((Stuck (Outside $t))
              (Skip (NoValue $t))
              ($v (obs:in (obs:ready $w $T) $p $v)))))))))))
; Is every value of S in T? (Always N) after a closed table of N rows, or
; the smallest exception: a value to hold and run.
(= (subtype? $w $S $T)
   (let $o (obs:join (obs:plan $w $S) (obs:plan $w $T))
     (case (obs:rows $w $o)
       (((Rows $rows)
          (let* (($s (obs:ready $w $S)) ($t (obs:ready $w $T)))
            (foldl-atom $rows (Always (size-atom $rows)) $answer (At $v $x $n)
              (case $answer
                (((Except $found) $answer)
                 ($open (if (and (obs:in $s $o $v) (not (obs:in $t $o $v)))
                            (Except $x) $answer)))))))
        ($other $other)))))
; Does program f take every value of S into T? An exception comes with
; the result the program really returns on it.
(= (typed? $w $f $S $T)
   (case (subtype? $w $S (Before $f $T))
     (((Except $x) (Except $x gives ($f $x)))
      ($other $other))))
(= (example $w $T)
   (case (subtype? $w $T None)
     (((Always $n) (NoExample $n)) ((Except $x) (Example $x)) ($other $other))))

; ------------------------------------------------------------------ laws
; Two values made equal by a law must look the same. relay_model checks
; every assignment of table rows, so nothing is sampled. A failure is a
; pair of equal values that the observer tells apart.
(= (obs:lawful $w $o)
   (let (World $sig $see $laws) $w
     (case (obs:rows $w $o)
       (((Rows $rows)
          (let* (($m (obs:model $w $o $rows)) ((Model $size $fn $pred) $m))
            (case (fm:check $sig $laws $m)
              (((Satisfies $tests) (Always (size-atom $rows)))
               ((Falsified $bad $all)
                 (let* (((Fails $i $at) (fm:challenge $m $size (cl:pack $laws) 0))
                        ($law (index-atom (cl:pack $laws) $i))
                        ($values (map-atom $at $k (let (At $v $t $n) (index-atom $rows $k) $t)))
                        (((Pos (eq $l $r))) (fm:open $law $values)))
                   (Breaks $l $r)))
               ($other (Outside $other))))))
        ($other $other)))))
; Do the types of this world respect its laws?
(= (lawful? $w) (obs:lawful $w Base))

; --------------------------------------------------------- what to keep
; Two rows are alike for the types TS when no larger value built around
; them ever gets a different answer. Pairs are told apart round by round;
; each comes with the surrounding value (Here marks the place) and the
; type that notices the difference.
(= (obs:plug $context $t)
   (if (== $context Here) $t
     (obs:node (obs:head $context) (map-atom (obs:kids $context) $k (obs:plug $k $t)))))
(= (obs:told $tells $i $j)
   (foldl-atom $tells None $hit (Tell $a $b $c $T)
     (if (or (and (== $a $i) (== $b $j)) (and (== $a $j) (== $b $i))) (By $c $T) $hit)))
; A surrounding value that makes sense around one row only also tells.
(= (obs:noticed $tells $rows $i $j)
   (if (== $i $j) None
     (if (or (>= $i (size-atom $rows)) (>= $j (size-atom $rows))) (By Here Value)
         (obs:told $tells $i $j))))
(= (obs:first-tells $types $o $rows)
   (obs:each-pair (size-atom $rows) ()
     (fn i (fn j
       (let* (((At $v $s $n) (index-atom $rows i)) ((At $u $t $m) (index-atom $rows j)))
         (foldl-atom $types () $hit $T
           (if (and (== $hit ()) (not (== (obs:in $T $o $v) (obs:in $T $o $u))))
               ((Tell i j Here $T)) $hit)))))))
(= (obs:each-pair $n $acc $f)
   (foldl-atom (range-atom 0 $n) $acc $out $i
     (foldl-atom (range-atom (+ $i 1) $n) $out $more $j
       (obs:append $more (App (App $f $i) $j)))))
; One more constructor around both rows.
(= (obs:around $w $model $rows $tells $i $j)
   (let* (((World (Signature $fs $ps) $see $laws) $w) ((Model $n $fn $pred) $model))
     (foldl-atom $fs () $hit ($c $k)
       (foldl-atom (range-atom 0 $k) $hit $found $p
         (foldl-atom (obs:digits (range-atom 0 $n) (- $k 1)) $found $done $rest
           (if (== $done ())
             (case (obs:noticed $tells $rows
                     (fm:lookup $n $fn $c (obs:insert $rest $p $i))
                     (fm:lookup $n $fn $c (obs:insert $rest $p $j)))
               (((By $context $T)
                  (let $args (map-atom $rest $r (let (At $v $t $s) (index-atom $rows $r) $t))
                    ((Tell $i $j (obs:plug $context (obs:node $c (obs:insert $args $p Here))) $T))))
                (None ())))
             $done))))))
(= (obs:insert $xs $p $x)
   (if (== $p 0) (cons-atom $x $xs)
     (let ($y $more) (decons-atom $xs) (cons-atom $y (obs:insert $more (- $p 1) $x)))))
(= (obs:tell-all $w $model $rows $tells)
   (let $next (obs:each-pair (size-atom $rows) $tells
                (fn i (fn j (if (== (obs:told $tells i j) None)
                                (obs:around $w $model $rows $tells i j) ()))))
     (if (== (size-atom $next) (size-atom $tells)) $tells
         (obs:tell-all $w $model $rows $next))))
; The first row alike stands for its whole kind.
(= (obs:kind $tells $i)
   (foldl-atom (range-atom 0 $i) $i $best $j
     (if (and (== $best $i) (== (obs:told $tells $j $i) None)) $j $best)))
; Build the context partition once. The full basis includes source
; representatives, proof witnesses and the map to compact state numbers.
; Do not confuse this evidence with one retained state.
(= (obs:prepare $w $types)
   (let $o (foldl-atom $types Base $p $T (obs:join $p (obs:plan $w $T)))
     (case (obs:rows $w $o)
       (((Rows $rows)
          (let* (($ready (map-atom $types $T (obs:ready $w $T)))
                 ($m (obs:model $w $o $rows))
                 ($tells (obs:tell-all $w $m $rows (obs:first-tells $ready $o $rows)))
                 ($keys (range-atom 0 (size-atom $rows)))
                 ($rep (map-atom $keys $i (obs:kind $tells $i)))
                 ($reps (filter-atom $keys $i (== $i (index-atom $rep $i))))
                 ($evidence (filter-atom $tells (Tell $i $j $c $T)
                              (and (obs:has $reps $i) (obs:has $reps $j)))))
            (Basis $o $rows $m $rep $reps $evidence)))
        ($other $other)))))
; (Keep N KINDS TELLS): N kinds of value, the smallest value of each, and
; for every two kinds a situation that needs the difference.
(= (obs:summary $basis)
   (case $basis
     (((Basis $o $rows $m $rep $reps $tells)
        (let $name (fn i (let (At $v $t $n) (index-atom $rows i) $t))
          (Keep (size-atom $reps) (map-atom $reps $i (App $name $i))
            (map-atom $tells (Tell $i $j $c $T)
              (Tell (App $name $i) (App $name $j) $c $T)))))
      ($other $other))))
(= (keep $w $types) (obs:summary (obs:prepare $w $types)))
; The smallest value that no question from TS, in any surrounding value,
; can tell from T: all that a program asking only TS has to store.
(= (obs:retain $w $basis $t)
   (case $basis
     (((Basis $o $rows $m $rep $reps $tells)
        (let $key (obs:index $rows (obs:look $w $o $t))
          (if (== $key None) (Outside $t)
            (let (At $v $s $n) (index-atom $rows (index-atom $rep $key)) $s))))
      ($other $other))))
(= (forget $w $types $t) (obs:retain $w (obs:prepare $w $types) $t))

; ------------------------------------------------- programs and the laws
; Does program f give equal-looking results on equal values? A break of a
; law by a helper of f counts only if f shows it in some surrounding value.
(= (respects? $w $f)
   (let $o (obs:via $w $f Base)
     (case (obs:lawful $w $o)
       (((Breaks $l $r) (obs:shows $w $o $f))
        ($other $other)))))
(= (obs:shown $o $f $rows $i)
   (let* (((At (Thru $x $ys) $t $n) (index-atom $rows $i)) ((Via $ls $hs $a) $o))
     (Two $x (obs:pick (obs:append $ls $hs) $ys $f))))
(= (obs:shows $w $o $f)
   (let* (((World $sig $see $laws) $w) ((Rows $rows) (obs:rows $w $o))
          ($m (obs:model $w $o $rows)) ((Model $size $fn $pred) $m) ($n (size-atom $rows))
          ($tells (obs:tell-all $w $m $rows
             (obs:each-pair $n () (fn i (fn j
               (if (== (obs:shown $o $f $rows i) (obs:shown $o $f $rows j)) ()
                   ((Tell i j Here $f)))))))))
     (foldl-atom (cl:pack $laws) (Always $n) $answer $law
       (let (Contextual $k $body) $law
         (foldl-atom (obs:digits (range-atom 0 $n) $k) $answer $now $tuple
           (case $now
             (((Always $c)
                (let ((Pos (eq $l $r))) (fm:open $law $tuple)
                  (case (obs:noticed $tells $rows (fm:value $size $fn $l) (fm:value $size $fn $r))
                    ((None $now)
                     ((By $context $why)
                       (let* (($at (map-atom $tuple $i (let (At $v $t $s) (index-atom $rows $i) $t)))
                              (((Pos (eq $x $y))) (fm:open $law $at))
                              ($p (obs:plug $context $x)) ($q (obs:plug $context $y)))
                         (Breaks $p $q gives ($f $p) ($f $q))))))))
              ($stop $stop))))))))

; -------------------------------------------- equality in the infinite model
; Ordered rewriting on ground values with the finite list of laws. A law
; may be used in either direction, but only when the value gets smaller in
; the ground Knuth-Bendix order of relay_proof. When the list is saturated
; for that order, equal values have the same normal form. Saturation is a
; separate claim about the list and is not decided here.
(= (obs:rewrites $law $t)
   (let ((Pos (eq $l $r))) (scope:fresh $law)
     (obs:append (unify $l $t (obs:ground $r) ()) (unify $r $t (obs:ground $l) ()))))
(= (obs:ground $t) (if (sp:closed $t) (cons-atom $t ()) ()))
(= (obs:reduce $fs $rows $t)
   (foldl-atom $rows $t $now $law
     (foldl-atom (obs:rewrites $law $t) $now $best $new
       (if (sp:greater $fs $best $new) $new $best))))
(= (obs:normalize $fs $rows $t)
   (let* (($u (obs:node (obs:head $t) (map-atom (obs:kids $t) $k (obs:normalize $fs $rows $k))))
          ($v (obs:reduce $fs $rows $u)))
     (if (== $u $v) $u (obs:normalize $fs $rows $v))))
(= (normal $w $t)
   (let (World (Signature $fs $ps) $see $laws) $w (obs:normalize $fs (cl:pack $laws) $t)))
; A common reduct proves equality. Divergent reducts alone prove nothing:
; no confluence certificate is an argument of this operation.
(= (same? $w $t $u)
   (let (World $sig $see $laws) $w
     (if (and (check:valid-input $sig $laws)
              (and (sp:closed ($t $u)) (cl:literal $sig (quote (Pos (eq $t $u))))))
       (let* (($a (normal $w $t)) ($b (normal $w $u)))
         (if (== $a $b) (Same $a) (Undetermined (DistinctReducts $a $b))))
       (Outside equality))))
; Evaluate in the same model whose interpretation of the laws was checked.
; A negative observation separates terms; Alike is not equality in the source.
(= (apart? $w $t $u)
   (let* (((World $sig $see $laws) $w) ($q (quote (Pos (eq $t $u)))))
     (if (and (sp:closed $q) (cl:literal $sig $q))
       (case (obs:rows $w Base)
         (((Rows $rows)
           (let $m (obs:model $w Base $rows)
             (case (fm:check $sig $laws $m)
               (((Satisfies $n) (if (fm:literal $m $q) Alike Apart))
                ($bad (Outside $bad))))))
          ($other $other)))
       (Outside equality))))

; A single clause with two distinct formals. Open its native telescope
; only to check admissibility. Run the program itself on the two inputs;
; do not make variables into independent draws just because they occur twice.
(= (obs:binary-clause $f)
   (let $c (match &self (= ($f $x $y) $body) (quote (Clause ($x $y) $body)))
     (if (== (cl:occurs Hole $c) 0) (scope:generalize $c) Reserved)))
(= (obs:binary? $w $f)
   (case (answers:values (reify (obs:binary-clause $f)))
     ((((Contextual 2 $body))
        (case (obs:open (Contextual 2 $body))
            (((Clause ((Hole 0) (Hole 1)) $b)
               (and (obs:plain $w $b) (== (obs:calls $w $b) ())))
             ($bad False))))
      ($bad False))))
; Whole-value pairing: if the first input passes S, must the result pass T?
(= (obs:binary-row (World $sig $see $ls) $f $S $T ((At $x $a $na) (At $y $b $nb)))
   (let* (($w (World $sig $see ()))
          ($result ($f (Seen $see Base $x ()) (Seen $see Base $y ())))
          ($z (obs:input Direct $w () Base $result)))
     (if (or (== $z Stuck) (== $z Skip)) (Outside $result)
       (if (and (obs:in $S Base $x) (not (obs:in $T Base $z)))
           (Except $a $b gives ($f $a $b)) Pass))))
(= (typed2? $w $f $sharing $S $T)
   (if (and (obs:has (Shared Independent) $sharing)
            (and (== (obs:active $w) ()) (and (obs:binary? $w $f)
              (== (obs:join (obs:plan $w $S) (obs:plan $w $T)) Base))))
     (case (obs:rows $w Base)
       (((Rows $rows)
          (let $pairs (if (== $sharing Shared) (map-atom $rows $r ($r $r))
                                                 (obs:digits $rows 2))
            (foldl-atom $pairs (Always (size-atom $pairs)) $answer $pair
              (case $answer
                (((Always $n)
                   (case (obs:binary-row $w $f $S $T $pair)
                     ((Pass $answer) ($stop $stop))))
                 ($stop $answer))))))
        ($stop $stop)))
     (Outside ($sharing $f $S $T))))
