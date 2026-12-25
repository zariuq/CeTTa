; Finite memories of situations, from rules.
;
;   RULES       equations (= l r) between terms; $x is any situation
;   SITUATIONS  closed terms that have to stay apart
;
; A memory names every situation, and every situation on the way to it.
; Completion then lists what follows for the names. An operation may lead out
; of the named situations. Its value is then an expression instead of a name.
; That is a gap: the memory is silent there.
;
; This file is the module memory (relay/modules.metta): importing it gives the
; names memory:... and no others. A program may define the operations of its
; RULES: here they are only data.
!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self clause-check check)
!(import-as! &self saturation gc)
!(import! &self mixed)

; --------------------------------------------------------------- the rules
; A constant c may be written (c), as in a program that is to be run.
(= (memory:term $t)
   (if (== (get-metatype $t) Expression)
     (if (== (size-atom $t) 1) (car-atom $t) (map-atom $t $a (memory:term $a))) $t))
(= (memory:terms $ts) (map-atom $ts $t (memory:term $t)))
(= (memory:clause $equation)
   (let (= $l $r) $equation (quote ((Pos (eq $l $r))))))
(= (memory:clauses $equations) (map-atom $equations $e (memory:clause $e)))
(= (memory:unequal $l $r) (quote ((Neg (eq $l $r)))))
(= (memory:add $xs $x)
   (if (gc:contains $xs $x) $xs (cl:append $xs (cons-atom $x ()))))
; The operations in use, each with its number of arguments.
(= (memory:operations $t $seen)
   (if (cl:variable $t) $seen
     (if (== (get-metatype $t) Expression)
       (if (== $t ()) $seen
         (let* ((($f $args) (decons-atom $t)) ($k (size-atom $args)))
           (foldl-atom $args (memory:add $seen (quote ($f $k))) $ops $a
             (memory:operations $a $ops))))
       (memory:add $seen (quote ($t 0))))))
(= (memory:all-operations $equations)
   (foldl-atom $equations () $seen $e
     (let (= $l $r) $e (memory:operations $r (memory:operations $l $seen)))))
; Names come last, so that a name replaces what it names.
(= (memory:signature $equations $names)
   (let* (($own (filter-atom (memory:all-operations $equations) $op
                  (let ($f $k) $op (not (gc:contains $names $f)))))
          ($all (cl:append $own (map-atom $names $n (quote ($n 0))))))
     (Signature $all ())))

; ------------------------------------------------------------- situations
; (memory:Memory RULES PREFIX DEFINED CHOSEN LINES LIVE)
;   DEFINED  equations that give a name to a call on earlier names
;   CHOSEN   further equations between a call on names and a name
;   LIVE     the lines of the derivation LINES that are the memory's laws
(= (memory:names $defined) (map-atom $defined $e (let (= $call $name) $e $name)))
(= (memory:fresh $prefix $i $taken)
   (let* (($text (format-args "{}{}" ($prefix $i))) ($name (parse $text)))
     (if (gc:contains $taken $name) (memory:fresh $prefix (+ $i 1) $taken) $name)))
(= (memory:known $defined $call)
   (foldl-atom $defined memory:New $hit $e
     (let (= $l $name) $e (if (== $l $call) (memory:Is $name) $hit))))
; Name a situation, its parts first.
(= (memory:place $taken $prefix $defined $t)
   (let (memory:Named $all $call) (memory:parts $taken $prefix $defined $t)
     (if (gc:contains (memory:names $all) $call) (memory:Named $all $call)
       (case (memory:known $all $call)
         (((memory:Is $name) (memory:Named $all $name))
          (memory:New
            (let $name (memory:fresh $prefix (size-atom $all)
                         (cl:append (memory:names $all) $taken))
              (memory:Named (cl:append $all (quote ((= $call $name)))) $name))))))))
(= (memory:parts $taken $prefix $defined $t)
   (if (== (get-metatype $t) Expression)
     (foldl-atom (cdr-atom $t) (memory:Named $defined (cons-atom (car-atom $t) ())) $done $a
       (let* (((memory:Named $so $call) $done)
              ((memory:Named $all $name) (memory:place $taken $prefix $so $a)))
         (memory:Named $all (cl:append $call (cons-atom $name ())))))
     (memory:Named $defined $t)))

(= (memory:keep $rules $situations $prefix $rounds)
   (let $own (memory:terms $rules)
     (memory:grow (memory:Memory $own $prefix () () () ()) $situations $rounds)))
; Further situations may mention names. Naming a gap moves it outwards.
(= (memory:grow $m $situations $rounds)
   (case $m
     (((memory:Memory $rules $prefix $defined $chosen $lines $live)
        (let $new (memory:terms $situations)
          (if (not (sp:closed $new)) (memory:Rejected situations)
            (let* (($ops (foldl-atom $new (memory:all-operations $rules) $seen $t
                           (memory:operations $t $seen)))
                   ($taken (map-atom $ops $op (car-atom $op)))
                   ($all (foldl-atom $new $defined $so $t
                           (let (memory:Named $next $name) (memory:place $taken $prefix $so $t) $next))))
              (memory:complete $rules $prefix $all $chosen $rounds)))))
      ($other $other))))
(= (memory:equations-of $rules $defined $chosen)
   (cl:append $rules (cl:append $defined $chosen)))
(= (memory:complete $rules $prefix $defined $chosen $rounds)
   (let* (($equations (memory:equations-of $rules $defined $chosen))
          ($sig (memory:signature $equations (memory:names $defined)))
          ($claims (memory:clauses $equations)))
     (case (gc:complete $rounds (gc:seed rewriting $sig $claims))
       (((Frontier (Rewriting $laws) $theory $live (Pool $history () $lines $drops))
          (if (== (size-atom $laws) (size-atom $live))
            (let (Trimmed $kept $ends) (mixed:trim (size-atom $claims) $lines $live)
              (memory:Memory $rules $prefix $defined $chosen $kept $ends))
            (memory:Undetermined order)))
        (Malformed (memory:Rejected rules))
        ($open (memory:Undetermined rounds))))))

; ----------------------------------------------------------------- reading
(= (memory:history (memory:Memory $rules $prefix $defined $chosen $lines $live))
   (cl:append (cl:pack (memory:clauses (memory:equations-of $rules $defined $chosen)))
                     (map-atom $lines $line (let (Line $rule $claim) $line $claim))))
(= (memory:alphabet (memory:Memory $rules $prefix $defined $chosen $lines $live) $more)
   (memory:signature (memory:equations-of $rules $defined $chosen)
                     (cl:append (memory:names $defined) $more)))
(= (memory:laws $m)
   (let* (((memory:Memory $rules $prefix $defined $chosen $lines $live) $m)
          ($sig (memory:alphabet $m ())) ($history (memory:history $m)))
     (map-atom $live $i (check:law $sig (index-atom $history $i)))))
; What a closed term is for this memory: a name, or a call that stays.
(= (memory:read $m $t) (check:normal (memory:laws $m) (memory:term $t)))
; Names that mean different situations. A name that is only another word
; for an earlier one is left out.
(= (memory:states $m)
   (let* (((memory:Memory $rules $prefix $defined $chosen $lines $live) $m) ($laws (memory:laws $m)))
     (filter-atom (memory:names $defined) $n (== $n (check:normal $laws $n)))))
(= (memory:chosen (memory:Memory $rules $prefix $defined $chosen $lines $live)) $chosen)
(= (memory:tuples $names $k)
   (if (== $k 0) (())
     (foldl-atom $names () $all $n
       (cl:append $all (map-atom (memory:tuples $names (- $k 1)) $rest (cons-atom $n $rest))))))
; Every call of an operation on names whose value is not a name.
(= (memory:gaps $m)
   (let* (((Signature $ops $none) (memory:alphabet $m ()))
          ($laws (memory:laws $m)) ($states (memory:states $m)))
     (foldl-atom $ops () $all $op
       (let ($f $k) $op
         (foldl-atom (memory:tuples $states $k) $all $seen $args
           (let $call (if (== $args ()) $f (cons-atom $f $args))
             (if (gc:contains $states (check:normal $laws $call)) $seen
               (cl:append $seen (cons-atom $call ())))))))))
; The laws as equations between calls. A constant is a call as well.
(= (memory:called $names $t)
   (if (cl:variable $t) $t
     (if (== (get-metatype $t) Expression)
       (let ($f $args) (decons-atom $t)
         (cons-atom $f (map-atom $args $a (memory:called $names $a))))
       (if (gc:contains $names $t) $t (cons-atom $t ())))))
(= (memory:equations $m)
   (let* (((memory:Memory $rules $prefix $defined $chosen $lines $live) $m) ($names (memory:names $defined)))
     (map-atom (memory:laws $m) $law
       (let* (((Turn $dir $l $r) (scope:fresh $law))
              ($from (memory:called $names $l)) ($to (memory:called $names $r)))
         (quote (= $from $to))))))
; The memory as a program, with one equation for each operation. The first law
; that fits answers a call, also where several laws agree on it. The table of
; the names comes before the laws for every situation. Nothing fits at a gap:
; the call stays, and its value is an expression instead of a name.
(= (memory:unknown) $x)
(= (memory:program $m)
   (let* (($laws (filter-atom (memory:equations $m) $law
                   (let (= $l $r) $law (== (get-metatype $l) Expression))))
          ($calls (foldl-atom $laws () $calls $law
                    (let* (((= $l $r) $law) ($f (car-atom $l)) ($k (size-atom $l)))
                      (memory:add $calls (quote ($f $k)))))))
     (map-atom $calls $which
       (let* ((($f $k) $which)
              ($call (cons-atom $f (map-atom (range-atom 1 $k) $i (memory:unknown))))
              ($open (memory:arms $f $k False $laws (quote (($gap (quote $gap))))))
              ($arms (memory:arms $f $k True $laws $open)))
         (quote (= $call (case (quote $call) $arms)))))))
(= (memory:arms $f $k $closed $laws $arms)
   (foldl-atom $laws $arms $arms $law
     (let (= $l $r) $law
       (if (and (and (== $f (car-atom $l)) (== $k (size-atom $l))) (== $closed (sp:closed $l)))
         (cons-atom (quote ($l $r)) $arms) $arms))))

; ------------------------------------------------ what an equation merges
; The state of a finished completion, with NEW further constants.
(= (memory:start $m $new)
   (let* (((memory:Memory $rules $prefix $defined $chosen $lines $live) $m)
          ($sig (memory:alphabet $m $new)) ($history (memory:history $m)))
     (Frontier (Rewriting (gc:laws $sig $history $live)) $sig $live
               (Pool $history () $lines ()))))
(= (memory:put $state $clause)
   (let* (((Frontier (Rewriting $laws) $sig $active (Pool $history $wait $lines $drops)) $state)
          ($n (size-atom $history)) ($new (scope:generalize $clause))
          ($all (cl:append $history (cons-atom $new ()))))
     (gc:resume $laws $sig $active $n
       (Pool $all (cons-atom (gc:job $n $new) $wait) $lines $drops))))
; Complete further, until two of NAMES become equal or nothing waits.
(= (memory:drain $names $rounds $seen $state)
   (case $state
     (((Frontier $how $sig $active (Pool $history $wait $lines $drops))
        (case (memory:merged $names $history $seen)
          (((memory:Merged $s $t) (memory:Merged $s $t $state))
           (memory:Apart
             (if (== $wait ()) (memory:Apart $state)
               (if (<= $rounds 0) memory:Open
                 (memory:drain $names (- $rounds 1) (size-atom $history)
                   (gc:round gc:lightest $state))))))))
      ($bad memory:Open))))
(= (memory:merged $names $history $seen)
   (foldl-atom (range-atom $seen (size-atom $history)) memory:Apart $hit $i
     (if (== $hit memory:Apart)
       (case (index-atom $history $i)
         (((Contextual 0 ((Pos (eq $s $t))))
            (if (and (gc:contains $names $s) (gc:contains $names $t))
              (memory:Merged $s $t) memory:Apart))
          ($other memory:Apart)))
       $hit)))
(= (memory:also $names $rounds $equation $state)
   (let (Frontier $how $sig $active (Pool $history $wait $lines $drops)) $state
     (memory:drain $names $rounds (size-atom $history)
       (memory:put $state (memory:clause $equation)))))

; (memory:Merges S T PROOF): with the memory's equations, EQUATION makes S
; and T equal. PROOF refutes these together with S and T being apart.
(= (memory:merges $m $new $watched $equation $rounds)
   (let* (((memory:Memory $rules $prefix $defined $chosen $own $live) $m)
          ($k (size-atom (memory:equations-of $rules $defined $chosen))))
     (case (memory:also $watched $rounds $equation (memory:start $m $new))
       (((memory:Merged $s $t $state)
          (let (Frontier $how $sig $active (Pool $history $wait $lines $drops)) $state
            (case (gc:advance gc:lightest $rounds
                    (memory:put $state (memory:unequal $s $t)))
              (((FoundProof $all)
                 (let $added (cons-atom (+ $k (size-atom $own)) (cons-atom (size-atom $history) ()))
                   (memory:Merges $s $t (memory:proof $k $added $all))))
               ($open memory:Open)))))
        ((memory:Apart $state) memory:Apart)
        ($open memory:Open)))))
; A derivation whose later inputs, at the addresses ADDED, move up to the
; first K, with only the lines that ENDS need.
(= (memory:address $k $added $i)
   (if (< $i $k) $i
     (let $before (size-atom (filter-atom $added $p (< $p $i)))
       (if (gc:contains $added $i) (+ $k $before)
         (+ $i (- (size-atom $added) $before))))))
(= (memory:in-front $k $added $lines $ends)
   (let* (($inputs (+ $k (size-atom $added))) ($all (+ $inputs (size-atom $lines)))
          ($map (map-atom (range-atom 0 $all) $i (memory:address $k $added $i)))
          ($moved (map-atom $lines $line
                    (let* (((Line $rule $claim) $line) ($new (mixed:move $rule $map)))
                      (Line $new $claim)))))
     (mixed:trim $inputs $moved (map-atom $ends $i (index-atom $map $i)))))
(= (memory:proof $k $added $lines)
   (let* (($end (- (+ (+ $k (size-atom $added)) (size-atom $lines)) 1))
          ((Trimmed $kept $at) (memory:in-front $k $added $lines (cons-atom $end ()))))
     $kept))
(= (memory:check-merges $m $new $equation $s $t $proof)
   (let* (((memory:Memory $rules $prefix $defined $chosen $lines $live) $m)
          ($more (cons-atom $equation ()))
          ($all (cl:append (memory:equations-of $rules $defined $chosen) $more))
          ($claims (cl:append (memory:clauses $all) (cons-atom (memory:unequal $s $t) ()))))
     (== Accepted (check:refutation (memory:alphabet $m $new) $claims $proof))))

; ------------------------------------------------------- closing the gaps
; Give the gaps names as long as all states stay apart. These are choices:
; the rules allow them and do not demand them.
(= (memory:close $m $rounds)
   (case $m
     (((memory:Memory $rules $prefix $defined $chosen $lines $live)
        (let* (($states (memory:states $m))
               ((memory:Closing $state $new $added)
                  (foldl-atom (memory:gaps $m) (memory:Closing (memory:start $m ()) () ()) $now $call
                    (memory:settle $rounds $states $now $call)))
               ((Frontier $how $sig $active (Pool $history $wait $all $drops)) $state)
               ($k (size-atom (memory:equations-of $rules $defined $chosen)))
               ((Trimmed $kept $ends) (memory:in-front $k $added $all $active))
               ($both (cl:append $chosen $new)))
          (memory:Memory $rules $prefix $defined $both $kept $ends)))
      ($other $other))))
(= (memory:settle $rounds $states (memory:Closing $state $new $added) $call)
   (let* (((Frontier (Rewriting $by) $sig $active $pool) $state)
          ($laws (map-atom $by $law (let (By $i $turn) $law $turn))))
     (if (gc:contains $states (check:normal $laws $call))
       (memory:Closing $state $new $added)
       (memory:choose $rounds $states (memory:Closing $state $new $added) $call
         (memory:candidates $laws $states $call)))))
(= (memory:choose $rounds $states $now $call $names)
   (if (== $names ()) $now
     (let* ((($n $rest) (decons-atom $names)) ($equation (quote (= $call $n)))
            ((memory:Closing $state $new $added) $now)
            ((Frontier $how $sig $active (Pool $history $wait $lines $drops)) $state))
       (case (memory:also $states $rounds $equation $state)
         (((memory:Apart $next)
            (memory:Closing $next (cl:append $new (cons-atom $equation ()))
                            (cl:append $added (cons-atom (size-atom $history) ()))))
          ($no (memory:choose $rounds $states $now $call $rest)))))))
; A state that the operation gives seldom comes first: an operation that
; can be undone gives none twice.
(= (memory:at $call $i $x)
   (let (Ok $new) (sp:edit $call (cons-atom $i ()) (index-atom $call $i) $x) $new))
(= (memory:places $call)
   (if (== (get-metatype $call) Expression) (range-atom 1 (size-atom $call)) ()))
(= (memory:candidates $laws $states $call)
   (let* (($given (foldl-atom (memory:places $call) () $all $i
                    (cl:append $all
                      (map-atom $states $x (check:normal $laws (memory:at $call $i $x))))))
          ($sorted (foldl-atom $states () $sorted $n
                     (memory:insert $n (size-atom (filter-atom $given $g (== $g $n))) $sorted))))
     (map-atom $sorted $entry (let ($n $k) $entry $n))))
(= (memory:insert $n $k $sorted)
   (if (== $sorted ()) (cons-atom ($n $k) ())
     (let (($m $j) $rest) (decons-atom $sorted)
       (if (< $k $j) (cons-atom ($n $k) $sorted)
         (cons-atom ($m $j) (memory:insert $n $k $rest))))))

; Why gaps stay. (memory:Forced CALL MERGES): each state in place of CALL
; makes two states equal. (memory:Open CALL): not shown.
(= (memory:forced $m $rounds)
   (let $states (memory:states $m)
     (map-atom (memory:gaps $m) $call
       (let $all (map-atom $states $n
                   (memory:merges $m () $states (quote (= $call $n)) $rounds))
         (if (foldl-atom $all True $ok $p
               (and $ok (case $p (((memory:Merges $s $t $proof) True) ($other False)))))
           (memory:Forced $call $all) (memory:Open $call))))))

; -------------------------------------------------- how few gaps can do
; A part of an operation's table: CALL, where the arguments at PLACES run
; through all states. If different arguments give different results, and k of
; the n states are never a result, then at most n - k of its calls have an
; answer. The others are gaps, in every finite memory for the RULES that
; keeps the states apart, whatever it chooses. Parts with the same places
; have no call in common.
;   (memory:AtLeast K PARTS)
;   (memory:Part CALL PLACES ANY MERGES NEVER)
;     ANY     two new constants for each place, which stand for any states
;     MERGES  for each place: equal results come from equal arguments
;     NEVER   each (memory:Never STATE MERGES): as a result it merges states
; New means that neither the RULES nor the names of the memory mention them.
(= (memory:used (memory:Memory $rules $prefix $defined $chosen $lines $live))
   (map-atom (memory:all-operations (memory:equations-of $rules $defined ())) $op (car-atom $op)))
(= (memory:any $m $places)
   (let $used (memory:used $m)
     (foldl-atom (range-atom 0 (* 2 (size-atom $places))) () $any $i
       (cl:append $any
         (cons-atom (memory:fresh memory:any $i (cl:append $any $used)) ())))))
(= (memory:fill $any $call $places $first)
   (foldl-atom (range-atom 0 (size-atom $places)) $call $t $j
     (memory:at $t (index-atom $places $j) (index-atom $any (+ $first (* 2 $j))))))
(= (memory:same-result $any $call $places)
   (let* (($l (memory:fill $any $call $places 0)) ($r (memory:fill $any $call $places 1))) (quote (= $l $r))))
(= (memory:result $any $call $places $u)
   (let $l (memory:fill $any $call $places 0) (quote (= $l $u))))
(= (memory:pair $any $j) ((index-atom $any (* 2 $j)) (index-atom $any (+ 1 (* 2 $j)))))
; The calls of a part.
(= (memory:part $call $places $states)
   (foldl-atom $places (cons-atom $call ()) $calls $i
     (foldl-atom $calls () $all $c
       (cl:append (map-atom $states $x (memory:at $c $i $x)) $all))))
(= (memory:unchosen (memory:Memory $rules $prefix $defined $chosen $lines $live) $rounds)
   (if (== $chosen ()) (memory:Memory $rules $prefix $defined $chosen $lines $live)
     (memory:complete $rules $prefix $defined () $rounds)))
(= (memory:examine $laws $free $states $call $places $rounds)
   (let* (($any (memory:any $free $places))
          ($merges (map-atom (range-atom 0 (size-atom $places)) $j
                     (memory:merges $free $any (memory:pair $any $j) (memory:same-result $any $call $places) $rounds))))
     (if (gc:contains (map-atom $merges $m (== (get-metatype $m) Expression)) False)
       (memory:Part $call $places $any $merges ())
       (let* (($given (map-atom (memory:part $call $places $states) $c (check:normal $laws $c)))
              ($never (foldl-atom $states () $found $u
                        (if (gc:contains $given $u) $found
                          (case (memory:merges $free $any $states (memory:result $any $call $places $u) $rounds)
                            (((memory:Merges $s $t $proof)
                               (cl:append $found (cons-atom (memory:Never $u (memory:Merges $s $t $proof)) ())))
                             ($open $found)))))))
         (memory:Part $call $places $any $merges $never)))))
(= (memory:count $n $parts)
   (foldl-atom $parts 0 $k $part
     (let (memory:Part $call $places $any $merges $never) $part
       (if (gc:contains (map-atom $merges $m (== (get-metatype $m) Expression)) False) $k
         (+ $k (+ (- (foldl-atom $places 1 $m $i (* $m $n)) $n) (size-atom $never)))))))
(= (memory:least $m $rounds)
   (case (memory:unchosen $m $rounds)
     (((memory:Memory $rules $prefix $defined $none $lines $live)
        (let* (($free (memory:Memory $rules $prefix $defined $none $lines $live))
               ($laws (memory:laws $m)) ($states (memory:states $m))
               ($n (size-atom $states))
               ($gaps (filter-atom (memory:gaps $m) $call (== (get-metatype $call) Expression)))
               ($heads (foldl-atom $gaps () $heads $call (memory:add $heads (car-atom $call))))
               ($best (foldl-atom $heads () $all $f
                        (let* (($mine (filter-atom $gaps $call (== $f (car-atom $call))))
                               ($each (memory:places (car-atom $mine)))
                               ($ways (memory:add (map-atom $each $i (cons-atom $i ())) $each)))
                          (cl:append $all
                            (foldl-atom $ways () $best $places
                              (let* (($calls (foldl-atom $mine () $seen $call
                                               (memory:add $seen (memory:corner $call $places $states))))
                                     ($parts (map-atom $calls $call
                                               (memory:examine $laws $free $states $call $places $rounds)))
                                     ($some (filter-atom $parts $part (> (memory:count $n (cons-atom $part ())) 0))))
                                (if (> (memory:count $n $some) (memory:count $n $best)) $some $best))))))))
          (memory:AtLeast (memory:count $n $best) $best)))
      ($open (memory:AtLeast 0 ())))))
(= (memory:corner $call $places $states)
   (foldl-atom $places $call $c $i (memory:at $c $i (index-atom $states 0))))

; --------------------------------------------- a memory without any gap
; (memory:Same PROOF)              the rules make S and T equal
; (memory:Total MEMORY)            it has no gap and keeps S and T apart
; (memory:Impossible PROOF MEMORY) none does; MEMORY keeps them apart, with
;                                  gaps, or is (memory:Undetermined WHY)
; A PROOF refutes the rules together with S and T being apart. The second
; kind may turn a one-sided inverse round, as finiteness allows.
(= (memory:question $rules $s $t)
   (let* (($own (memory:terms $rules)) ($l (memory:term $s)) ($r (memory:term $t))
          ($more (cons-atom (quote (= $l $r)) ())))
     (memory:Question (memory:signature (cl:append $own $more) ())
       (cl:append (memory:clauses $own) (cons-atom (memory:unequal $l $r) ())))))
(= (memory:refute $theory $claims $rounds)
   (case (gc:search rewriting gc:lightest $rounds $theory $claims)
     (((Refuted $lines) (memory:Refuted (memory:proof (size-atom $claims) () $lines)))
      ($open memory:Open))))
(= (memory:apart? $rules $s $t $prefix $rounds)
   (let (memory:Question $sig $claims) (memory:question $rules $s $t)
     (case (memory:keep $rules (quote ($s $t)) $prefix $rounds)
       (((memory:Memory $r $p $d $c $l $v)
          (let $m (memory:Memory $r $p $d $c $l $v)
            (if (== (memory:read $m $s) (memory:read $m $t))
              (case (memory:refute $sig $claims $rounds)
                (((memory:Refuted $proof) (memory:Same $proof))
                 ($open (memory:Undetermined $m))))
              (let $best (memory:close $m $rounds)
                (if (== (memory:gaps $best) ()) (memory:Total $best)
                  (memory:impossible $sig $claims $rounds $best))))))
        ((memory:Rejected $why) (memory:Rejected $why))
        ($open (memory:impossible $sig $claims $rounds $open))))))
(= (memory:impossible $sig $claims $rounds $best)
   (case (memory:refute (Finite $sig) $claims $rounds)
     (((memory:Refuted $proof)
        (if (== Accepted (check:refutation $sig $claims $proof))
          (memory:Same $proof) (memory:Impossible $proof $best)))
      ($open (memory:Undetermined $best)))))

; ------------------------------------------------------------- receiving
; Definitions only add names: each name is new, stands for one call, and
; the call is on earlier names. Choices are about calls on names.
(= (memory:on-names $names $call)
   (if (== (get-metatype $call) Expression)
     (foldl-atom (cdr-atom $call) (not (gc:contains $names (car-atom $call))) $ok $a
       (and $ok (gc:contains $names $a)))
     (not (gc:contains $names $call))))
(= (memory:defines $taken $defined)
   (foldl-atom $defined () $names $e
     (case $e
       (((= $call $n)
          (if (== $names memory:Bad) memory:Bad
            (if (and (and (== (get-metatype $n) Symbol) (memory:on-names $names $call))
                     (not (or (gc:contains $taken $n) (gc:contains $names $n))))
              (cl:append $names (cons-atom $n ())) memory:Bad)))
        ($bad memory:Bad)))))
(= (memory:chooses $names $chosen)
   (foldl-atom $chosen True $ok $e
     (case $e
       (((= $call $n) (and $ok (and (memory:on-names $names $call) (gc:contains $names $n))))
        ($bad False)))))
; What is received may have any form. It is refused unless it has the form of
; its kind of answer, and only then is its content checked.
;   memory:Anything            any term
;   memory:Natural             a natural number
;   memory:Symbol              a symbol
;   memory:Call                a symbol, or an expression that begins with one
;   (memory:List FORM)         a list whose elements have FORM
;   (memory:Form HEAD FORMS)   HEAD followed by one term for each of FORMS
;   (memory:Either FORMS)      one of FORMS
(= (memory:fits memory:Anything $x) True)
(= (memory:fits memory:Natural $x) (cl:arity $x))
(= (memory:fits memory:Symbol $x) (== (get-metatype $x) Symbol))
(= (memory:fits memory:Call $x)
   (if (== (get-metatype $x) Expression)
     (if (== $x ()) False (let $head (car-atom $x) (== (get-metatype $head) Symbol)))
     (== (get-metatype $x) Symbol)))
(= (memory:fits (memory:List $form) $x)
   (if (== (get-metatype $x) Expression)
     (foldl-atom $x True $ok $e (if $ok (memory:fits $form $e) False)) False))
(= (memory:fits (memory:Form $head $forms) $x)
   (if (== (get-metatype $x) Expression)
     (if (== (size-atom $x) (+ 1 (size-atom $forms)))
       (if (== (car-atom $x) $head)
         (let $args (cdr-atom $x)
           (foldl-atom (range-atom 0 (size-atom $forms)) True $ok $i
             (if $ok (let* (($f (index-atom $forms $i)) ($a (index-atom $args $i))) (memory:fits $f $a))
               False)))
         False)
       False)
     False))
(= (memory:fits (memory:Either $forms) $x)
   (foldl-atom $forms False $ok $form (if $ok True (memory:fits $form $x))))
(= (memory:rules-form) (memory:List (memory:Form = (memory:Anything memory:Anything))))
(= (memory:memory-form)
   (memory:Form memory:Memory
     (memory:Anything memory:Anything
      (memory:List (memory:Form = (memory:Call memory:Symbol)))
      (memory:List (memory:Form = (memory:Call memory:Symbol)))
      memory:Anything (memory:List memory:Natural))))
(= (memory:forced-form)
   (memory:List (memory:Either ((memory:Form memory:Forced (memory:Anything (memory:List memory:Anything)))
                                (memory:Form memory:Open (memory:Anything))))))
(= (memory:least-form)
   (memory:Form memory:AtLeast
     (memory:Natural
      (memory:List (memory:Form memory:Part
        (memory:Call (memory:List memory:Natural) (memory:List memory:Symbol) (memory:List memory:Anything)
         (memory:List (memory:Form memory:Never (memory:Anything memory:Anything)))))))))
(= (memory:apart-form)
   (memory:Either ((memory:Form memory:Same (memory:Anything))
                   (memory:Form memory:Impossible (memory:Anything memory:Anything))
                   (memory:Form memory:Total (memory:Anything)))))
; Rules are the receiver's own. What is received must be closed, apart from
; the rules inside a memory, which memory:check compares with the given ones.
(= (memory:given $rules)
   (let $form (memory:rules-form) (memory:fits $form $rules)))
(= (memory:received $form $x)
   (if (sp:closed $x) (memory:fits $form $x) False))
; No reply, or an error, counts as a refusal.
(= (memory:one $replies $else)
   (case $replies ((((Error $what $why)) $else) (($reply) $reply) ($none $else))))
; Accept a memory for these RULES: (memory:Keeps STATES GAPS CHOSEN).
(= (memory:check $rules $m)
   (memory:one (answers:values (reify (memory:verdict $rules $m))) (memory:Rejected format)))
(= (memory:verdict $rules $m)
   (let $form (memory:memory-form)
     (if (if (memory:given $rules) (memory:fits $form $m) False)
       (let* (((memory:Memory $own $prefix $defined $chosen $lines $live) $m)
              ($given (memory:terms $rules)))
         (if (not (sp:closed ($defined $chosen $lines $live))) (memory:Rejected format)
         (if (not (== (scope:generalize $given) (scope:generalize $own))) (memory:Rejected rules)
           (let $names (memory:defines (map-atom (memory:all-operations $given) $op (car-atom $op)) $defined)
             (if (== $names memory:Bad) (memory:Rejected definitions)
               (if (not (memory:chooses $names $chosen)) (memory:Rejected choices)
                 (let $equations (memory:equations-of $given $defined $chosen)
                   (case (check:decides (memory:signature $equations $names)
                           (memory:clauses $equations) $lines $live)
                     (((Laws $laws) (memory:Keeps (memory:states $m) (memory:gaps $m) $chosen))
                      ((Rejected $why) (memory:Rejected $why)))))))))))
       (memory:Rejected format))))
(= (memory:check-forced $rules $m $answer)
   (memory:one (answers:values (reify (memory:forced-holds $rules $m $answer))) False))
(= (memory:check-least $rules $m $answer)
   (memory:one (answers:values (reify (memory:least-holds $rules $m $answer))) False))
(= (memory:check-apart $rules $s $t $answer)
   (memory:one (answers:values (reify (memory:apart-holds $rules $s $t $answer))) False))
(= (memory:forced-holds $rules $m $answer)
   (let $form (memory:forced-form)
     (if (memory:received $form $answer)
       (case (memory:check $rules $m)
         (((memory:Keeps $states $gaps $chosen)
            (if (== $gaps (map-atom $answer $entry
                            (case $entry (((memory:Forced $call $all) $call) ((memory:Open $call) $call)))))
              (foldl-atom $answer True $ok $entry
                (if $ok
                  (case $entry
                    (((memory:Forced $call $all)
                       (if (== (size-atom $all) (size-atom $states))
                         (foldl-atom (range-atom 0 (size-atom $states)) True $fine $i
                           (if $fine
                             (let* (($n (index-atom $states $i)) ($equation (quote (= $call $n))))
                               (memory:check-merge $m () $states $equation (index-atom $all $i)))
                             False))
                         False))
                     ($open True)))
                  False))
              False))
          ($bad False)))
       False)))
(= (memory:check-merge $m $new $watched $equation $merges)
   (case $merges
     (((memory:Merges $s $t $proof)
        (and (and (not (== $s $t)) (and (gc:contains $watched $s) (gc:contains $watched $t)))
             (memory:check-merges $m $new $equation $s $t $proof)))
      ($open False))))
(= (memory:least-holds $rules $m $answer)
   (let $form (memory:least-form)
     (if (memory:received $form $answer)
       (case (memory:check $rules $m)
         (((memory:Keeps $states $gaps $chosen)
            (let* (((memory:AtLeast $k $parts) $answer)
                   ((memory:Memory $own $prefix $defined $c $l $v) $m)
                   ($free (memory:Memory $own $prefix $defined () () ())))
              (if (foldl-atom $parts True $ok $part (if $ok (memory:check-part $free $states $part) False))
                (if (memory:separate $parts $states ())
                  (== $k (memory:count (size-atom $states) $parts)) False)
                False)))
          ($bad False)))
       False)))
; The parts have no call in common: for one operation the same places, and
; different other arguments.
(= (memory:separate $parts $states $seen)
   (if (== $parts ()) True
     (let* (((memory:Part $call $places $any $merges $never) (car-atom $parts))
            ($f (car-atom $call)) ($corner (memory:corner $call $places $states)))
       (and (foldl-atom $seen True $ok $entry
              (let ($g $others $other) $entry
                (and $ok (or (not (== $f $g)) (and (== $places $others) (not (== $corner $other)))))))
            (memory:separate (cdr-atom $parts) $states (cons-atom ($f $places $corner) $seen))))))
(= (memory:different $xs)
   (== (size-atom $xs) (size-atom (foldl-atom $xs () $seen $x (memory:add $seen $x)))))
; Are ANY two constants for each of K places, all of them different and new?
(= (memory:new $m $any $k)
   (let $used (memory:used $m)
     (foldl-atom $any (and (memory:different $any) (== (size-atom $any) (* 2 $k))) $ok $c
       (and $ok (and (== (get-metatype $c) Symbol) (not (gc:contains $used $c)))))))
(= (memory:check-part $free $states (memory:Part $call $places $any $merges $never))
   (let* (($all (memory:places $call)) ($k (size-atom $places)))
     (if (and (and (and (memory:on-names $states $call) (memory:different $places))
                   (and (> $k 0) (== $k (size-atom $merges))))
              (and (memory:new $free $any $k)
                   (foldl-atom $places True $ok $i (and $ok (gc:contains $all $i)))))
       (if (foldl-atom (range-atom 0 $k) True $ok $j
             (if $ok (memory:check-merge $free $any (memory:pair $any $j)
                       (memory:same-result $any $call $places) (index-atom $merges $j))
               False))
         (if (memory:different (map-atom $never $entry (let (memory:Never $u $why) $entry $u)))
           (foldl-atom $never True $ok $entry
             (if $ok
               (let (memory:Never $u $why) $entry
                 (if (gc:contains $states $u)
                   (memory:check-merge $free $any $states (memory:result $any $call $places $u) $why)
                   False))
               False))
           False)
         False)
       False)))
; Is M a memory for the RULES that has different states for S and T?
(= (memory:keeps-apart $rules $m $s $t)
   (case (memory:check $rules $m)
     (((memory:Keeps $states $gaps $chosen)
        (let* (($a (memory:read $m $s)) ($b (memory:read $m $t)))
          (and (not (== $a $b))
               (and (gc:contains $states $a) (gc:contains $states $b)))))
      ($bad False))))
(= (memory:apart-holds $rules $s $t $answer)
   (let $form (memory:apart-form)
     (if (if (memory:given $rules) (memory:fits $form $answer) False)
       (let (memory:Question $sig $claims) (memory:question $rules $s $t)
         (case $answer
           (((memory:Same $proof)
              (if (sp:closed $proof) (== Accepted (check:refutation $sig $claims $proof)) False))
            ((memory:Impossible $proof $best)
               (if (if (sp:closed $proof)
                     (== Accepted (check:refutation (Finite $sig) $claims $proof)) False)
                 (case $best (((memory:Undetermined $why) True) ($m (memory:keeps-apart $rules $m $s $t))))
                 False))
            ((memory:Total $m) (if (memory:keeps-apart $rules $m $s $t) (== (memory:gaps $m) ()) False)))))
       False)))
