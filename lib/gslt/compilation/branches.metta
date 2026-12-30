; A closed negative question can still call an open subgoal. Test the
; declared modes by induction on a successful derivation. Only a
; captured input, or a captured result of an earlier closed call,
; determines a formal. Opening a binder or testing a value supplies no
; additional formal. The check is sufficient, never a restriction on a
; source program. Failing it retains all alternatives and late tests.
(= (branch:known $vars $known $fields)
   (gslt:all-member (gslt:shared-names $vars (gslt:names-list $fields)) $known))
(= (branch:flow $ports $vars $known LNil) (Known $known))
(= (branch:flow $ports $vars $known (LCons $p $ps))
   (case $p
     (((judgment $j $args)
       (let (LCons (Positions $in $out) LNil) (gslt:str-map-get $ports $j)
         (if (branch:known $vars $known (gslt:select-ports $in $args))
             (branch:flow $ports $vars (gslt:append $known
               (gslt:collect-fields inhabitant:captured (gslt:select-ports $out $args))) $ps)
             none)))
      ((opening $hint $type $inside) (branch:flow $ports $vars $known (gslt:append $inside $ps)))
      ((absent (judgment $_ $args))
       (if (branch:known $vars $known $args) (branch:flow $ports $vars $known $ps) none))
      ((proving "/=" $_0 $_1 $_2 $_3) (branch:flow $ports $vars $known $ps))
      ($other none))))
(= (branch:flow-rules $ports LNil $mode) $mode)
(= (branch:flow-rules $ports (LCons (dinference $rule $context $body (judgment $j $args)) $rest) $mode)
   (let* (((LCons (Positions $in $out) LNil) (gslt:str-map-get $ports $j))
          ($inputs (gslt:select-ports $in $args))
          ($given (gslt:collect-fields inhabitant:captured $inputs))
          ($vars (gslt:inference-names $context)))
     (case (branch:flow $ports $vars $given $body)
       (((Known $known)
         (if (and (branch:known $vars $given $inputs)
                  (branch:known $vars $known (gslt:select-ports $out $args)))
             (let $project (case $body
                (((LCons (proving "/=" $_0 $_1 $_2 $_3) (LCons $_4 $_5)) supplied)
                 ($other $mode)))
               (branch:flow-rules $ports $rest $project))
             open))
        (none open)))))
(= (branch:mode $first $ports $ordinary $items $goals)
   (if (== $first none)
       (branch:flow-rules (gslt:str-map-build (inhabitant:positions $ports)) $ordinary closed)
       (if (or (allowance:used $ports)
               (not (== ((gslt:items-of-kind registry $items)
                         (gslt:items-of-kind entry-contract $items)) (LNil LNil))))
           open
           (if (branch:plain-clauses $first $goals) plain open))))

; In a first-answer search the caller's requested outputs wait in
; choose. Each read starts with fresh slots, so a first-order clause
; can match those slots directly. Retain the single binder of the
; request protocol, but no field has to depend on it when every
; premise is another such call over variables and constructors.
(= (branch:tree $term)
   (case $term
     (((token $name) (str:starts-with $name "$"))
      ((form (LCons (token $head) $args))
       (and (str:starts-with $head "\"") (gslt:all-fields branch:tree $args)))
      ($_ False))))
(= (branch:plain-calls $first LNil) True)
(= (branch:plain-calls $first (LCons $call $rest))
   (case $call
     (((form (LCons (token $j) $args))
       (if (and (gslt:first-at $first $j) (gslt:all-fields branch:tree $args))
           (branch:plain-calls $first $rest) False))
      ($_ False))))
(= (branch:plain-clauses $first LNil) True)
(= (branch:plain-clauses $first (LCons (GoalClause $_ $_1 $head $calls) $rest))
   (if (branch:plain-calls $first (LCons $head $calls))
       (branch:plain-clauses $first $rest) False))
(= (branch:plain-request $call)
   (gslt:binder-form (gslt:local-prefix "scope" (gslt:step-tokens $call LNil)) (gslt:step-call $call)))
(= (branch:plain-body LNil) LNil)
(= (branch:plain-body (LCons $call $rest))
   (LCons (FirstCall (branch:plain-request $call)) (branch:plain-body $rest)))

; A separate arity of goal asks for exactly the declared input ports.
; Wait for that input to close. Its receiver introduces a private result
; slot for each declared output, then applies the caller's continuation
; to the slots in that same order. No result or caller is captured by
; the receiver. The original, possibly open goal stays relational.
(= (branch:result-binders $stem LNil $body) $body)
(= (branch:result-binders $stem (LCons $_ $tail) $body)
   (gslt:format "({}slot{}. {})" $stem (gslt:length $tail) (branch:result-binders $stem $tail $body)))
(= (branch:results $stem LNil) "")
(= (branch:results $stem (LCons $_ $tail))
   (gslt:format " {}slot{}{}" $stem (gslt:length $tail) (branch:results $stem $tail)))
(= (branch:project $prefix $j $op $in $out $tail)
   (let* (($stem (gslt:local-prefix "provide" (LCons $op LNil)))
          ($fields (gslt:entry-fields (gslt:length $in)))
          ($inputs (gslt:format "({}{})" $op $fields))
          ($slots (branch:results $stem $out))
          ($reply (if (== $out LNil) (str:concat $stem "reply") (gslt:format "(@apply {}reply{})" $stem $slots)))
          ($clause (gslt:format "(clauses (take (provided {}actual {}reply)) (check (= {}actual {})) (make (run supplied (under ({}env. ({}{}{})) (@ (done {}))))))"
                       $stem $stem $stem $inputs $stem $op $fields $slots $reply))
          ($name (gslt:written (gslt:format "{}supply.{}" $prefix $j)))
          ($line (gslt:format "(transform {} (take (goal {} returns $k)) (make (provided {} $k) (await ({}actual. ({}reply. {})))))"
                       $name $inputs $inputs $stem $stem (branch:result-binders $stem $out $clause))))
     (LCons (token $line) $tail)))

; A proved input test may move before a recursive call. In a relational
; goal a later premise may bind the argument, so put the test on the
; return path instead. The closure shares the remainder of the rule.
(= (branch:supplied)
   (gslt:tuple-list (
     ("supply-done" "(take (run supplied (done $k))) (make (* $k))")
     ("supply-call" "(take (run supplied (under $p $k))) (make (try $which supplied direct (under $p $k)))")
     ("late" "(take (run normal (test-inputs $a $b $p $k))) (make (run normal (* (@apply $p (@ (require-apart $a $b $k))))))")
     ("early" "(take (run supplied (test-inputs $a $b $p $k))) (make (run supplied (require-apart $a $b (@apply $p $k))))")
     ("early-scan" "(take (run (scan $r $path $rp $s) (test-inputs $a $b $p $k))) (make (run (scan $r $path $rp $s) (require-apart $a $b (@apply $p $k))))")
     ("supply-guard" (branch:start "supplied" "supplied"))
   )))

; A search whose inputs are closed may discriminate one of them
; before enumerating alternatives. A key consists of a rigid operation
; and its arity. Flexible heads and splices stay in every bucket, in
; the same relative order as the declarations. Every selected clause
; still checks the entire pattern. No tag is inspected on an open call.
(= (branch:heads LNil) LNil)
(= (branch:heads (LCons (GoalClause $name $_ (form (LCons $_j $args)) $_ps) $more))
   (LCons ($name $args) (branch:heads $more)))
(= (branch:rigid $field)
   (case $field
     (((form (LCons (token $name) $args))
       (if (and (str:starts-with $name "\"") (not (gslt:member "@rest" (gslt:step-tokens $field LNil))))
           (Rigid $name (gslt:length $args)) none))
      ($_ none))))
(= (branch:column $heads $n LNil) (Column 0 LNil LNil))
(= (branch:column $heads $n (LCons $name $names))
   (let* (((Column $count $keys $labels) (branch:column $heads $n $names))
          ($key (case (gslt:str-map-get $heads $name)
                 (((LCons $fields LNil)
                   (let ($_ (LCons $term $_rest)) (gslt:cut $n $fields) (branch:rigid $term)))
                  ($other none))))
          ($members (LCons ($key $name) $labels)))
     (if (== $key none) (Column $count $keys $members)
         (Column (+ $count 1) (if (gslt:member $key $keys) $keys (LCons $key $keys)) $members))))
(= (branch:best $heads $labels $i LNil $best) $best)
(= (branch:best $heads $labels $i (LCons $_ $rest) (FieldIndex $n $score $old $members))
   (let* (((Column $count $keys $group) (branch:column $heads $i $labels))
          ($prefer (or (> $count $score) (and (== $score $count) (> (gslt:length $keys) (gslt:length $old)))))
          ($next (if $prefer (FieldIndex $i $count $keys $group) (FieldIndex $n $score $old $members))))
     (branch:best $heads $labels (+ $i 1) $rest $next)))
(= (branch:candidates $key LNil) LNil)
(= (branch:candidates $key (LCons ($shape $label) $rows))
   (let $tail (branch:candidates $key $rows)
     (if (or (== $shape none) (== $shape $key)) (LCons $label $tail) $tail)))
(= (branch:bucket $id $pattern)
   (gslt:format "(pick (by {} {}) $root $path $stack $call)" (repr $id) $pattern))
(= (branch:lookup $id $pattern $suffix $group $conditions)
   (let* (($asked (branch:bucket $id $pattern))
          ($alternatives (gslt:alternatives $group))
          ($name (gslt:written (gslt:format "{}.{}" $id $suffix)))
          ($line (gslt:format "(transform {} (take {}){} (make (pick {} $root $path $stack $call)))"
                   $name $asked $conditions $alternatives)))
     (token $line)))
(= (branch:buckets $id $rows LNil $conditions)
   (LCons (branch:lookup $id "$argument" "else" (branch:candidates none $rows) $conditions) LNil))
(= (branch:buckets $id $rows (LCons (Rigid $head $arity) $rest) $conditions)
   (let* (($vars (gslt:generic-arguments 0 (gslt:range-from 0 $arity)))
          ($field (gslt:format "(e. ({}{}))" $head $vars))
          ($others (gslt:format "{} (absent {})" $conditions (branch:bucket $id $field)))
          ($choices (branch:candidates (Rigid $head $arity) $rows)))
     (LCons (branch:lookup $id $field (gslt:length $rest) $choices "")
            (branch:buckets $id $rows $rest $others))))
; Compute each discriminant once. The offer and the per-clause
; complementary tests must use the very same partition.
(= (branch:partitions $heads $labels $live LNil) LNil)
(= (branch:partitions $heads $labels $live (LCons (JudgmentPorts $j $_ $in $_1 $_2) $ports))
   (let* (((form (LCons (token $key) LNil)) (gslt:premise-call (form (LCons (token $j) LNil))))
          ($tail (branch:partitions $heads $labels $live $ports))
          ($names (gslt:str-map-get $labels $key))
          ($n (gslt:length $names)))
     (if (or (< $n 3) (== (gslt:str-map-get $live $key) LNil)) $tail
       (let (FieldIndex $i $count $keys $rows)
              (branch:best $heads $names 0 $in (FieldIndex 0 0 LNil LNil))
         (if (< (* 2 $count) $n) $tail
             (LCons ($key (FieldIndex $i $count $keys $rows)) $tail))))))
(= (branch:indices $flow $ports $live $goals)
   (if (or (== $flow open) (== $flow plain)) none
       (let* (($heads (gslt:str-map-build (branch:heads $goals)))
              ($labels (gslt:str-map-build (gslt:goal-labels $goals))))
         (gslt:str-map-build (branch:partitions $heads $labels $live $ports)))))
(= (branch:index $table $key)
   (if (== $table none) LNil (gslt:str-map-get $table $key)))
(= (branch:options $id $partition $labels)
   (case $partition
     ((LNil (Options (gslt:alternatives $labels) LNil))
      ((LCons (FieldIndex $i $n $keys $rows) LNil)
       (Options (gslt:format "(by {} (e. (@apply $arg{} e)))" (repr $id) $i)
                (branch:buckets $id $rows $keys ""))))))

; A fresh variable applied to the ambient binder abstracts any field.
; Distinct variables can all do so independently. For a selected rigid
; operation, its tag and arity have already been checked on entering
; that bucket. Repeated variables, inner binders and deeper patterns
; still need a separate mismatch test.
(= (branch:free-fields $e $seen LNil) True)
(= (branch:free-fields $e $seen (LCons $v $rest))
   (case $v
     (((form (LCons (token "@apply") (LCons (token $x) (LCons (token $e) LNil))))
       (if (and (str:starts-with $x "$") (not (gslt:member $x $seen)))
           (branch:free-fields $e (LCons $x $seen) $rest) False))
      ($other False))))
(= (branch:unrestricted $flow $index $label $head)
   (if (or (== $flow open) (== $flow plain)) False
       (case $head
         (((Under (form (LCons (token $binder) (LCons (form (LCons $_ $args)) LNil))))
           (let $e (str:char-slice $binder 0 (- (str:char-length $binder) 1))
             (if (branch:free-fields $e LNil $args) True
               (case $index
                 ((LNil False)
                  ((LCons (FieldIndex $i $_n $_keys $rows) LNil)
                   (let ($before (LCons $field $after)) (gslt:cut $i $args)
                     (case (branch:rigid $field)
                       ((none False)
                        ($key (if (gslt:member ($key $label) $rows)
                                  (let (form (LCons $_head $ports)) $field
                                    (branch:free-fields $e LNil
                                      (gslt:append $before (gslt:append $ports $after))))
                                  False)))))))))))
          ($other False)))))

; A clause returns a tuple under the same ambient binder as its call.
; When its last premise returns exactly that tuple, the two intermediate
; equalities can be eliminated if every component is a different local
; that occurs only at the two output sites. Other uses, even repeated
; occurrences within one field, keep both equalities.
(= (branch:twice $x LNil $n) (== $n 2))
(= (branch:twice $x (LCons $y $ys) $n)
   (if (> $n 2) False (branch:twice $x $ys (if (== $x $y) (+ $n 1) $n))))
(= (branch:outputs $source $e LNil $seen) True)
(= (branch:outputs $source $e (LCons $output $others) $seen)
   (case $output
     (((form (LCons (token "@apply") (LCons (token $x) (LCons (token $e) LNil))))
       (if (and (str:starts-with $x "$") (and (not (gslt:member $x $seen)) (branch:twice $x $source 0)))
           (branch:outputs $source $e $others (LCons $x $seen)) False))
      ($_ False))))

(= (branch:tail $source LNil) LNil)
(= (branch:tail $source (LCons $first $later))
   (let $whole (LCons $first $later)
     (case $whole
       (((LCons (Under (form (LCons (token $e) (LCons (form $question) LNil))))
          (LCons (Return $want $got) (LCons (Return $want $final) LNil)))
         (case ($want $got $final)
           ((((form (LCons (token $e) (LCons (form (LCons (token "values") $outputs)) LNil)))
              (form (LCons (token $e) (LCons (form (LCons (token "values") $slots)) LNil)))
              (form (LCons (token $e) (LCons (form (LCons (token "values") $caller)) LNil))))
             (let* (($size (gslt:length $outputs)) ($fixed (- (gslt:length $question) $size)))
               (if (and (> $fixed 0) (and (== $size (gslt:length $caller)) (== $size (gslt:length $slots))))
                   (let ($in $out) (gslt:cut $fixed $question)
                     (if (and (== $out $slots)
                              (branch:outputs $source (str:char-slice $e 0 (- (str:char-length $e) 1)) $outputs LNil))
                         (LCons (Under (form (LCons (token $e) (LCons (form (gslt:append $in $caller)) LNil)))) LNil)
                         $whole))
                   $whole)))
            ($_ $whole))))
        ($_ (LCons $first (branch:tail $source $later)))))))

; A positive call with several clauses can have one identical first
; premise. Ask once and let the continuation contain every source rule
; that could use that answer. Only callers outside an observer's address
; space may share one entry. A scan still chooses its original labels.
(= (branch:parameters LNil) LNil)
(= (branch:parameters (LCons $v $more))
   (let $tail (branch:parameters $more)
     (if (str:starts-with $v "$") (LCons $v $tail) $tail)))

; A comparison of supplied inputs may precede the recursive call.
; A comparison mentioning an answer or a local witness must still
; wait for its producer. The head pattern contains fresh output slots
; in place of the variables that the rule will return.
(= (branch:guards $given $exit LNil) LNil)
(= (branch:guards $given $exit (LCons $p $ps))
   (case $p
     (((form (LCons (token "check") (LCons (form (LCons (token "apart")
               (LCons $a (LCons $b LNil)))) LNil)))
       (let $need (branch:parameters (gslt:step-tokens $p LNil))
         (if (and (not (== $ps LNil)) (gslt:all-member $need $given))
             (LCons (ReadyApart $a $b $exit) (branch:guards $given $exit $ps))
             (LCons $p $ps))))
      ($other (LCons $p $ps)))))
(= (branch:common $head $calls)
   (case $calls
     (((LCons (Under (form (LCons (token $e) (LCons (form $question) LNil))))
        (LCons (Return $want (form (LCons (token $e) (LCons (form (LCons (token "values") $slots)) LNil)))) $rest))
       (let* (($n (gslt:length $slots)) ($m (- (gslt:length $question) $n)))
         (if (and (> $n 0) (> $m 0))
             (let* ((($fields $outputs) (gslt:cut $m $question))
                    ($use (branch:parameters (gslt:step-tokens (form $fields) LNil)))
                    ($tokens (gslt:step-tokens $head LNil)))
               (if (and (== $outputs $slots)
                    (and (not (gslt:member "@rest" $tokens))
                         (gslt:all-member $use $tokens)))
                   (some (repr (Group $head $e $fields $n))) none))
             none)))
      ($_ none))))
; A negative question starts closed. At a recursive call made by
; the root clause itself, with no sibling or pending choice, its only
; job is to establish the smaller question. The caller and its binding
; frame stay outside. Require all ports to be inputs and all variables
; of the new question to come from the old one.
(= (branch:recursive (Search $prefix $roots $live $flow $indices) $arities (form (LCons (token $j) $args)) $calls)
   (case $calls
     (((LCons (form (LCons (token $j) $next)) LNil)
       (if (and (gslt:member $j $roots)
                (== (gslt:str-map-get $arities $j) (LCons (gslt:length $args) LNil)))
           (gslt:all-member (branch:parameters (gslt:step-tokens (form $next) LNil))
                            (gslt:step-tokens (form $args) LNil)) False))
      ($_ False))))
(= (branch:progress $prefix $tests $tail)
   (gslt:step-lines $prefix (gslt:tuple-list (
     ("again" "(take (tail-call $t $o (scan (root $g $c $k) (decision (z. (chosen $t z)) (z. z)) end nil) (under $q (@ (found))))) (make (restart (root $q $c $k) end nil))")
     ("later" (gslt:format "(take (tail-call $t $o $o $q)) (absent (tail-call $t $o (scan (root $g $c $k) (decision (z. (chosen $t z)) (z. z)) end nil) (under $p (@ (found))))) {}(make (run $o $q))"
                (if $tests "(absent (tail-call $t $o (scan (probe $g1 $p1 $r1 $path1 $s1 $k1 $after1 $fall1) (decision (z. (chosen $t z)) (z. z)) end nil) (under $q1 (@ (proved))))) " "")))
   )) (if $tests (gslt:step-lines $prefix (gslt:tuple-list (
     ("probe-again" "(take (tail-call $t $o (scan (probe $g $p $r $path $s $k $after $fall) (decision (z. (chosen $t z)) (z. z)) end nil) (under $q (@ (proved))))) (make (restart (probe $q $p $r $path $s $k $after $fall) end nil))")
   )) $tail) $tail)))
; A first premise which receives only values and returns no fields
; cannot bind a later premise. Its complete failure can skip the rule
; immediately. A success with alternatives must keep those alternatives,
; even if all their outputs would be identical. Their source labels and
; charges can differ.
(= (branch:test (Search $prefix $roots $live $flow $indices) $arities $j $calls)
   (if (or (== $flow open) (== (gslt:str-map-get $live $j) LNil)) False
       (case $calls
         (((LCons (Under (form (LCons (token $e) (LCons (form (LCons (token $op) $args)) LNil)))) $rest)
           (and (not (== $op $j)) (and (gslt:member $op $roots)
                                    (== (gslt:str-map-get $arities $op) (LCons (gslt:length $args) LNil)))))
          ($other False)))))
; A nested scan keeps the original input p and the current tail call g.
; A first proof with no pending siblings can use the closed passed marker.
; Otherwise saw replays a proof and inside retries its siblings in order.
; Both keep the choice trail, never the caller's live result variables.
(= (branch:tests $prefix $tail)
   (gslt:step-lines $prefix (gslt:tuple-list (
     ("probe-open" "(take (test-call normal direct $entry $p $k)) (make (run normal (under $p $k)))")
     ("probe-given" "(take (test-call supplied direct $entry $p $k)) (make (run supplied (under $p $k)))")
     ("probe" "(take (test-call (scan $r $path end $s) (jump $skip) $entry $p $k)) (make (restart (probe $p $p $r $path $s $k end (early $skip $entry)) end nil))")
     ("probe-enter" "(take (restart (probe $g $p $r $path $s $k $after $fall) $rp $cs)) (make (run (scan (probe $g $p $r $path $s $k $after $fall) (z. z) $rp $cs) (under $g (@ (proved)))))")
     ("probe-skip" "(take (failed (scan (probe $g $p $r $path $s $k end (early $skip $entry)) $trace end nil))) (make (@apply $skip $entry))")
     ("probe-no" "(take (failed (scan (probe $g $p $r $path $s $k end retry) $trace end nil))) (make (failed (scan $r $path end $s)))")
     ("probe-single" "(take (run (scan (probe $g $p $r $path $s $k end (early $skip $entry)) $trace end nil) (proved))) (make (run (scan $r (decision (x. (passed $p x)) $path) end $s) (* $k)))")
     ("probe-yes" "(take (run (scan (probe $g $p $r $path $s $k $after retry) $trace end nil) (proved))) (make (run (scan $r (decision (x. (saw $p $g $trace x)) $path) $after $s) (* $k)))")
     ("probe-more" "(take (run (scan (probe $g $p $r $path $s $k end $fall) $trace end (push $choice $cs)) (proved))) (make (run (scan $r (decision (x. (saw $p $g $trace x)) $path) end (push (frame $path (inside $p $g $choice $cs)) $s)) (* $k)))")
     ("probe-next" "(take (test-call (scan $r $path (others (inside $p $g (frame $past $more) $cs)) $s) direct $entry $p $k)) (make (rewind (probe $g $p $r $path $s $k end retry) $past (others $more) $cs))")
     ("probe-repeat" "(take (test-call (scan $r $path (saw $p $g $trace $after) $s) direct $entry $p $k)) (make (rewind (probe $g $p $r $path $s $k $after retry) $trace end nil))")
     ("passed" "(take (test-call (scan $r $path (passed $p $tail) $s) direct $entry $p $k)) (make (run (scan $r (decision (x. (passed $p x)) $path) $tail $s) (* $k)))")
   )) $tail))
(= (branch:next $method $label $frame $skip $entry $calls $k)
   (if (== $method test)
       (let (LCons (Under $p) $later) $calls
         (form (LCons (token "test-call") (LCons $frame (LCons $skip (LCons $entry
                    (LCons $p (LCons (gslt:goal-chain $later $k) LNil))))))))
       (let $result (gslt:unary-form "*" (gslt:goal-chain $calls $k))
         (if $method
             (form (LCons (token "tail-call") (LCons $label (LCons $frame (LCons $frame (LCons $result LNil))))))
             (gslt:binary-form "run" $frame $result)))))


(= (branch:prepare $normalize $arities $layer $live LNil) (Alternatives LNil LNil False False))
(= (branch:prepare $normalize $arities $layer $live (LCons (GoalClause $name $formals $head $calls) $rest))
   (let* (((form (LCons (token $j) $headArguments)) $head)
          ((Body (Under $pattern) $body) (gslt:close-goal none $normalize $arities $layer $formals $head $calls))
          ($tokens (gslt:step-tokens (form (LCons $head $calls)) LNil))
          ((Search $_0 $_1 $_2 $flow $_3) $layer)
          ($short (branch:tail $tokens $body))
          ($ps (if (== $flow supplied)
                   (branch:guards (gslt:step-tokens $pattern LNil) (gslt:local-prefix "exit" $tokens) $short)
                   $short))
          ($tag (if (== (gslt:str-map-get $live $j) LNil) (branch:common $pattern $ps) none))
          ($recur (branch:recursive $layer $arities $head $calls))
          ($test (if $recur False (branch:test $layer $arities $j $ps)))
          ((Alternatives $ids $ways $later $other-tests) (branch:prepare $normalize $arities $layer $live $rest)))
     (Alternatives (case $tag ((none $ids) ((some $id) (LCons ($id $name) $ids))))
       (LCons (Alternative $tag $j $name $formals $pattern $ps (if $test test $recur)) $ways)
       (or $recur $later) (or $test $other-tests))))

(= (branch:share $prefix $entry $name $formals $head (LCons (Under $q) (LCons (Return $want $got) $calls)) $tail)
   (let* (($local (gslt:local-prefix "dispatch" $formals))
          ($resume (gslt:format "${}k" $local))
          ($root (gslt:format "{}join.{}" $prefix $entry))
          ($key (repr $root))
          ($subject (gslt:transform-text $head))
          ($body (gslt:transform-text (gslt:goal-chain $calls (token $resume))))
          ($take (gslt:format "(take (run ${}role (dispatch {} {} ${}value {})))" $local $key $subject $local $resume))
          ($arm (gslt:format "(transform {} {} (tell (= {} ${}value)) (make (run ${}role (* {}))))"
                  (repr $name) $take (gslt:transform-text $want) $local $local $body))
          ($more (LCons (token $arm) $tail)))
     (if (== $entry $name)
         (let* (($read (gslt:format "(take (try ${}tag ${}role direct (under {} {})))" $local $local $subject $resume))
                ($join (gslt:format "(dispatch {} {} {} {})" $key $subject (gslt:transform-text $got) $resume))
                ($site (gslt:format "(transform {} {} (make (run ${}role (under {} (@ {})))))"
                       $key $read $local (gslt:transform-text $q) $join)))
           (LCons (token $site) $more))
         $more)))

(= (branch:emit $layer $index LNil) LNil)
(= (branch:emit (Search $prefix $roots $live $flow $indices) $index
      (LCons (Alternative $tag $j $name $formals $head $calls $recur) $more))
   (let* (($layer (Search $prefix $roots $live $flow $indices))
          ($tail (branch:emit $layer $index $more))
          ($group (case $tag ((none LNil) ((some $key) (gslt:str-map-get $index $key))))))
     (case $group
       (((LCons $entry (LCons $second $otherWays)) (branch:share $prefix $entry $name $formals $head $calls $tail))
        ($_ (gslt:goal-transform $layer $j $name $formals (Under $head) $calls $recur $tail))))))
