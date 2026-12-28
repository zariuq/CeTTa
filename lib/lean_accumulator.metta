; A closed natural recursor may return a function of natural accumulators.
; At fresh variables, open the successor once and describe the expression
; up to the recursive call. An operation is usable only with its family.
(= (acc:vars $n $k $nat)
   (if (== $n 0) ()
       (let* (($x (lean:variable $k $nat)) ($xs (acc:vars (- $n 1) (+ $k 1) $nat)))
         (cons-atom $x $xs))))

(= (acc:type $n $nat)
   (if (== $n 0) $nat
       (let $tail (acc:type (- $n 1) $nat)
         (lean:product 0 (Pi $nat (|-> ($_x) $tail))))))

(= (acc:entry $f $args)
   (let* (((Split $fixed $last) (lean:split 3 $args))
          (($major $rest) (decons-atom $last))
          ((Reduced (NatValue $count) $_nat $_step) (lean:ask (Evaluate $major)))
          (true (> $count 1))
          ($fn (lean:apps $f $fixed)) ($arity (size-atom $rest))
          ($attempt (lean:attempt 8192 (AccumulatorPlan $fn $arity)))
          ((Some $plan) $attempt))
     (acc:invoke $plan $fn $major $rest)))

(= (acc:plan $fn $arity)
   (let* ((0 (lean:support $fn)) ($nat (lean:constant ("Nat") ()))
          ($type (acc:type (+ $arity 1) $nat))
          ((Typed $_s $call) (lean:fit (lean:infer $fn) $type))
          ($vars (acc:vars (+ $arity 1) 0 $nat)) (($n $inputs) (decons-atom $vars))
          ($succ (lean:constant ("Nat" "succ") ()))
          ($start (lean:apps $fn (cons-atom (App $succ $n) $inputs)))
          ($env (Closure $fn $call $arity $n $nat))
          ($first (lean:reduce $start))
          ($steps (acc:compile $env $vars $first)))
     (Iteration $call $steps)))

(= (acc:compile $env $vars (Reduced $e $t $p))
   (let* (((Spine $head $form $args) (lean:spine $e ()))
          ($next (Reduced $e $t $p)))
     (case $form
       (((Global ("Nat" "rec") $_ls $_type (Recursor 3 0 $_role))
         (acc:tail $env $vars $next $head $args))
        ((Global $_c $_u $_s (Definition $_h $_body))
         (case (collapse (acc:strict-call $head $args))
           ((((StrictCall $x $k)) (acc:bind $env $vars $next $head $x $k))
            (() (acc:more $env $vars $next $e)))))
        ($_ (acc:more $env $vars $next $e))))))

(= (acc:more $env $vars $next $e)
   (let $more (lean:go-on $next (lean:reduce $e))
     (acc:compile $env $vars $more)))

(= (acc:strict-call $head ($x $k))
   (let* ((0 (lean:support $head)) ((Lam $_a $_b) (lean:force $k)))
     (StrictCall $x $k)))

; A strict call must have the two ordinary equations of a strict
; continuation. Neither a name nor a successful evaluation suffices.
(= (acc:laws $f)
   (let* (($nat (lean:constant ("Nat") ())) ($kt (acc:type 1 $nat))
          ($arg (lean:product 0 (Pi $kt (|-> ($_k) $nat))))
          ($type (lean:product 0 (Pi $nat (|-> ($_v) $arg))))
          ((Typed $_t $typed) (lean:fit (lean:infer $f) $type))
          ($k (lean:variable 0 $kt)) ($zero (NatValue 0))
          ($zeroeq (lean:compare (App (App $f $zero) $k) (App $k $zero)))
          ((Typed $_z $zp) (lean:fit $zeroeq $nat))
          ($x (lean:variable 0 $nat)) ($h (lean:variable 1 $kt))
          ($next (App (lean:constant ("Nat" "succ") ()) $x))
          ($nexteq (lean:compare (App (App $f $next) $h) (App $h $next)))
          ((Typed $_s $sp) (lean:fit $nexteq $nat)))
     (StrictRules $kt $typed (Under ($k) $zp) (Under ($h $x) $sp))))

(= (acc:bind $env $vars (Reduced $_e $t $p) $head $x $k)
   (let* (((Closure $_fn $_call $_arity $_n $nat) $env)
          ($rules (lean:ask (StrictRulesFor $head)))
          ((StrictRules $kt $typed $_zp $_sp) $rules)
          ((Encoded $code $xp) (lean:ask (Encode $nat $x))) (true (acc:scalar $code))
          ((Typed $_kt $kp) (lean:check $k $kt))
          ($move (lean:apply-law $typed ($xp $kp)))
          ((Typed $_u $from) (lean:fit (Typed $t $p) $nat))
          ($step (lean:save ("Trans") ($from $move)))
          ($slot (lean:variable (size-atom $vars) $nat))
          ($more (append $vars ($slot)))
          ($body (lean:reduce (App $k $slot)))
          ($rest (acc:compile $env $more $body)))
     (WithInput $rules (Under (reverse $vars) $step) $kp $code $rest)))

; Only the same recursor at the preceding index and with exactly
; the same number of inputs closes a compiled step.
(= (acc:tail (Closure $fn $call $arity $n $nat) $vars (Reduced $_e $t $p) $head $args)
   (let* (((Split $fixed $other) (lean:split 3 $args)) (($remaining $state) (decons-atom $other))
          (true (== (size-atom $state) $arity)) (true (lean:identical (lean:apps $head $fixed) $fn))
          (true (lean:identical $remaining $n))
          ($items (lean:each (|-> ($x) (lean:ask (Encode $nat $x))) $state))
          ($codes (lean:each (|-> ((Encoded $code $_proof)) $code) $items))
          ($proofs (lean:each (|-> ((Encoded $_code $proof)) $proof) $items))
          (true (lean:every acc:scalar $codes)) ((Local $_k $index) $n)
          ($move (lean:apply-law $call (cons-atom $index $proofs)))
          ((Typed $_u $from) (lean:fit (Typed $t $p) $nat))
          ($step (lean:save ("Trans") ($from $move))))
     (ReturnState (Under (reverse $vars) $step) $codes)))

; A lookup or a decision has other execution rules. Choose the ordinary
; reduction in that case, before specializing any step of the iteration.
(= (acc:scalar $code) (lean:ask (AccumulatorCode $code)))

(= (acc:inspect $code)
   (case $code
     ((IndexValue true)
      ((DigitSlot $_k) true)
      ((Absolute $_m) true)
      ((RaisedDigit $_f $arg) (acc:scalar $arg))
      ((Arithmetic $_op $_family $_p $x $y) (and (acc:scalar $x) (acc:scalar $y)))
      ($_ false))))

; An input is a literal at this point. Its typing is the usual literal
; rule, and its constructor form is obtained by the usual expansion.
; A register can carry the line that justifies its magnitude. Keep
; the value in the live registers. In saved steps use the line alone
; whenever the writer supports references to earlier computations.
(= (acc:value $x)
   (case $x (((Register $n $_source) $n) ($_ $x))))
(= (acc:operand $x)
   (case $x (((Register $_n $source) $source) ($_ $x))))
(= (acc:input $n)
   (if (< $n 4294967296) $n (writer:register $n (acc:typed $n))))
(= (acc:prior $x)
   (case $x
     (((Register $n (AtResult $i)) (Register (- $n 1) (BeforeResult $i)))
      ($_ (- (acc:value $x) 1)))))
(= (acc:typed $n) (lean:save ("NatLit" (acc:operand $n)) ()))
(= (acc:expand $n) (lean:save ("NatExpand" (acc:operand $n)) ()))
(= (acc:reverse $p) (lean:save ("Symm") ($p)))
(= (acc:then $p $q) (lean:save ("Trans") ($p $q)))

(= (acc:invoke (Iteration $call $steps) $fn $major $rest)
   (let* (($args (cons-atom $major $rest))
          ($evaluated (lean:each (|-> ($x) (lean:ask (Evaluate $x))) $args))
          ($ns (lean:each (|-> ((Reduced (NatValue $n) $_t $_p)) $n) $evaluated))
          ($ps (lean:each (|-> ((Reduced $_e $_a $p)) $p) $evaluated))
          (($count $inputs) (decons-atom $ns))
          ($proof (lean:apply-law $call $ps)))
     (acc:walk $fn $call $steps $count (lean:each acc:input $inputs) $proof)))

; The prior proof ends at the closed call on count and inputs.
; Opening the next numeral exposes exactly the successor law proved
; above. Charge each turn, each computed successor, and each new
; operation, with the usual additional word costs inside lean:value.
(= (acc:walk $fn $call $steps $count $inputs $proof)
   (if (== $count 0)
       (let* (($literals (lean:each (|-> ($x) (NatValue (acc:value $x))) (cons-atom 0 $inputs)))
              ($term (lean:apps $fn $literals)) ($last (lean:ask (Evaluate $term)))
              ($nat (lean:constant ("Nat") ())))
         (lean:go-on (Reduced $term $nat $proof) $last))
       (let* (($_work (lean:charge 1)) ($prior (- $count 1))
              ($expand (acc:expand $count))
              ($_known (collapse (lean:put &lean:answers (AccumulatorNext $prior)
                                             (Expansion $count $expand))))
              ($actual (cons-atom $prior $inputs))
              ($types (lean:each acc:typed $actual))
              ($open (lean:apply-law $call (cons-atom $expand (cdr-atom $types))))
              ((Continue $next $step) (acc:execute $steps $call $actual $types))
              ($path (acc:then $proof (acc:then $open $step))))
         (acc:walk $fn $call $steps $prior $next $path))))

; Each continuation is used at the literal computed for this stage.
; Reduce at a constructor and put back the literal before continuing.
(= (acc:use-strict (StrictRules $_type $f $z $s) $n $k)
   (if (== (acc:value $n) 0) (lean:specialize $z ($k))
       (let* (($expand (acc:expand $n)) ($pred (acc:typed (acc:prior $n)))
              ($start (lean:apply-law $f ($expand $k)))
              ($law (lean:specialize $s ($pred $k)))
              ($end (lean:save ("App") ($k (acc:reverse $expand)))))
         (acc:then $start (acc:then $law $end)))))

(= (acc:execute $plan $call $xs $types)
   (case $plan
     (((WithInput $rules $law $body $code $rest)
       (let* (((StrictRules $_kt $function $_zero $_next) $rules)
              ((Under $vars $_step) $law)
              ($start (lean:specialize $law $types))
              ($k (lean:subtype $vars $body $types))
              ((Scalar $value $eq $_literal) (acc:run $code $xs))
              ($apply (lean:apply-law $function ($eq $k)))
              ($reduce (acc:use-strict $rules $value $k))
              ($more (append $xs ($value))) ($ts (append $types ((acc:typed $value))))
              ((Continue $state $after) (acc:execute $rest $call $more $ts)))
         (Continue $state (acc:then $start (acc:then $apply (acc:then $reduce $after))))))
      ((ReturnState $law $codes)
       (let* (($start (lean:specialize $law $types))
              ($state (lean:each (|-> ($code) (acc:run $code $xs)) $codes))
              ($next (lean:each (|-> ((Scalar $n $_p $_l)) $n) $state))
              ($proofs (lean:each (|-> ((Scalar $_n $p $_r)) $p) $state))
              ($after (lean:apply-law $call (cons-atom (car-atom $types) $proofs))))
         (Continue $next (acc:then $start $after)))))))

; Each descent from n+1 to n has already obtained this equation.
; Other predecessors require their own checked expansion.
(= (acc:successor $n)
   (let $next (+ $n 1) (Expansion $next (acc:expand $next))))

(= (acc:literal $n) (Scalar $n (acc:typed $n) true))
(= (acc:run $code $xs)
   (case $code
     ((IndexValue (acc:literal (car-atom $xs)))
      ((DigitSlot $k) (acc:literal (index-atom $xs $k)))
      ((Absolute $m) (acc:literal (acc:input $m)))
      ((RaisedDigit $f $arg)
       (let* (((Scalar $n $p $direct) (acc:run $arg $xs))
              ((Expansion $next $step) (lean:ask (AccumulatorNext (acc:value $n))))
              ($proof (acc:reverse $step)))
         (Scalar $next (if $direct $proof (acc:then (lean:save ("App") ($f $p)) $proof)) false)))
      ((Arithmetic $op $family $i $left $right)
       (let* (((Scalar $m $p $first) (acc:run $left $xs))
              ((Scalar $n $q $second) (acc:run $right $xs))
              ((Result $value $proof) (acc:combine $op $family $m $n)))
         (Scalar $value (if (and $first $second) $proof
                            (acc:then (lean:apply-law $i ($p $q)) $proof)) false))))))

; Values already represented by a proof line do not enter the
; persistent question table again as copies of their digits.
(= (acc:combine $op $family $x $y)
   (if (or (== (get-metatype $x) Expression) (== (get-metatype $y) Expression))
       (let $_work (lean:charge 1) (acc:operation $op $family $x $y))
       (lean:ask (AccumulatorOp $op $family $x $y))))

(= (acc:operation $op $family $x $y)
   (let* (($a (acc:operand $x)) ($b (acc:operand $y))
          ($step (lean:save ("NatOp" $op ($a $b)) ($family)))
          ($u (acc:value $x)) ($v (acc:value $y))
          ((Computed (NatValue $n) $_t) (lean:at-operation $step $op ($u $v)))
          ($held (if (< $n 4294967296) $n (writer:register $n $step))))
     (Result $held $step)))
