!(import! &self relay_equation_method)

; Prices are in logical calls. A source visit includes every recursive
; argument. The scan enters once and then visits depths n through zero.
; No conclusion about machine time is drawn from these prices.
(= (demand:sites $body)
   (case (scope:view $body)
     (((Children ($succ $x)) (demand:sites $x))
      ((Children ($call $k $x)) (+ 1 (demand:sites $x)))
      ($leaf 0))))

(= (demand:capped $r $limit $n $acc)
    (if (>= $acc $limit) $limit
       (if (== $n 0) $acc
         (demand:capped $r $limit (- $n 1) (+ (* $r $acc) 1)))))

(= (demand:quote $r $price $n)
   (if (== $r 0) 1
     (if (== $r 1) (+ $n 1)
        (demand:capped $r (+ (+ $price $n) 3) $n 1))))

(= (demand:choose $price (Waiting $credit) $direct $loop)
   (let $next (+ $credit (if (> $direct $loop) (- $direct $loop) 0))
     (if (<= $next $price)
         (Use Source (Waiting $next) $direct)
         (Use Prepare Ready (+ $price $loop)))))
(= (demand:choose $price (Ready $p) $direct $loop)
   (if (<= $direct $loop)
       (Use Source (Ready $p) $direct)
       (Use Scan (Ready $p) $loop)))

; Only count sites once the signature, both bodies and the generated
; induction declaration have been checked. The module is immutable.
(= (demand:start $module $x $price)
   (if (and (level:natural $x) (level:natural $price))
      (let $doc (aff:source $module)
        (case $doc
          (((Source (Record (: $name $T)) (Record $r) (Record $s))
             (case (aff:emit $doc $x)
               (((Lowered $f $e)
                 (case (eqs:clause $name $r)
                   (((Step 1 $body)
                      (Demand $module $name $x $price (demand:sites $body) (Waiting 0)))
                    ((Base 1 $z)
                      (let (Step 1 $body) (eqs:clause $name $s)
                        (Demand $module $name $x $price (demand:sites $body) (Waiting 0)))))))
                ($other Outside))))
           ($bad $bad))))
      BadArgument))

(= (demand:encode $n)
   (foldl-atom (range-atom 0 $n) zero $val $i (succ $val)))
(= (demand:decode $term $acc)
   (case $term
     ((zero $acc)
      ((succ $x) (demand:decode $x (+ 1 $acc)))
      ($other Unresolved))))
(= (demand:original $module $name $x $n)
   (let* (($arg (demand:encode $x)) ($k (demand:encode $n)))
      (case (module:query $module (quote ($name $k $arg)))
        (((Answers ($term)) (demand:decode $term 0))
         ($other Unresolved)))))

; Price accounting covers successfully served requests. A refusal
; leaves the decision with the caller; it is not a numerical answer.
(= (demand:ask (Demand $module $name $x $price $r $state) $n)
   (if (level:natural $n)
     (let* (($quoted (demand:quote $r $price $n))
            ($decision (demand:choose $price $state $quoted (+ $n 2))))
       (case $decision
         (((Use Source $then $cost)
             (demand:finish Source $cost (demand:original $module $name $x $n)
               (Demand $module $name $x $price $r $then)))
          ((Use Prepare Ready $cost)
             (case (aff:prepare $module $x)
               (((EquationMethod $s $h)
                 (let $p (EquationMethod $s $h)
                    (demand:finish Prepare $cost (aff:apply $p $n)
                      (Demand $module $name $x $price $r (Ready $p)))))
                ($miss (Unserved $miss)))))
          ((Use Scan (Ready $p) $cost)
             (demand:finish Scan $cost (aff:apply $p $n)
               (Demand $module $name $x $price $r $state)))
          ($bad (Unserved $bad)))))
     BadArgument))

(= (demand:finish $route $cost $y $next)
   (if (level:natural $y) (Served $y $route $cost $next) (Unserved $y)))
