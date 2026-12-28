; A policy checks two named readings for agreement, then
; returns a score together with its defining equality.
!(import! &self interface)
(: assess (Definition
  (Pi A (Sort 0) (Pi x A (Pi y A (Pi ticket (Id A x y)
      (Pi score (Pi z A A) (Sigma value A (Id A value (App score x))))))))
  (fn A (fn x (fn y (fn ticket (fn score (Pair (App score x) (Refl (App score x))))))))))

(= (reading $x)
   (let (Declarations $nat $rule) (type:declarations)
      (module:install (quote (Source (Record $rule) (Record (: observed (Definition Nat $x)))
                (Record (: reported (Definition Nat $x))))))))

!(bind! &m (reading zero))
!(bind! &n (reading (succ zero)))
!(bind! &head (quote (Call (Ref assess) (Nat) ())))
!(bind! &args (quote ((Ref observed) (Ref reported) (Refl zero) (fn x (succ x)))))

; Both readings have changed. The new agreement is real, but its
; old witness no longer checks. Supply a new one and keep the scorer.
!(let* (((Prepared $article $method) (interface:prepare-prefix &m &head 2000000))
        ((Prepared $proof $before) (App $method (Supply &args)))
        ((Paused $why $left (Prepared $next $after)) (App $before (At &n)))
        ((Application $k (Call $f $early $kept) $t $type) (App $after View))
        (($stale $tail) (decons-atom $left))
        ($fixed (cons-atom (quote (Refl (Ref observed))) $tail))
        ((Prepared $new $resume) (App $after (Supply $fixed)))
        ((Judged $i $q (Normal $T $v)) (App $before Run))
        ((Judged $j $r (Normal $U $w)) (App $resume Run))
        ((Application $id $call $exact $result) (App $resume View)))
   (Reconsider (Kept $kept) (Replace $stale) (Remaining $tail)
       (Before $v) (After $w)
       (Replay (== (App $resume View)
                   (interface:replay-application &n $call $new (App $resume View) 2000000)))))
