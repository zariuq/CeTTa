; An inspection task. Two instruments have to agree. The advisor
; chooses a sampling point p and justifies its score at that point.
!(import! &self intent)
(: observed (Definition Nat zero))
(: reported (Definition Nat zero))
(: assess (Definition
   (Pi score (Pi i Nat Nat) (Pi x Nat (Pi y Nat (Pi h (Id Nat x y)
      (Sigma p Nat (Sigma s Nat (Id Nat s (App score p))))))))
   (fn score (fn x (fn y (fn h (Pair x (Pair (App score x) (Refl (App score x))))))))))

!(bind! &question
   (quote (Call (Ref assess) ((fn n Nat (succ n))) ((Ref observed) (Ref reported) (Refl zero)))))


; The controller receives a checked answer, not the authority to post it.
(= (measure-again (Considered Fresh (Advice (Turn $name $n $q) $p $v $a)))
   (let* (($_ (remove-atom &self (quote (: observed (Definition Nat zero)))))
          ($_ (remove-atom &self (quote (: reported (Definition Nat zero)))))
          ($_ (add-atom &self (quote (: observed (Definition Nat (succ zero))))))
          ($_ (add-atom &self (quote (: reported (Definition Nat (succ zero)))))))
      (Try $q replace-witness)))

(= (replace-witness (Considered Replay
       (Repair $turn $proof (Application $k (Call $f $early ($x $y)) $raw $guard)
               (ArgumentRefused $why) ($old))))
   (let $q (quote (Call $f $early ($x $y (Refl $x))))
      (Try $q revise-method)))

; Test the following point instead. The rule has the same type.
(= (revise-method (Considered Local (Advice (Turn $job $n $q) $proof $view $v)))
   (let* (((Declarations $nat (: assess (Definition $T $old)) $x $y) (type:declarations))
          ($new (quote (fn score (fn x (fn y (fn h
                    (Pair (succ x) (Pair (App score (succ x)) (Refl (App score (succ x)))))))))))
          ($_ (remove-atom &self (quote (: assess (Definition $T $old)))))
          ($_ (add-atom &self (quote (: assess (Definition $T $new))))))
      (Try $q check-revision)))

(= (check-revision (Considered Replay (Reconsider (Turn $job $n $q) (Rejected interface))))
   (TryNew $q finish))
(= (finish (Considered Fresh (Advice $turn $proof $view $v))) (Return Review))

; The owner supplies the exact question it is prepared to release.
; Even an authorized draft cannot be used after revocation.
!(let* (($room (intent:start inspection 5))
        ($out (intent:pursue $room &question measure-again 2000000))
        ((Back Review (Considered Fresh $advice)) $out)
        ((Advice (Turn $name $left $call) $proof $view $v) $advice)
        ($expected (quote (Call (Ref assess) ((fn n Nat (succ n)))
                       ((Ref observed) (Ref reported) (Refl (Ref observed))))))
        ($send (intent:authorize $room $expected $advice 2000000))
        ($draft (propose $send))
        ($shown (preview $draft))
        ($before (world:facts $room))
        ($_ (world:revoke $room $send))
        ($reply (commit $send $draft)))
    (Inspection (Left $left) (Next (intent:order $room $expected))
       (Proposed $shown) (Commit $reply) (Unchanged (== $before (world:facts $room)))))
