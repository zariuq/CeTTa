; The same change can invalidate the client, the producer or neither.
!(import! &self theory)
!(bind! &old (quote (Bind zero zero EmptyTable)))
!(bind! &new (quote (Bind zero (succ zero) EmptyTable)))
; Testing the first reply used to fail; it now returns the successor of x.
!(bind! &use (quote (BindFrame (fn x (AskFor zero
                    (fn b (Guard b (succ zero) (Return (succ x)))))) Here)))
(= (where-next $p $c $w)
   (case (theory:infer RequestReplay (review &old $p $c $w) 60000)
      (((Inferred RequestReplay (review $before $producer $frames $after $action)) $action)
       ($other $other))))
!(where-next (Return zero) &use &new)
!(where-next (AskFor zero (fn x (Return x))) &use &new)
!(where-next (AskFor (succ zero) (fn x (Return x))) &use &new)
!(where-next Fail &use &new)
!(where-next (Return zero) &use &old)
; This is not a partial function, so there is no verdict.
!(where-next (Return zero) &use (Bind zero zero &new))

; Which branches can continue after an edit? The left answer consulted
; nothing. The right branch consumed the reply to zero before it paused.
!(bind! &choice (quote (Choose (Return (succ zero))
    (AskFor zero (fn x (AskFor (succ zero) (fn y (Return x))))))))
!(bind! &saved
   (let (Inferred RequestReplay (run $world Start $program $front))
     (theory:infer RequestReplay (run &old Start &choice) 120000) $front))
(= (revision $world)
   (case (theory:infer RequestReplay (revise &old &choice &saved $world) 120000)
     (((Inferred RequestReplay (revise $old $p $saved $new $result)) $result)
      ($other $other))))
!(revision &new)
!(revision (Bind (succ zero) zero &old))

; Even the complete old frontier can be identical. A changed reply
; distinguishes two continuations which failed on the old reply.
; A withdrawal distinguishes one question before a fork from two
; questions after it.
!(bind! &depends (quote (AskFor zero (fn x (Guard x (succ zero) (Return zero))))))
!(bind! &fixed (quote (AskFor zero (fn x Fail))))
!(bind! &once (quote (AskFor zero (fn x (Choose Fail Fail)))))
!(bind! &twice (Choose &fixed &fixed))
(= (record $w $p)
   (let (Inferred RequestReplay (run $rows Start $code $out))
     (theory:infer RequestReplay (run $w Start $p) 120000) $out))
!(Replacement (== (record &old &depends) (record &old &fixed))
              (record &new &depends) (record &new &fixed))
!(Withdrawal (== (record &old &once) (record &old &twice))
             (record EmptyTable &once) (record EmptyTable &twice))
