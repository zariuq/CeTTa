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
