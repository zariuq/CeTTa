; One scoped communication rule, two senders, two strategies.
; Both proposals are inspected before one of them wins. Replaying the
; winner and using the other proposal are two different refusals.
!(import! &self relay (choose-transition))
!(bind! &hall (world:new (quote ((Par (bag (Get red (x. (Done x))) (Send red y) (Send red t) z))))))
!(bind! &rule (world:grant &hall (quote (Transform (
  (step one) (native-binder lam)
  (rewrite COMM
     (Par (bag (Send $n $v) (Get $n (x. (@apply $k x))) (@rest $r)))
      ~> (Par (bag (@apply $k $v) (@rest $r))))) (observe Par)))))

(= (wants $which)
   (fn view (case view
                    (((Observed (Par (bag z (Done $x) $rest))) (if (== $which $x) 1 0))
                     ($other 0)))))

!(bind! &both (propose &rule))
!(bind! &step (choose-transition (wants y) &both))
!(bind! &rival (choose-transition (wants t) &both))
!(preview &rival)
!(preview &step)
!(commit &rule &step)
!(commit &rule &step)
!(commit &rule &rival)
!(world:facts &hall)
