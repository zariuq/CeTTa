; Move one occurrence. Splicing the two remainders preserves both bags.
!(transform:outcomes
  (quote ((step one) (native-binder lam)
          (rewrite perform
            (Homes (bag (Room A (bag $x (@rest $r))) (Room B (bag (@rest $s)))))
            ~> (Moved (Room A $r) (Room B (bag $x (@rest $s)))))
          (Homes (bag (Room A (bag a b a)) (Room B (bag c))))))
  "")

; Or take a whole room, irrespective of how much work it contains.
!(transform:outcomes
  (quote ((step one) (native-binder lam)
          (rewrite perform
            (Homes (bag (Room A $xs) (@rest $others)))
            ~> (Homes $others))
          (Homes (bag (Room A (bag a b a)) (Room B (bag c))))))
  "")

; A message contains a binder. Its receiver places it under another.
!(transform:outcomes
  (quote ((step one) (native-binder lam)
          (rewrite perform
            (Par (bag (Send $n $v) (Get $n (x. (@apply $k x))) (@rest $r)))
            ~> (Par (bag (@apply $k $v) (@rest $r))))
          (Par (bag (Get red (x. (Send saved (y. (pair x y))))) (Send red (z. (id z))) z))))
  "")

; A persistent receive reissues itself. The two deliveries may commute.
!(transform:outcomes
  (quote ((step one) (native-binder lam)
          (rewrite perform
            (Par (bag (Send $n $v) (Get $n (x. (@apply $k x))) (@rest $r)))
            ~> (Par (bag (Get $n (x. (@apply $k x))) (@apply $k $v) (@rest $r))))
          (Par (bag (Get red (x. (Done x))) (Send red y) (Send red t) z))))
  "")

; Mismatched channels do not consume either party.
!(transform:outcomes
  (quote ((step one) (native-binder lam)
          (rewrite perform
            (Par (bag (Send $n $v) (Get $n (x. (@apply $k x))) (@rest $r)))
            ~> (Par (bag (@apply $k $v) (@rest $r))))
          (Par (bag (Get red (x. (Done x))) (Send blue y) z))))
  "")
