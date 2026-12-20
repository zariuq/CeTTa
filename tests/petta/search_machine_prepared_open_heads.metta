(= (prepared-head-carry (Outer (Inner $item) $same)) (Pair $item $same $item))
(= (prepared-head-keyed (Left (Payload $item)) $extra) (Chosen left $item $extra))
(= (prepared-head-keyed (Right (Payload $item)) $extra) (Chosen right $item $extra))

;; One caller reuses the prepared head with two distinct open environments.
!(let $first (prepared-head-carry (quote (Outer (Inner $caller) $caller)))
  (let $caller ready
    (let $second (prepared-head-carry (quote (Outer (Inner $again) prior)))
      (let $again reopened (Both $first $second)))))
!(let $r (prepared-head-keyed (quote (Right (Payload $caller))) $caller)
   (let $caller ready $r))

;; A missing constructor or key can acquire a value through unification.
!(let $r (prepared-head-carry (quote (Outer $need fixed))) (Seen $need $r))
!(let $r (prepared-head-keyed (quote (Left $need)) $caller) (Seen $need $r))
!(collapse (prepared-head-keyed $which $caller))
!(collapse (prepared-head-keyed (quote ($which (Payload $caller))) $caller))
!(collapse (prepared-head-keyed (quote (Other (Payload $caller))) $caller))

;; Adding an overlapping equation withdraws the disjoint selector.
!(add-atom &self (= (prepared-head-keyed $pattern $call) (Overlapping $call)))
!(collapse (prepared-head-keyed (quote (Left (Payload $caller))) $caller))
!(remove-atom &self (= (prepared-head-keyed $pattern $call) (Overlapping $call)))
!(let $r (prepared-head-keyed (quote (Left (Payload $caller))) $caller)
   (let $caller after $r))
