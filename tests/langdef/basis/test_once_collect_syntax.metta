!(import! &self (library tcalc_gslt_read))

(= (oc:expect $label $cond)
   (if $cond
       (println! (PASS $label))
       (let $_ (println! (FAIL $label))
         (error (oc:failed $label)))))

(= (oc:ok-read $theory)
   (case (gslt:read-module-in "tests/langdef/basis/OnceCollectChecks.module" $theory LNil)
     (((gslt:language $_) True)
      ($bad (let $_ (println! (UNEXPECTED-INVALID $theory $bad)) False)))))

(= (oc:invalid-with $theory $expected-reason)
   (case (gslt:read-module-in "tests/langdef/basis/OnceCollectChecks.module" $theory LNil)
     (((gslt:invalid $why $_detail)
       (if (== $why $expected-reason) True
           (let $_ (println! (WRONG-DIAGNOSTIC $theory $why expected $expected-reason)) False)))
      ($ok (let $_ (println! (UNEXPECTED-VALID $theory $ok)) False)))))

(= (oc:inferences-of $theory)
   (case (gslt:read-theory-in "tests/langdef/basis/OnceCollectChecks.module" $theory LNil)
     (((gslt:theory-document $_n (gvalue $items $_e $_o $_c $_b) $_bl)
       (gslt:items-of-kind inference $items))
      ($bad (error (oc:theory-failed $theory $bad))))))

(= (oc:has-premise $pred LNil) False)
(= (oc:has-premise $pred (LCons (dinference $_n $_ctx $ps $_g) $rest))
   (if (oc:premises-have $pred $ps) True (oc:has-premise $pred $rest)))
(= (oc:premises-have $pred LNil) False)
(= (oc:premises-have $pred (LCons $p $ps))
   (if (oc:premise-matches $pred $p) True (oc:premises-have $pred $ps)))
(= (oc:premise-matches once-value $p)
   (case $p (((onceof (judgment "value" $_)) True) ($_ False))))
(= (oc:premise-matches collect-value $p)
   (case $p (((collecting "vs" "v" (judgment "value" $_)) True) ($_ False))))
(= (oc:premise-matches opening-once $p)
   (case $p (((opening $_ $_t (LCons (onceof (judgment "value" $_a)) LNil)) True) ($_ False))))
(= (oc:premise-matches opening-collect $p)
   (case $p (((opening $_ $_t (LCons (collecting "vs" "v" (judgment "value" $_a)) LNil)) True) ($_ False))))

; Positive formation and AST checks
!(oc:expect explicit-good (oc:ok-read "ExplicitGood"))
!(oc:expect implicit-good (oc:ok-read "ImplicitGood"))
!(oc:expect under-binder-good (oc:ok-read "UnderBinderGood"))
!(oc:expect renamed-good (oc:ok-read "RenamedGood"))

!(let $infs (oc:inferences-of "ExplicitGood")
   (let $_ (oc:expect explicit-has-once (oc:has-premise once-value $infs))
     (oc:expect explicit-has-collect (oc:has-premise collect-value $infs))))

!(let $infs (oc:inferences-of "ImplicitGood")
   (let $_ (oc:expect implicit-has-once (oc:has-premise once-value $infs))
     (oc:expect implicit-has-collect (oc:has-premise collect-value $infs))))

!(let $infs (oc:inferences-of "UnderBinderGood")
   (let $_ (oc:expect under-binder-opens-once (oc:has-premise opening-once $infs))
     (oc:expect under-binder-opens-collect (oc:has-premise opening-collect $infs))))

!(let $infs (oc:inferences-of "RenamedGood")
   (let $_ (oc:expect renamed-has-once (oc:has-premise once-value $infs))
     (oc:expect renamed-has-collect (oc:has-premise collect-value $infs))))

; Negative refusal checks (each must fail with its exact expected diagnostic)
!(oc:expect reject-once-arity (oc:invalid-with "BadOnceArity" "once expects all inputs and outputs of its judgment"))
!(oc:expect reject-once-unknown (oc:invalid-with "BadOnceUnknown" "once asks an undeclared judgment"))
!(oc:expect reject-collect-non-bag (oc:invalid-with "BadCollectNonBag" "collect requires a HashBag variable"))
!(oc:expect reject-collect-vec (oc:invalid-with "BadCollectVec" "collect requires a HashBag variable"))
!(oc:expect reject-collect-elem-sort (oc:invalid-with "BadCollectElemSort" "collect bag element sort disagrees with judgment"))
!(oc:expect reject-collect-unused-elem (oc:invalid-with "BadCollectUnusedElem" "the element variable of collect must occur in its judgment"))
!(oc:expect reject-collect-same-name (oc:invalid-with "BadCollectSameName" "collect needs distinct collection and element names"))
!(oc:expect reject-collect-implicit-clash (oc:invalid-with "BadCollectImplicitSortClash" "a name without a declaration stands at places of different sorts"))
!(oc:expect reject-bad-modifier-word (oc:invalid-with "BadModifierWord" "an absence premise begins with not"))

!(println! (ONCE_COLLECT_SYNTAX_PASSED))
