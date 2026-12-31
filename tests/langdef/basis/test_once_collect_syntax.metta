!(import! &self (library tcalc_gslt_transform))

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

; What a premise hands to a judgment has to fit its sorts, also below a binder
; and at a sort with arguments. The formed theory is asked, by its inferences.
(= (oc:compiled $how $theory)
   (case ($how "tests/langdef/basis/OnceCollectChecks.module" $theory LNil)
     (((Compiled $_n $_k $_text) compiled) ((gslt:invalid $why $_detail) $why) ($other $other))))
(= (oc:fits $theory) (== (oc:compiled gslt:compile-inferences $theory) compiled))
(= (oc:wrong-sort $theory)
   (== (oc:compiled gslt:compile-inferences $theory) "a judgment argument has the wrong sort"))
!(oc:expect fact-function (oc:fits "FactFunction"))
!(oc:expect fact-list (oc:fits "FactList"))
!(oc:expect fact-indexed (oc:fits "FactIndexed"))
!(oc:expect once-function (oc:fits "OnceFunction"))
!(oc:expect collect-indexed (oc:fits "CollectIndexed"))
!(oc:expect reject-fact-function (oc:wrong-sort "BadFactFunction"))
!(oc:expect reject-fact-list (oc:wrong-sort "BadFactList"))
!(oc:expect reject-fact-indexed (oc:wrong-sort "BadFactIndexed"))
!(oc:expect reject-once-indexed (oc:wrong-sort "BadOnceIndexed"))
!(oc:expect reject-collect-indexed (oc:wrong-sort "BadCollectIndexed"))

; Both premises have transforms. What they answer is tested in
; tests/gslt/petta/searches.metta. A judgment that ends with its first answer
; by a strategy hides the others from who watches its search, and the compiler
; says that it has no transforms for the two together.
(= (oc:transforms $theory) (== (oc:compiled gslt:compile-transform $theory) compiled))
!(oc:expect transforms (oc:transforms "ExplicitGood"))
!(oc:expect transforms-below-a-binder (oc:transforms "UnderBinderGood"))
!(oc:expect transforms-of-a-function (oc:transforms "OnceFunction"))
!(oc:expect transforms-of-a-dependent-bag (oc:transforms "CollectIndexed"))
; A question is asked when its inputs are known, and an element never is.
!(oc:expect not-an-input
   (== (oc:compiled gslt:compile-transform "CollectInput") "what collect gathers has to be an output of its judgment"))
; A clause can meet a bag in as many ways as the bag has members, and a relation
; of the host has as many answers as rows. A search by transforms takes one of
; them: `not` would hold beside a proof, and `collect` would miss answers. The
; compiler names the search, the clause and the pattern.
(= (oc:ways $theory)
   (case (gslt:compile-transform "tests/langdef/basis/OnceCollectChecks.module" $theory LNil)
     (((Compiled $_n $_k $_text) compiled) ((gslt:invalid $_why $detail) $detail) ($other $other))))
!(oc:expect not-over-members (== (oc:ways "NotMembers") (("not" "goodone") "Pick" "{p, ...r}")))
!(oc:expect collect-over-members (== (oc:ways "AllMembers") (("collect" "pick") "Pick" "{p, ...r}")))
!(oc:expect once-over-members (== (oc:ways "OneMember") (("once" "pick") "Pick" "{p, ...r}")))
!(oc:expect once-with-a-member-of-the-answer (== (oc:ways "OneOfTheAnswer") (("once" "whole") "One" "{x, ...r}")))
!(oc:expect not-over-a-rewrite-in-a-bag (== (oc:ways "NotReduced") (("not" "reduces") "InBag" "{x, ...r}")))
!(oc:expect not-over-an-equation-in-a-bag (== (oc:ways "NotEqual") (("not" "same") "Same" "x")))
!(oc:expect not-over-rows-of-the-host (== (oc:ways "NotMoved") (("not" "moves") "Go" "edge(x, y)")))
!(oc:expect a-test-by-the-host (== (oc:ways "NotPermitted") compiled))
!(oc:expect a-known-member (== (oc:ways "KnownMembers") compiled))
!(oc:expect an-equation-without-a-bag (== (oc:ways "NotTagged") compiled))
(= (oc:first-answers LNil) LNil)
(= (oc:first-answers (LCons (item $origin $label $body) $rest))
   (LCons (case $body
            (((djudgment $j $ports $inputs $_mode) (item $origin $label (djudgment $j $ports $inputs (First LNil))))
             ($_ (item $origin $label $body))))
          (oc:first-answers $rest)))
(= (oc:with-first-answers $path $theory $library)
   (case (gslt:read-theory-in $path $theory $library)
     (((gslt:theory-document $name (gvalue $items $exports $origins $collections $bare) $_blocks)
       (case (gslt:transform-presentation $name (gvalue (oc:first-answers $items) $exports $origins $collections $bare) ())
         (((Presentation $language $page) (gslt:transform-theory $language $page)) ($bad $bad)))))))
!(oc:expect not-beside-first-answers
   (== (oc:compiled oc:with-first-answers "ExplicitGood")
       "once and collect have no transforms beside first answers or a registry"))
!(oc:expect first-answers-alone (== (oc:compiled oc:with-first-answers "Base") compiled))

!(println! (ONCE_COLLECT_SYNTAX_PASSED))
