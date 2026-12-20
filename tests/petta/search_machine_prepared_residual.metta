;; A nullary occurrence allocates a different identity on each call.
(= (prepared-fresh) $fresh)
(= (prepared-fresh-pair)
  (let* (($left (prepared-fresh)) ($right (prepared-fresh)))
    (Triple $left $right $left)))

!(prepared-fresh-pair)
!(let $pair (prepared-fresh-pair)
   (let (Triple $left $right $again) $pair
     (let $left first (let $right second (Triple $left $right $again)))))

;; The singleton evidence follows the live equation occurrence.
!(add-atom &self (= (prepared-fresh) fixed))
!(collapse (prepared-fresh))
!(remove-atom &self (= (prepared-fresh) fixed))
!(add-atom &self (= (prepared-fresh) $replacement))
!(prepared-fresh-pair)

(= (prepared-rigid $value)
  (let (K $field) $value (Pair $field $field)))

!(let $out (prepared-rigid (quote (K $caller)))
   (let $caller selected $out))
!(let $out (prepared-rigid (quote ($constructor payload)))
   (Both $constructor $out))
!(prepared-rigid (Other payload))

(= (prepared-projection-pair $items)
  (let (($key $value) $rest) ((car-atom $items) (cdr-atom $items))
    (Parts $key $value $rest)))

!(let $parts (prepared-projection-pair (quote ((a $shared) (b $shared))))
   (let $shared linked $parts))
!(prepared-projection-pair ((a 1) (b 2)))
!(let $parts (prepared-projection-pair (quote (($shared $shared) (kept $shared))))
   (let $shared linked $parts))
!(collapse (prepared-projection-pair (quote ((a 1 extra) (tail 2)))))
!(prepared-projection-pair ())
!(prepared-projection-pair (a 1 2))
!(let $out (prepared-projection-pair (quote ($entry (b 2))))
   (Stored $entry $out))

;; Only the demanded numeric slots need to be integers.
(= (prepared-open-sum $left $right $carry)
  (Triple (+ $left $right) (< $left $right) $carry))

!(let $out (prepared-open-sum 9223372036854775807 1 $caller)
   (let $caller carried $out))
!(prepared-open-sum 0 1 $caller)
!(prepared-open-sum 3.5 1 $caller)

;; The open condition has a private result. The ordinary branch can write
;; and observe the write, while still holding the original caller variable.
(= (prepared-open-observe $value)
  (if (== (get-metatype $value) Variable) True False))
(= (prepared-open-effects $value)
  (if (prepared-open-observe $value)
    (let* (($_ (println! "open condition"))
           ($_write (add-atom &self (residual-choice Ready))))
      (match &self (residual-choice $tag) (Reached $tag $value)))
    (Other $value)))

!(let $out (prepared-open-effects $caller) (let $caller resolved $out))
!(prepared-open-effects closed)
!(collapse (match &self (residual-choice $tag) $tag))

(= (prepared-case-key $value) (get-metatype $value))
(= (prepared-case-effects $value)
  (case (prepared-case-key $value)
    ((Variable (let $_ (println! "open case") (CaseResult $value)))
     (Symbol (CaseClosed $value)))))

!(let $out (prepared-case-effects $caller) (let $caller resolved $out))
!(prepared-case-effects closed)

(= (prepared-many-key $value) A)
(= (prepared-many-key $value) A)
(= (prepared-many-key $value) B)
(= (prepared-case-many $value)
  (case (prepared-many-key $value)
    ((A (Choice A $value)) (B (Choice B $value)))))

!(collapse (prepared-case-many marker))

;; The native register worker borrows identities from one invocation.
(= (prepared-native-choice $left $right $n)
  (if (< 0 $n) $left $right))
(= (prepared-native-equality $left $right) (== $left $right))
(= (prepared-native-construct $left $right $n)
  (NativeTuple $left (* $n 2) $right $left))

!(prepared-native-equality $alias $alias)
!(prepared-native-equality $left $right)
!(prepared-native-construct $left $right 4)
!(prepared-native-construct closed input 4)
!(prepared-native-construct $again $again 4)
!(let $out (prepared-native-choice
    (quote ($v0 $v1 $v2 $v3 $v4 $v5 $v6 $v7 $v8 $v9 $v10 $v11 $v12 $v13 $v14 $v15 $v16 $v17 $v18 $v0))
    ignored 1) (let $v0 alias $out))
