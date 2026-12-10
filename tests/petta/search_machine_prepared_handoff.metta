;; A prepared register computation can choose the hole before a theory write.
(: prepared-choice (-> Number Bool))
(= (prepared-choice $value) (== (+ $value 1) 3))
(= (prepared-write $value)
  (if (prepared-choice $value)
    (let $scratch (add-atom &self (= (installed-by-prepared) $value))
      (get-metatype installed-by-prepared))
    skipped))
!(prepared-write 2)
!(prepared-write 3)
!(collapse (match &self (= (installed-by-prepared) $item) $item))

;; The same prepared prefix can choose a tcalc store region. Its explicit
;; every step commits both firings in one successor.
!(import! &self tcalc)
(= (prepared-store $value)
  (if (prepared-choice $value)
    (let $batch
      (tcalc:step ((rule tick (take (todo $i)) (make (done $i))))
        "step=every;store=set" ((todo 0) (todo 1)))
      (let $_ (add-atom &self (PreparedTcalc $batch)) $batch))
    (empty)))
!(prepared-store 2)
!(collapse (prepared-store 5))
!(collapse (match &self (PreparedTcalc $batch) $batch))

;; The prepared body observes a delivered value and the registry reached by
;; that invocation. Reusing the code retains the read across these writes.
(= (prepared-metatype-branch $x)
  (if (== (get-metatype $x) Symbol) symbolic observed))
!(prepared-metatype-branch prepared-widget)
!(add-atom &self (= (prepared-widget) defined))
!(prepared-metatype-branch prepared-widget)
!(prepared-metatype-branch (quote (inert leaf)))
!(remove-atom &self (= (prepared-widget) defined))
!(prepared-metatype-branch prepared-widget)

;; An authored computed head visits both operands before the structural bind.
(= (prepared-computed-fields $items)
  (let (($name $value) $tail) ((car-atom $items) (cdr-atom $items))
    (fields $name $value $tail)))
!(prepared-computed-fields (quote ((a 1) (2))))
!(collapse (prepared-computed-fields (quote ((a) (2)))))

;; A captured head may compute its part of the pattern.
(= (prepared-named-head $x) (ObservedHead $x))
(= (prepared-bound-head $callee)
  (let (($callee value) $tail) (quote ((ObservedHead value) rest)) $tail))
!(prepared-bound-head prepared-named-head)

;; A selected branch reaches the rulec module once. The result and the
;; module's call count are observed through PeTTa's ordinary continuation.
!(import! &self mgmodule)
(= (prepared-rulec $value)
  (if (prepared-choice $value)
    (let $verdict (__cetta_lib_mgm_call (nat.eq (nat.z) (nat.z))) (PreparedRulec $verdict))
    skipped))
!(prepared-rulec 2)
!(prepared-rulec 3)
!(car-atom (cdr-atom (__cetta_lib_mgm_stats)))
