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
      (tcalc:step ((transform tick (take (todo $i)) (make (done $i))))
        "step=every;space=set" ((todo 0) (todo 1)))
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

;; A selected branch reaches a native module once. The module is a proof kernel
;; that records every inference: after both calls its record holds one.
!(import! &self holkernel)
!(let $kernel (hol:kernel standard record) (bind! &recorder (new-state $kernel)))
(= (prepared-theorem $value)
  (if (prepared-choice $value)
    (let* (($kernel (get-state &recorder))
           ($theorem (__cetta_lib_hol_refl $kernel (v "x" (V "A")))))
      (PreparedTheorem (hol:sequent $theorem)))
    skipped))
!(prepared-theorem 2)
!(prepared-theorem 3)
!(let* (($kernel (get-state &recorder))
        ((HolStats $core $journal $events $terms $theorems $refs) (hol:stats $kernel)))
  $events)
