;; A prepared operand can select a branch before a write in that branch.
(= (condition-kind $x)
  (if (== $x 2) Tag Other))
(= (condition-number $x) (+ $x 2))
(= (condition-select $x)
  (if (== (condition-kind $x) Tag)
    (let $ignored (add-atom &self (condition-event yes)) accepted)
    (let $ignored (eval $x) rejected)))
(= (condition-select-number $x)
  (if (== (condition-number $x) Tag)
    (let $ignored (eval $x) impossible)
    (let $ignored (add-atom &self (condition-event number)) number)))
!(condition-select 2)
!(condition-select 5)
!(condition-select-number 5)

;; The effectful operand runs once, before the selected branch.
(= (condition-kind-effect $x)
  (let $_ (add-atom &self (condition-event operand)) Tag))
(= (condition-select-effect $x)
  (if (== (condition-kind-effect $x) Tag)
    (let $ignored (add-atom &self (condition-event effect)) effect)
    rejected))
!(condition-select-effect z)

;; The ordinary comparison still sees every answer and keeps their order.
(= (condition-many) Tag)
(= (condition-many) Other)
(= (condition-many) Tag)
(= (condition-select-many $x)
  (if (== (condition-many) Tag)
    (let $ignored (add-atom &self (condition-event many)) $x)
    other))
!(collapse (condition-select-many matched))

;; A failed effectful operand leaves its write and never selects a branch.
(= (condition-failing)
  (let $_ (add-atom &self (condition-event failed)) (empty)))
(= (condition-select-failing $x)
  (if (== (condition-failing) Tag) $x other))
!(collapse (condition-select-failing unreachable))
!(collapse (match &self (condition-event $event) $event))

;; A later comparison reads the replacement equation.
!(remove-atom &self (= (condition-kind $x)
  (if (== $x 2) Tag Other)))
!(add-atom &self (= (condition-kind $x) Other))
!(condition-select 2)
!(collapse (match &self (condition-event $event) $event))
