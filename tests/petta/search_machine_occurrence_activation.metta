;; The effectful sibling shares the head but is a separate occurrence.
(= (inspect-value $value)
  (if (== (get-metatype $value) Expression)
    (let* (($head (car-atom $value)) ($kind (get-metatype $head)))
      (case $kind ((Grounded registered) (Symbol symbol) ($other other))))
    non-expression))
(= (inspect-value $value) (let $_ (println! sibling) last))

!(once (inspect-value (Pair 1)))
!(collapse (inspect-value (Pair 1)))

;; A ready condition selects a continuation that writes one row. The next
;; observation reads the current store and retains the caller's value.
(= (write-and-read $value)
  (if (== 1 1)
    (let* (($kind (get-metatype widget))
           ($_ (add-atom &self (OccurrenceWrite $value))))
      (if (== $kind Symbol) $value unexpected))
    skipped))
!(write-and-read 17)
!(collapse (match &self (OccurrenceWrite $item) $item))

;; The selected hole materializes its own binder before the opaque callee.
;; Returning from that callee must leave exactly one receipt.
(= (record-once $value)
  (if (== 4 4)
    (let $scratch (add-atom &self (OccurrenceReceipt $value))
      (read-receipt $value))
    skipped))
(= (read-receipt $value) (match &self (OccurrenceReceipt $value) $value))
!(record-once 21)
!(collapse (match &self (OccurrenceReceipt $item) $item))

;; A selected hole can change the theory before its ordinary continuation.
;; The first live observation and the stored equation are both observable.
(= (install-once $value)
  (if (== 4 4)
    (let $scratch (add-atom &self (= (occurrence-installed) $value))
      (get-metatype occurrence-installed))
    skipped))
!(install-once 29)
!(collapse (match &self (= (occurrence-installed) $item) $item))

;; A definition changes a later symbol observation in the same authored body.
(= (change-theory $symbol)
  (if (== (get-metatype $symbol) Symbol)
    (let $_ (add-atom &self (= (freshly-defined) value))
      (get-metatype $symbol))
    already-defined))
!(change-theory freshly-defined)
!(change-theory freshly-defined)

;; A ready metatype observes the written token in PeTTa, even after binding
;; its name to a space. A nested computation still runs before observation.
!(bind! &metatype-space (new-space))
!(get-metatype &metatype-space)
!(get-metatype (repra (1 2 3)))
(= (closed-kind $value) (== (get-metatype $value) Symbol))
!(closed-kind widget)

;; A reached occurrence can call a data-writing relation. A new alternative
;; that writes a definition invalidates the earlier admission for future calls.
(= (dependent $value)
  (if (== (get-metatype $value) Symbol) (data-producer $value) unexpected))
(= (data-producer $value)
  (let $_ (add-atom &self (OccurrenceDependency $value)) $value))
!(dependent before)
!(add-atom &self (= (data-producer after)
  (let $_ (add-atom &self (= (installed-by-callee) value)) late)))
!(collapse (dependent after))
!(get-metatype installed-by-callee)

(= (occurrence-choice one) (if (== (get-metatype one) Symbol) duplicate absent))
(= (occurrence-choice one) (if (== (get-metatype one) Symbol) duplicate absent))
!(collapse (occurrence-choice one))

;; Only the selected branch writes. The first call produces call-shaped data,
;; which the captured case pattern must match without evaluating it.
(= (scope-target token) (quote (scope-pattern-effect)))
(= (scope-pattern-effect) (println! pattern-executed))
(= (scope-entry $pattern $value)
  (if (== (get-metatype $value) Symbol)
    (let* (($receipt (add-atom &self (ScopeOnce $value)))
           ($seen (scope-target $value)))
      (case $seen (($pattern kept) ($fallback wrong))))
    (let $_ (add-atom &self (= (scope-false) changed)) skipped)))
!(scope-entry (quote (scope-pattern-effect)) token)
!(scope-entry (quote (scope-pattern-effect)) 0)
!(collapse (match &self (ScopeOnce $item) $item))
!(scope-false)

;; An initially uncallable occurrence is reached after a committed theory
;; write. Both answers keep their order and the enclosing write runs once.
(= (scope-install $operation $value)
  (if (== (get-metatype $value) Symbol)
    (let* (($receipt (add-atom &self (ScopeInstall $value)))
           ($installed ($operation $value)))
      (scope-late $value))
    skipped))
(= (scope-publish $value)
  (let $_ (add-atom &self (= (scope-late $value) first))
    (add-atom &self (= (scope-late $value) second))))
!(collapse (scope-install scope-publish moon))
!(collapse (match &self (ScopeInstall $item) $item))

;; The unchecked arrow selects ordinary operand visits. Each second operand
;; runs after its first answer, including duplicate answers.
(: scope-unchecked (-> %Undefined% %Undefined% %Undefined%))
(= (scope-unchecked $left $right) (Scoped $left $right))
(= (scope-first)
  (let $_ (add-atom &self (ScopeArgument first)) (superpose (a a b))))
(= (scope-second)
  (let $_ (add-atom &self (ScopeArgument second)) done))
!(collapse (scope-unchecked (scope-first) (scope-second)))

;; The held declaration keeps the same expression as syntax.
(: scope-held (-> Atom %Undefined%))
(= (scope-held $value) $value)
!(scope-held (scope-first))
!(collapse (match &self (ScopeArgument $item) $item))

;; The first operand changes the selected declaration. The entered call
;; finishes using its earlier demand, while the next call holds its operand.
(: scope-live-type (-> %Undefined% %Undefined%))
(= (scope-live-type $value) $value)
(= (scope-type-change $value)
  (let $_ (remove-atom &self (: scope-live-type (-> %Undefined% %Undefined%)))
    (let $_ (add-atom &self (: scope-live-type (-> Atom %Undefined%)))
      $value)))
!(scope-live-type (scope-type-change kept))
!(scope-live-type (scope-type-change held))

;; The reached prefix writes data. The other branch could change the theory
;; but stays untaken. The open argument keeps the leaf's duplicate answers.
(= (scope-ready-prefix $value)
  (let $_ (add-atom &self (ScopeReady $value)) observed))
(= (scope-ready-outer $value)
  (if (== (get-metatype $value) Symbol)
    (let $receipt (scope-ready-prefix $value) (scope-ready-leaf $value $local))
    (add-atom &self (= (scope-untaken) changed))))
(= (scope-ready-leaf $value a) (One $value))
(= (scope-ready-leaf $value a) (One $value))
(= (scope-ready-leaf $value b) (Two $value))
!(collapse (scope-ready-outer token))
!(collapse (match &self (ScopeReady $item) $item))
!(collapse (match &self (= (scope-untaken) $item) $item))

;; A structural pattern can bind slots and check repeated use of a slot.
(= (scope-structural $tag $source)
  (if (== (get-metatype $tag) Symbol)
    (let (Pair $first $second) $source
      (let* ((($left $right) $second)
             ($left $right))
        (kept $first $left)))
    skipped))
!(collapse (scope-structural token (Pair x (a a))))
!(collapse (scope-structural token (Pair x (a b))))

;; Both projections preserve the caller variable until a later binding.
(= (scope-projections $tag)
  (if (== (get-metatype $tag) Symbol)
    (let $seq ((Info $open) $open tail)
      (let* (($front (car-atom $seq))
             ($suffix (cdr-atom $seq))
             ($open final))
        (seen $front $suffix)))
    skipped))
!(scope-projections token)

;; A computed binder visits its effects before the producer in both forms.
(= (scope-pattern-read $stamp)
  (let $_ (add-atom &self (ScopeBinding $stamp pattern)) (Shape 5)))
(= (scope-pattern-value $stamp)
  (let $_ (add-atom &self (ScopeBinding $stamp producer)) (Shape 5)))
(= (scope-pattern-order $tag)
  (if (== (get-metatype $tag) Symbol)
    (let (scope-pattern-read let-form) (scope-pattern-value let-form)
      (let* (((scope-pattern-read let-star) (scope-pattern-value let-star)))
        written-order))
    skipped))
!(scope-pattern-order token)
!(collapse (match &self (ScopeBinding let-form $step) $step))
!(collapse (match &self (ScopeBinding let-star $step) $step))

;; A strict register primitive retains the ordered operand visits. The
;; metatype observations still run through PeTTa after each committed write.
(= (scope-register-operand $tag $value)
  (let $_ (add-atom &self (ScopeRegisterVisit $tag)) $value))
(= (scope-register-compare $value)
  (if (== (get-metatype (scope-register-operand left $value))
          (get-metatype (scope-register-operand right token)))
    same
    different))
!(scope-register-compare 2)
!(scope-register-compare token)
!(collapse (match &self (ScopeRegisterVisit $item) $item))

(= (scope-register-produce $tag)
  (let $_ (add-atom &self (ScopeRegisterBag $tag))
    (superpose (token token 2))))
(= (scope-register-duplicates $tag)
  (if (== (get-metatype (scope-register-produce $tag)) Symbol)
    yes
    no))
!(collapse (scope-register-duplicates first))
!(collapse (match &self (ScopeRegisterBag $item) $item))

;; A computed head may be callable or data. The ready application observes
;; the callee after the ordinary argument effects have been committed.
(= (scope-computed-head-operand $tag $val)
  (let $_ (add-atom &self (ScopeApplicationVisit $tag)) $val))
(= (scope-computed-target $terms) (installed $terms))
(= (scope-computed-head $tag $seq)
  (if (== $seq ()) skipped
    (let $value ((car-atom $seq) (scope-computed-head-operand $tag (cdr-atom $seq)))
      (ScopeComputed $value))))
!(scope-computed-head alpha-token (quote (scope-computed-target value)))
!(scope-computed-head beta-token (quote ((pair item) value)))
!(collapse (match &self (ScopeApplicationVisit $item) $item))

(= (scope-publish-computed-callee $value)
  (let $_ (add-atom &self (= (scope-computed-new $terms) (created $terms))) $value))
(= (scope-computed-mutating $seq)
  (if (== $seq ()) skipped
    (let $value ((car-atom $seq) (scope-publish-computed-callee (cdr-atom $seq)))
      (ScopeComputed $value))))
!(scope-computed-mutating (quote (scope-computed-new value)))

;; A different root arity decides inequality while the field is open.
(= (scope-arity-open $tag)
  (if (== (get-metatype $tag) Symbol)
    (let $group (ArityCell $hole)
      (let $receipt (if (== $group ()) absent present)
        (let $hole $tag (Observed $receipt $hole))))
    skipped))
!(scope-arity-open alpha-token)

;; Equal root arities leave the comparison to the exact value observer.
(= (scope-arity-same $tag)
  (if (== (get-metatype $tag) Symbol)
    (let $group (ArityCell $hole)
      (let $before (== $group (ArityCell filled))
        (let $hole filled
          (Observed $before (== $group (ArityCell filled))))))
    skipped))
!(scope-arity-same alpha-token)

;; The first field writes once and yields duplicate answers. Each reached
;; second field reads that write and retains the original lexical value.
(= (scope-constructor-first $tag $captured)
  (let $_ (add-atom &self (ScopeConstructorVisit $tag first))
    (superpose ((Captured $captured one) (Captured $captured one) (Captured $captured two)))))
(= (scope-constructor-second $tag)
  (let $_ (add-atom &self (ScopeConstructorVisit $tag second))
    (match &self (ScopeConstructorVisit $tag first) (Available $tag))))
(= (scope-typed-constructor $tag $captured)
  (if (== (get-metatype $tag) Symbol)
    (: (scope-constructor-first $tag $captured)
       (-> (scope-constructor-second $tag) $captured))
    skipped))
!(collapse (scope-typed-constructor typed held))
!(collapse (match &self (ScopeConstructorVisit typed $order) $order))

;; An incompatible destination fails before the field effects.
!(collapse (let (OtherShape $value) (scope-typed-constructor blocked held) $value))
!(collapse (match &self (ScopeConstructorVisit blocked $order) $order))

;; The open caller retains the alias through an entered constructor. The
;; second field sees the variable before the outer continuation binds it.
(= (scope-entered-constructor $tag $captured)
  (if (== (get-metatype $tag) Symbol)
    (: (let $_ (add-atom &self (ScopeConstructorVisit $tag first))
         (superpose ((Captured $captured one) (Captured $captured one) (Captured $captured two))))
       (get-metatype $captured))
    skipped))
!(collapse (let $constructed (scope-entered-constructor entered $alias)
  (let $alias held $constructed)))
!(collapse (match &self (ScopeConstructorVisit entered $order) $order))

;; The tail call enters with its caller's open capture. The rejecting
;; alternative has already written once when it reaches authored empty.
;; The later alternatives retain their order and duplicate answers.
(= (scope-tail-entry $tag $capture) (scope-tail-target $tag $capture))
(= (scope-tail-test $tag)
  (let $_ (add-atom &self (ScopeTailVisit $tag rejected)) True))
(= (scope-tail-target $tag $capture)
  (if (scope-tail-test $tag) (empty) wrong))
(= (scope-tail-target $tag $capture)
  (let $_ (add-atom &self (ScopeTailVisit $tag first)) (Tail $capture one)))
(= (scope-tail-target $tag $capture) (Tail $capture one))
(= (scope-tail-target $tag $capture) (Tail $capture two))
!(once (let $result (scope-tail-entry once $open) (let $open saved $result)))
!(collapse (match &self (ScopeTailVisit once $visit) $visit))
!(collapse (let $result (scope-tail-entry all $open) (let $open kept $result)))
!(collapse (match &self (ScopeTailVisit all $visit) $visit))

;; The same spelling inside quote is an answer.
(= (scope-tail-data $tag)
  (if (== (get-metatype $tag) Symbol) (quote (empty)) (empty)))
!(collapse (scope-tail-data quoted))
