; Bindings learned from or consumed by variable-bearing expressions stored
; in state cells survive canonical call publication, metta lifting, relay
; delivery, nested let wrappers, and moving-GC query-closed checks.

(: Pair (-> Type Type Type))
(: mkp (-> $a $b (Pair $a $b)))
(= (bind-val 1) (mkp 1 "one"))
(= (bind-val 2) (mkp 2 "two"))
(= (read-cell $st) (get-state $st))
(= (mk-one) (mkp 1 "one"))
(= (bind-ind 1) (mk-one))
(= (bind-ind 2) (mkp 2 "two"))

; Direct get-state, compound metta demand, and %Undefined% metta demand.
!(collapse (let $s (new-state (mkp 1 "init"))
   (let $_ (change-state! $s (cons-atom bind-val ($k)))
     (let $r (get-state $s) (res $r $k)))))
!(collapse (let $s (new-state (mkp 1 "init"))
   (let $_ (change-state! $s (cons-atom bind-val ($k)))
     (let $r (metta (get-state $s) (Pair $a $b) &self) (res $r $k $a $b)))))
!(collapse (let $s (new-state (mkp 1 "init"))
   (let $_ (change-state! $s (cons-atom bind-val ($k)))
     (let $r (metta (get-state $s) %Undefined% &self) (res $r $k)))))

; User-defined wrapper (both outbound unification and inbound outer binding).
!(collapse (let $s (new-state (mkp 1 "init"))
   (let $_ (change-state! $s (cons-atom bind-val ($k)))
     (let $r (read-cell $s) (res $r $k)))))
!(collapse (let $s (new-state (mkp 1 "init"))
   (let $_ (change-state! $s (cons-atom bind-val ($k)))
     (let $k 1 (read-cell $s)))))

; Nested let wrapper and indirect closed helper inside stored expression.
!(collapse (let $s (new-state (mkp 1 "init"))
   (let $_ (change-state! $s (cons-atom bind-val ($k)))
     (let $r (let $w 0 (get-state $s)) (res $r $k)))))
!(collapse (let $s (new-state (mkp 1 "init"))
   (let $_ (change-state! $s (cons-atom bind-ind ($k)))
     (let $r (read-cell $s) (res $r $k)))))

; Global state cell read through metta and a nullary wrapper.
!(bind! &sc (new-state (mkp 1 "init")))
(= (read-global) (get-state &sc))
!(collapse (let $_ (change-state! &sc (cons-atom bind-val ($k)))
   (let $r (metta (get-state &sc) (Pair $a $b) &self) (res $r $k $a $b))))
!(collapse (let $_ (change-state! &sc (cons-atom bind-val ($k)))
   (let $r (let $r2 (read-global) $r2) (res $r $k))))

; Late equation on a captured free variable: marked in he/extended, unified
; and propagated through get-state in he-compat/he-dtt.
!(let $s (new-state (late-fv $x))
   (let $_ (add-atom &self (= (late-fv 1) 42))
     (let $r (get-state $s) (pair $x $r))))

; Single-branch unmarked cell inside a nested let under collapse (tests GC
; query_closed + state-read epoch propagation on single-answer let chains).
(= (single-val 1) 42)
!(collapse (let $s (new-state 0)
   (let $_ (change-state! $s (cons-atom single-val ($x)))
     (let $r (let $r2 (get-state $s) $r2) (pair $x $r)))))

; Negative control: a callee that constructs and mutates a cell without
; reading it still drops its local variable bindings on return.
(= (make-and-bind)
   (let $s (new-state (mkp 1 "init"))
     (let $_ (change-state! $s (cons-atom bind-val ($k)))
       (let $k 2 $s))))
!(collapse (let $s (make-and-bind) (get-state $s)))
