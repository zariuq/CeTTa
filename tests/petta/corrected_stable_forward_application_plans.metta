; Settled application/revision probe derived from corrected stable forward_application_plans.
; An equation's head fixes its arity: a partial its body returns is the call's
; value, and applying it is an application of its own.
(= (fap-pair $x $y) (pair $x $y))
(= (fap-full) ((fap-forward 1) 2))
(= (fap-forward $x) (fap-pair $x))
!(test (fap-full) (pair 1 2))

(: fap-typed (-> Number Number Number))
(= (fap-add $x $y) (+ $x $y))
(= (fap-early) (fap-typed 40))
(= (fap-typed $x) (fap-add $x))
!(test ((fap-early) 2) 42)

; Until the body exists, preserve the expression without a final-result guard.
(: fap-not-yet (-> Number Number Number))
(= (fap-pending $x) (fap-not-yet $x))
!(test (fap-pending 40) (quote (fap-not-yet 40)))
(= (fap-not-yet $x) (fap-add $x))
!(test ((fap-pending 40) 2) 42)

; A returned partial flows through more than one forward alias.
(= (fap-chain-user) ((fap-first 40) 2))
(= (fap-first $x) (fap-second $x))
(= (fap-second $x) (fap-base $x))
(= (fap-base $x $y) (+ $x $y))
!(test (fap-chain-user) 42)

; Earlier and later consumers follow removal and a new executable interface.
(= (fap-before) (fap-target 5))
(= (fap-target $x) (+ $x 1))
(= (fap-after) (fap-target 5))
!(test (fap-before) 6)
!(test (fap-after) 6)
!(remove-atom &self (= (fap-target $x) (+ $x 1)))
!(test (fap-before) (quote (fap-target 5)))
!(test (fap-after) (quote (fap-target 5)))
!(add-atom &self (= (fap-target $x $y) (+ $x $y)))
!(test ((fap-before) 2) 7)
!(test ((fap-after) 2) 7)

; An argument can install a forward body while its caller is already running.
(: fap-inflight-target (-> Number Number Number))
(= (fap-inflight)
   (let $u (add-atom &self (= (fap-inflight-target $x) (fap-add $x)))
     (fap-inflight-target 40)))
!(test ((fap-inflight) 2) 42)
(= (fap-inflight-target $x) (fap-add $x))

; Saturated delegation follows only the called source arity, not a shorter
; overload of the same name; surplus arguments are an over-application.
(= (fap-delegate $x $options) done)
(= (fap-delegate $x) (fap-delegate $x ()))
!(test (fap-delegate 1) done)
!(test (let (Error $reason $context) (catch (fap-delegate 1 2 3)) rejected) rejected)
(= (fap-loop $x) (fap-loop $x))
!(test (let (Error $reason $context) (catch (fap-loop 1 2)) rejected) rejected)

; A reached application checks its width. Previously completed partials
; keep their effects, and dispatch through a value still takes its inputs.
(= (touch $tag) (let $_ (add-atom &self (seen $tag)) 7))
(= (single $x) $x)
!(test (repr (catch (single (empty) (touch skipped))))
       "(Error (domain_error (function_input_arities single (1)) 2) none)")
!(test (repr (catch (single 1 (/ 1 0))))
       "(Error (domain_error (function_input_arities single (1)) 2) none)")
!(test (if false (single 1 2) ok) ok)
!(test (repr (catch ((fap-pair (touch first)) (touch second) 3)))
       "(Error (domain_error (function_input_arities fap-pair (2)) 3) none)")
!(test (repr (catch ((once (fap-pair 1)) (touch unused) 3)))
       "(Error (domain_error (function_input_arities fap-pair (2)) 3) none)")
!(test (let $p (fap-pair 1) (repr (catch ($p (touch partial) 3))))
       "(Error (domain_error (function_input_arities fap-pair (2)) 3) none)")
!(test (let $f fap-pair (repr (catch (($f 1) (touch variable) 3))))
       "(Error (domain_error (function_input_arities fap-pair (2)) 3) none)")
!(test (repr (catch (reduce (single 1 (touch dispatch)))))
       "(Error (domain_error (function_input_arities single (1)) 2) none)")
!(test (repr (catch (size-atom (collapse (single 1 (touch counted))))))
       "(Error (domain_error (function_input_arities single (1)) 2) none)")
!(test (sort-atom (collapse (match &self (seen $tag) $tag)))
       (quote (dispatch first partial variable)))
