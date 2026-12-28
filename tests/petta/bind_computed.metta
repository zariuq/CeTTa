; bind!/2 evaluates its second operand under ordinary PeTTa argument demand and
; matches the resulting value against (new-state $v), rather than requiring a
; literal syntactic (new-state ...) wrapper.
(= (mk-state $n) (new-state $n))
(= (mk-space) (new-space))
(= (eff $tag $val) (let $_ (add-atom &self (eff $tag)) $val))
(= (err-kind $e)
   (case $e
     (((Error $kind $ctx) (err $kind))
      ($other (ok $other)))))
(= (bind-in-eq $k $n)
   (let $_ (bind! $k (mk-state $n)) (get-state $k)))
(= (oem-chg-false $k $v) (let false (change-state! $k $v) ok))
(= (oem-chg-pat $pat $k $v) (let $pat (change-state! $k $v) ok))
(= (oem-chg-var $k $v) (let $r (change-state! $k $v) ($r (get-state $k))))
(= (oem-chg-alias $x) (let $x (change-state! $x 77) ($x (get-state true))))

; Computed new-state wrappers: helper call, conditional, variable, nested state,
; and call inside an equation body.
!(helper (collapse (let $r (bind! &a (mk-state 42)) ($r (get-state &a)))))
!(cond-true (collapse (let $r (bind! &c (if true (new-state 10) (new-state 20))) ($r (get-state &c)))))
!(var-wrapper (collapse (let $w (new-state 9) (let $r (bind! &v $w) ($r (get-state &v))))))
!(nested-effect (collapse (let $r (bind! &n1 (new-state (eff n1 (+ 20 22)))) ($r (get-state &n1)))))
!(nested-state (collapse (let $r (bind! &n2 (mk-state (new-state 3))) ($r (get-state &n2)))))
!(in-eq (bind-in-eq &eq 99))

; Side effects in the second operand run before state publication.
!(eff-state (collapse (let $r (bind! &b (eff b (new-state 7))) ($r (get-state &b)))))
!(eff-state-seen (collapse (match &self (eff b) b)))

; Nondeterminism: superposed wrappers, mixed non-state/state branches,
; superposed payloads, and superposed names.
!(super-wrap (collapse (let $r (bind! &s (superpose ((new-state 1) (new-state 2)))) ($r (get-state &s)))))
!(super-mix (collapse (let $r (bind! &mix (superpose (42 (new-state 99) bad (new-state 100)))) ($r (get-state &mix)))))
!(super-payload (collapse (let $r (bind! &in (new-state (superpose (10 20)))) ($r (get-state &in)))))
!(super-names (collapse (let $r (bind! (superpose (&sn1 &sn2)) (superpose ((mk-state 1) (mk-state 2))))
                          ($r (err-kind (catch (get-state &sn1))) (err-kind (catch (get-state &sn2)))))))

; Left-to-right operand order, rebinding an existing &name without dereferencing,
; and first-argument error preventing second-argument evaluation.
!(order-run (collapse (let $r (bind! (eff ord-name &ord) (eff ord-val (mk-state 5))) ($r (get-state &ord)))))
!(order-seen (collapse (match &self (eff $x) $x)))
!(rebind (collapse (let $_ (bind! &rebind (new-state 1))
                     (let $r (bind! &rebind (mk-state 2)) ($r (get-state &rebind))))))
!(err-arg1 (collapse (err-kind (catch (bind! (length 42) (eff err-arg2 (mk-state 1)))))))
!(err-arg1-skip (collapse (match &self (eff err-arg2) err-arg2)))

; Value/code boundary: a quoted (new-state ...) value is not re-evaluated.
!(quoted-var (collapse (let $w (quote (new-state (+ 1 2)))
                         (let $r (bind! &q1 $w) ($r (get-state &q1))))))
!(quoted-lit (collapse (let $r (bind! &q2 (quote (new-state (+ 1 2)))) ($r (get-state &q2)))))

; Open variable in second operand unifies with (new-state $v).
!(open-var (collapse (let $r (bind! &uvar $x)
                       (let (new-state $v) $x ($r (is-var $v) (is-var (get-state &uvar)))))))
!(open-var-bad-name (collapse (err-kind (catch (bind! 5 $unbound)))))

; Partial application and dynamic head dispatch.
!(partial-bind (collapse (let $b (bind! &p1) (let $r ($b (mk-state 123)) ($r (get-state &p1))))))
!(dynamic-bind (collapse (let $f bind! (let $r ($f &p2 (mk-state 456)) ($r (get-state &p2))))))

; Control and concurrency contexts: progn, prog1, map-atom, foldall,
; transaction (commit and rollback), and hyperpose worker isolation.
!(ctx-progn (collapse (progn (bind! &hp1 (mk-state 41)) (get-state &hp1))))
!(ctx-prog1 (collapse (prog1 (bind! &hp2 (mk-state 42)) (get-state &hp2))))
!(ctx-map (collapse (map-atom (1 2) $x (let $_ (bind! &hp3 (mk-state $x)) (get-state &hp3)))))
!(ctx-foldall (collapse (foldall + (let $_ (bind! &hp4 (mk-state (superpose (1 2)))) (get-state &hp4)) 0)))
!(ctx-txn-ok (collapse (transaction (let $_ (bind! &tx1 (mk-state 77)) (get-state &tx1)))))
!(ctx-txn-ok-after (get-state &tx1))
!(ctx-txn-fail (collapse (transaction (let $_ (bind! &tx2 (mk-state 88)) (empty)))))
!(ctx-txn-fail-after (get-state &tx2))
!(ctx-hyperpose (msort (collapse (hyperpose ((let $_ (bind! &hw (mk-state 1)) (get-state &hw))
                                             (let $_ (bind! &hw (mk-state 2)) (get-state &hw)))))))
!(ctx-hyperpose-parent (err-kind (catch (get-state &hw))))

; Computed space held inside a computed new-state, and non-binding computed space.
!(state-holding-space (collapse (let $_ (bind! &scell (mk-state (let $s (new-space)
                                                                  (let $_ (add-atom $s (item 1)) $s))))
                                  (match (get-state &scell) (item $x) $x))))
!(nonbind-mk-space (collapse (bind! &sp1 (mk-space))))
!(nonbind-eff-space (collapse (bind! &sp2 (eff sp-eff (new-space)))))
!(nonbind-eff-space-seen (collapse (match &self (eff sp-eff) sp-eff)))

; Negative / failure / error cases.
!(nonbind-lit (collapse (bind! &nb1 42)))
!(nonbind-lit-read (collapse (err-kind (catch (get-state &nb1)))))
!(nonbind-eff (collapse (bind! &nb2 (eff nb-eff 42))))
!(nonbind-eff-seen (collapse (match &self (eff nb-eff) nb-eff)))
!(nonbind-eff-read (collapse (err-kind (catch (get-state &nb2)))))
!(empty-arg2 (collapse (bind! &emp (empty))))
!(empty-arg2-read (collapse (err-kind (catch (get-state &emp)))))
!(wrong-arity-0 (collapse (bind! &wa1 (new-state))))
!(wrong-arity-2 (collapse (bind! &wa2 (new-state 1 2))))
!(err-arg2 (collapse (err-kind (catch (bind! &z (length 42))))))
!(err-arg2-read (collapse (err-kind (catch (get-state &z)))))
!(bad-name-nonstate-lit (collapse (catch (bind! 5 not-a-new-state))))
!(bad-name-nonstate-eff (collapse (catch (bind! 5 (eff bad-ns 42)))))
!(bad-name-nonstate-eff-seen (collapse (match &self (eff bad-ns) bad-ns)))
!(bad-name-state-eff (collapse (err-kind (catch (bind! 5 (eff bad-st (mk-state 1)))))))
!(bad-name-state-eff-seen (collapse (match &self (eff bad-st) bad-st)))
!(unbound-name-nonstate (collapse (catch (bind! $u 42))))
!(unbound-name-state (collapse (err-kind (catch (bind! $u (mk-state 1))))))

; Concrete result destination incompatible with true fails without writing or
; raising a name error, after evaluating operand effects.
!(dest-true (collapse (let true (bind! &u1 (mk-state 11)) (get-state &u1))))
!(dest-false (collapse (let false (bind! &u2 (eff u2-eff (mk-state 22))) (get-state &u2))))
!(dest-false-eff (collapse (match &self (eff u2-eff) u2-eff)))
!(dest-false-read (collapse (err-kind (catch (get-state &u2)))))
!(dest-false-bad-name (collapse (catch (let false (bind! 5 (mk-state 10)) ok))))

; Dynamic and partial dispatch preserve DispatchErrorScope recovery on errors.
!(dyn-bind-err (collapse (catch (let $op bind! ($op 5 (mk-state 99))))))
!(partial-bind-err (collapse (catch (let $b (bind! 5) ($b (mk-state 99))))))
!(dyn-chg-err (collapse (catch (let $op change-state! ($op 5 99)))))
!(dyn-get-err (collapse (catch (let $op get-state ($op &never-defined)))))

; Open-head and open-cons second operands unify relationally with (new-state $v).
!(open-head (collapse (let $r (bind! &oh1 (quote ($h 42))) ($r $h (get-state &oh1)))))
!(open-cons-head (collapse (let $r (bind! &oc1 (cons-atom $h (42))) ($r $h (get-state &oc1)))))
!(open-cons-tail (collapse (let $r (bind! &oc2 (cons-atom new-state $t)) ($r (is-var $t) (is-var (get-state &oc2))))))
!(open-cons-tail2 (collapse (let $r (bind! &oc3 (cons-atom new-state (cons-atom 42 $t))) ($r $t (get-state &oc3)))))
!(open-cons-both (collapse (let $r (bind! &oc4 (cons-atom $h $t)) ($r $h (is-var (get-state &oc4))))))
!(open-cons-bad-tail (collapse (bind! &oc5 (cons-atom new-state (42 99)))))
!(open-cons-bad-tail-read (collapse (err-kind (catch (get-state &oc5)))))
!(open-cons-bad-head (collapse (bind! &oc6 (cons-atom foo $t))))
!(open-cons-bad-name (collapse (err-kind (catch (bind! 5 (cons-atom $h (42)))))))

; Aliased variables unify with true before writing or validating the state name,
; and catch rolls back destination bindings on raised errors.
!(alias-chg (collapse (let $x (change-state! $x 42) ($x (get-state true)))))
!(alias-bind (collapse (let $x (bind! $x (mk-state 43)) ($x (get-state true)))))
!(alias-val-bind (collapse (let $x (bind! &av1 $x) $x)))
!(alias-val-bind-read (collapse (err-kind (catch (get-state &av1)))))
!(alias-val-chg (collapse (let $x (change-state! &av2 $x) ($x (get-state &av2)))))
!(catch-rollback (collapse (let $e (catch (let $r (bind! 5 (mk-state 100)) $r)) ((is-var $r) (err-kind $e)))))

; Caught Error terms are ordinary PeTTa data: stored when expected matches true
; and rejected without writing when expected is incompatible.
!(err-data-bind-ok (collapse (let $e (catch (get-state &never-defined)) (let $r (bind! &ed1 (new-state $e)) ($r (err-kind (get-state &ed1)))))))
!(err-data-bind-false (collapse (let $e (catch (get-state &never-defined)) (let false (bind! &ed2 (new-state $e)) ok))))
!(err-data-bind-false-read (collapse (err-kind (catch (get-state &ed2)))))
!(err-data-chg-ok (collapse (let $e (catch (get-state &never-defined)) (let $r (change-state! &ed3 $e) ($r (err-kind (get-state &ed3)))))))
!(err-data-chg-false (collapse (let $_ (bind! &ed4 (new-state init)) (let $e (catch (get-state &never-defined)) (let false (change-state! &ed4 $e) ok)))))
!(err-data-chg-false-read (get-state &ed4))

; Dynamic capital-T True symbol does not unify with true.
!(dyn-True-bind (collapse (let $t (atom_concat T rue) (let $t (bind! &dt1 (mk-state 1)) (get-state &dt1)))))
!(dyn-True-bind-read (collapse (err-kind (catch (get-state &dt1)))))
!(dyn-True-chg (collapse (let $_ (bind! &dt2 (new-state init)) (let $t (atom_concat T rue) (let $t (change-state! &dt2 after) ok)))))
!(dyn-True-chg-read (get-state &dt2))
!(dyn-True-bad-name (collapse (catch (let $t (atom_concat T rue) (let $t (bind! 5 (mk-state 1)) ok)))))

; Open-equation machine change-state! matches destination before mutating.
!(oem-init (bind! &oem1 (new-state init)))
!(oem-false (collapse (oem-chg-false &oem1 changed)))
!(oem-false-after (get-state &oem1))
!(oem-false-bad (collapse (catch (oem-chg-false 5 changed))))
!(oem-dyn-True (collapse (let $t (atom_concat T rue) (oem-chg-pat $t &oem1 changed))))
!(oem-dyn-True-after (get-state &oem1))
!(oem-ok (oem-chg-var &oem1 updated))
!(oem-alias (collapse (oem-chg-alias $y)))

; Quoted (new-space) values stay non-state data even under extended profiles,
; and user-defined new-space equations at their own arities evaluate normally.
!(quoted-space-var (collapse (let $w (quote (new-space)) (bind! &qsp1 $w))))
!(quoted-space-lit (collapse (bind! &qsp2 (quote (new-space)))))
!(quoted-space-dyn (collapse (let $f bind! (let $w (quote (new-space)) ($f &qsp3 $w)))))
!(quoted-space-partial (collapse (let $b (bind! &qsp4) (let $w (quote (new-space)) ($b $w)))))
(= (new-space $x) (new-state $x))
!(user-new-space-bind (collapse (let $r (bind! &usp1 (new-space 42)) ($r (get-state &usp1)))))
!(user-new-space-var (collapse (let $w (new-space 43) (let $r (bind! &usp2 $w) ($r (get-state &usp2))))))
!(user-new-space-arity0 (collapse (let $s (new-space) (let $_ (add-atom $s (item 9)) (match $s (item $x) $x)))))

; The empty list and the word with the same spelling name different states.
!(list-absent (err-kind (catch (get-state ()))))
!(list-bind (bind! () (new-state 101)))
!(word-bind (bind! (atom_concat "(" ")") (new-state 202)))
!(list-first (get-state ()))
!(word-first (get-state (atom_concat "(" ")")))
!(list-in-rule (oem-chg-var () 303))
!(list-txn (transaction (let $_ (change-state! () 404) (get-state ()))))
!(list-after (get-state ()))
!(word-after (get-state (atom_concat "(" ")")))
!(not-a-name (err-kind (catch (change-state! (nonempty) 505))))
!(list-still (get-state ()))
