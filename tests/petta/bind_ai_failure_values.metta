!(ai:experiment failure-values)
; Under AI failure-values, caught and constructed (Error ...) terms are
; ordinary data for named state (stored by change-state! and (new-state $e),
; rejected by bare bind!, and preserved across transaction and reads), while
; live (uncaught) (Error ...) failures still stop state writes and bindings.
(= (ai-oem-chg $k $v) (let $r (change-state! $k $v) ($r (get-state $k))))
(= (ai-err-kind $e)
   (case $e
     (((Error $kind $ctx) (err $kind))
      ($other (ok $other)))))

; Caught and constructed Error data: change-state!, bare bind!, wrapped bind!,
; and transaction.
!(caught-chg (let $e (catch (Error src (Forbidden refused)))
               (let $r (change-state! &c1 $e) ($r (get-state &c1)))))
!(caught-bind-bare (let $e (catch (Error src (Forbidden refused)))
                     (collapse (bind! &b1 $e))))
!(caught-bind-bare-read (ai-err-kind (catch (get-state &b1))))
!(cons-bind-bare (let $e (cons-atom Error (src (Forbidden refused)))
                   (collapse (bind! &b2 $e))))
!(cons-bind-bare-read (ai-err-kind (catch (get-state &b2))))
!(caught-bind-ns (let $e (catch (Error src (Forbidden refused)))
                   (let $r (bind! &b3 (new-state $e)) ($r (get-state &b3)))))
!(cons-bind-ns (let $e (cons-atom Error (src (Forbidden refused)))
                 (let $r (bind! &b4 (new-state $e)) ($r (get-state &b4)))))
!(caught-chg-txn (let $e (catch (Error src (Forbidden refused)))
                   (collapse (transaction (let $r (change-state! &t1 $e) ($r (get-state &t1)))))))
!(caught-bind-txn (let $e (catch (Error src (Forbidden refused)))
                    (collapse (transaction (let $r (bind! &t2 (new-state $e)) ($r (get-state &t2)))))))

; Knock-on probes on caught Error data: destination matching (note: under AI
; failure-values, let/let* evaluate the producer before matching its pattern),
; open-cons, dynamic/partial dispatch, equation body (OEM), and boxed error.
!(caught-let-true (let $e (catch (Error src (Forbidden refused)))
                    (let true (change-state! &k1 $e) (get-state &k1))))
!(caught-let-err-reject (let $_ (bind! &k2 (new-state init))
                          (let $e (catch (Error src (Forbidden refused)))
                            ((collapse (let (Error $w $d) (change-state! &k2 $e) matched))
                             (get-state &k2)))))
!(caught-dif-reject (let $_ (bind! &k3 (new-state init))
                      (let $e (catch (Error src (Forbidden refused)))
                        ((collapse (let* (($_ (translatePredicate (dif $r true)))
                                          ($r (change-state! &k3 $e))) ok))
                         (get-state &k3)))))
!(caught-open-cons (let $e (catch (Error src (Forbidden refused)))
                     (let $r (bind! &k4 (cons-atom new-state (cons-atom $e $t)))
                       ($r $t (get-state &k4)))))
!(caught-dyn-bind-bare (let $f bind!
                         (let $e (catch (Error src (Forbidden refused)))
                           (collapse ($f &k5 $e)))))
!(caught-dyn-bind-ns (let $f bind!
                       (let $e (catch (Error src (Forbidden refused)))
                         (let $r ($f &k6 (new-state $e)) ($r (get-state &k6))))))
!(caught-partial-bind-bare (let $b (bind! &k7)
                             (let $e (catch (Error src (Forbidden refused)))
                               (collapse ($b $e)))))
!(caught-partial-bind-ns (let $b (bind! &k8)
                           (let $e (catch (Error src (Forbidden refused)))
                             (let $r ($b (new-state $e)) ($r (get-state &k8))))))
!(caught-oem-chg (let $e (catch (Error src (Forbidden refused)))
                   (ai-oem-chg &k9 $e)))
!(caught-boxed-txn (let $e (catch (Error src (Forbidden refused)))
                     (collapse (transaction (let $r (change-state! &k10 (Box $e))
                                              (let (Box $v) (get-state &k10) ($r $v)))))))

; Nested evaluated Error data preserved across transaction reads, writes,
; nested transactions, and transaction exit (stays inert when unboxed).
!(txn-nested-read
   (let $_ (change-state! &n_out (box (catch (Error a (Fault b)))))
     (collapse
       (transaction
         (let (box $u) (get-state &n_out)
           (let $r (change-state! &n_in $u)
             ($r (collapse (bind! &n_in_b $u)) (get-state &n_in))))))))
!(txn-nested-write-outside
   (let $_ (collapse (transaction (change-state! &n_wr (box (catch (Error c (Fault d)))))))
     (let (box $u) (get-state &n_wr)
       (let $r (change-state! &n_esc $u)
         ($r (collapse (bind! &n_esc_b $u)) (get-state &n_esc))))))
!(txn-nested-cons-outside
   (let $_ (collapse (transaction (change-state! &n_cwr (box (cons-atom Error (e (Fault f)))))))
     (let (box $u) (get-state &n_cwr)
       (let $r (change-state! &n_cesc $u)
         ($r (collapse (bind! &n_cesc_b $u)) (get-state &n_cesc))))))
!(txn-exit-nested
   (let (box $u) (transaction (transaction (box (catch (Error ex (Fault exit))))))
     (let $r (change-state! &n_ex $u)
       ($r (collapse (bind! &n_ex_b $u)) (get-state &n_ex)))))

; Live (uncaught) Error failures preserve WriteStop / BindStop / OemWriteStop
; without mutating state (including inside boxed transaction expressions).
!(let $_ (bind! &ws (new-state before))
   (let $f (catch (change-state! &ws (Error write (Forbidden denied))))
     (WriteStop $f (get-state &ws))))
!(let $_ (bind! &bs1 (new-state before))
   (let $f (catch (bind! &bs1 (Error bind (Forbidden denied))))
     (BindStop-bare $f (get-state &bs1))))
!(let $_ (bind! &bs2 (new-state before))
   (let $f (catch (bind! &bs2 (new-state (Error bind-ns (Forbidden denied)))))
     (BindStop-ns $f (get-state &bs2))))
!(let $_ (bind! &ows (new-state before))
   (let $f (catch (ai-oem-chg &ows (Error oem-write (Forbidden denied))))
     (OemWriteStop $f (get-state &ows))))
!(let $_ (bind! &tws (new-state before))
   (let $f (catch (transaction (change-state! &tws (Error txn-write (Forbidden denied)))))
     (TxnWriteStop $f (get-state &tws))))
!(let $_ (bind! &tnws (new-state before))
   (let $f (catch (transaction (change-state! &tnws (box (Error txn-nested (Forbidden denied))))))
     (TxnNestedWriteStop $f (get-state &tnws))))
