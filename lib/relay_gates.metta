; Addressed pure gate decisions. A positive or negative result here
; conveys no authority for an external action. A closed-world decision
; algorithm must not turn a missing rule or an exhausted search into a vote.
!(import! &self lists (cons List nil))
!(import! &self identity (cong sym trans))

(: Vote (Inductive 0 (Sort 0) (Constructors (pass Vote) (veto Vote))))

(: both (Definition (Pi x Vote (Pi y Vote Vote))
   (fn x (fn y (IndG Vote (Params) (fn v Vote)
     (Cases (Case pass y) (Case veto veto)) (Indices) x)))))

(: decide (Definition
  (Pi C (Sort 0) (Pi ctx C (Pi gates (List (Pi state C Vote)) Vote)))
  (fn C (fn ctx (fn gates
    (IndG List (Params (Pi state C Vote)) (fn gs Vote)
      (Cases (Case nil pass)
             (Case cons (fn g (fn tail (fn rest (Ref both (App g ctx) rest))))))
      (Indices) gates))))))

; The index names the whole policy and its input. Paths through
; that policy distinguish positions even with repeated gates.
(: Objection (Inductive 2
  (Pi C (Sort 0) (Pi ctx C (Pi gates (List (Pi s C Vote)) (Sort 0))))
  (Constructors
    (here (Pi C (Sort 0) (Pi ctx C
      (Pi g (Pi s C Vote) (Pi tail (List (Pi s C Vote))
        (Pi reason (Id Vote (App g ctx) veto)
          (Objection C ctx (cons (Pi s C Vote) g tail))))))))
    (later (Pi C (Sort 0) (Pi ctx C
      (Pi g (Pi s C Vote) (Pi tail (List (Pi s C Vote))
        (Pi witness (Objection C ctx tail)
          (Objection C ctx (cons (Pi s C Vote) g tail)))))))))))

(: veto-right (Definition (Pi v Vote (Id Vote (Ref both v veto) veto))
  (fn v (IndG Vote (Params) (fn w (Id Vote (Ref both w veto) veto))
    (Cases (Case pass (Refl veto)) (Case veto (Refl veto))) (Indices) v))))

(: veto-holds (Definition
  (Pi C (Sort 0) (Pi ctx C (Pi gates (List (Pi s C Vote))
    (Pi witness (Objection C ctx gates) (Id Vote (Ref decide C ctx gates) veto)))))
  (fn C (fn ctx (fn gates (fn witness
    (IndG Objection (Params C ctx)
      (fn gs (fn reason (Id Vote (Ref decide C ctx gs) veto)))
      (Cases
        (Case here (fn g (fn tail (fn proof
          (Ref cong Vote Vote (fn v (Ref both v (Ref decide C ctx tail))) (App g ctx) veto proof)))))
        (Case later (fn g (fn tail (fn child (fn ih
          (Ref trans Vote
            (Ref both (App g ctx) (Ref decide C ctx tail)) (Ref both (App g ctx) veto) veto
            (Ref cong Vote Vote (fn v (Ref both (App g ctx) v)) (Ref decide C ctx tail) veto ih)
            (Ref veto-right (App g ctx)))))))))
      (Indices gates) witness)))))))

; Computing and explaining can be separate. This result is indexed
; by the actual decision, not a separately asserted answer.
(: Review (Inductive 3
  (Pi C (Sort 0) (Pi ctx C (Pi gs (List (Pi s C Vote)) (Pi v Vote (Sort 0)))))
  (Constructors
    (clear (Pi C (Sort 0) (Pi ctx C (Pi gs (List (Pi s C Vote))
      (Review C ctx gs pass)))))
    (stopped (Pi C (Sort 0) (Pi ctx C (Pi gs (List (Pi s C Vote))
      (Pi why (Objection C ctx gs) (Review C ctx gs veto)))))))))

(: prepend (Definition
  (Pi C (Sort 0) (Pi ctx C (Pi g (Pi s C Vote) (Pi gs (List (Pi s C Vote))
    (Pi v Vote (Pi r (Review C ctx gs v)
      (Review C ctx (cons (Pi s C Vote) g gs) v)))))))
  (fn C (fn ctx (fn g (fn gs (fn v (fn r
    (IndG Review (Params C ctx gs)
      (fn result (fn certificate (Review C ctx (cons (Pi s C Vote) g gs) result)))
      (Cases (Case clear (clear C ctx (cons (Pi s C Vote) g gs)))
             (Case stopped (fn why
               (stopped C ctx (cons (Pi s C Vote) g gs) (later C ctx g gs why)))))
      (Indices v) r)))))))))

(: explain (Definition
  (Pi C (Sort 0) (Pi ctx C (Pi gates (List (Pi s C Vote))
    (Review C ctx gates (Ref decide C ctx gates)))))
  (fn C (fn ctx (fn gates
    (IndG List (Params (Pi s C Vote))
      (fn gs (Review C ctx gs (Ref decide C ctx gs)))
      (Cases (Case nil (clear C ctx (nil (Pi s C Vote))))
             (Case cons (fn g (fn tail (fn rest
               (App (IndG Vote (Params)
                 (fn result (Pi evidence (Id Vote (App g ctx) result)
                   (Review C ctx (cons (Pi s C Vote) g tail)
                     (Ref both result (Ref decide C ctx tail)))))
                 (Cases
                   (Case pass (fn proof (Ref prepend C ctx g tail (Ref decide C ctx tail) rest)))
                   (Case veto (fn proof (stopped C ctx (cons (Pi s C Vote) g tail)
                     (here C ctx g tail proof)))))
                 (Indices) (App g ctx))
                 (Refl (App g ctx))))))))
      (Indices) gates))))))

; If the computation is known to have vetoed, transport its actual
; explanation to that index. Elimination there gives an objection.
(: locate (Definition
  (Pi C (Sort 0) (Pi ctx C (Pi gs (List (Pi s C Vote))
    (Pi denied (Id Vote (Ref decide C ctx gs) veto) (Objection C ctx gs)))))
  (fn C (fn ctx (fn gs (fn denied
    (IndG Review (Params C ctx gs)
      (fn result (fn certificate
        (IndG Vote (Params) (fn v (Sort 0))
          (Cases (Case pass (Review C ctx gs pass)) (Case veto (Objection C ctx gs)))
          (Indices) result)))
      (Cases (Case clear (clear C ctx gs)) (Case stopped (fn why why)))
      (Indices veto)
      (J Vote (Ref decide C ctx gs)
        (fn result (fn path (Review C ctx gs result)))
        (Ref explain C ctx gs) veto denied))))))))

(= (policy:position (here $C $x $g $tail $proof)) 1)
(= (policy:position (later $C $x $g $tail $next)) (+ 1 (policy:position $next)))

(= (policy:replay $C $x $gs $reason)
  (case (type:check (Ref veto-holds $C $x $gs $reason)
                    (Id Vote (Ref decide $C $x $gs) veto))
    (((Checked $T) (Blocked (policy:position $reason)))
     ((Rejected $why $q) (WrongObjection $why))
     ($not-checked (NotEstablished $not-checked)))))

(= (policy:review $C $x $gs)
  (case (Ref explain $C $x $gs)
    (((clear $A $ctx $chain)
      (case (type:check (Refl pass) (Id Vote (Ref decide $C $x $gs) pass))
         (((Checked $T) Allowed)
          ($other (NotEstablished $other)))))
     ((stopped $A $ctx $chain $reason) (policy:replay $C $x $gs $reason))
     ($other (NotEstablished $other)))))

; Approval supplies a positive decision and excludes every addressed
; objection. The latter is a function into the empty type encoded as
; "for any small type A, produce an A". No uniqueness of proofs is used.
(: Clearance (Definition
  (Pi C (Sort 0) (Pi ctx C (Pi gs (List (Pi s C Vote)) (Sort 1))))
  (fn C (fn ctx (fn gs
    (Sigma yes (Id Vote (Ref decide C ctx gs) pass)
      (Pi why (Objection C ctx gs) (Pi A (Sort 0) A))))))))

(: approve (Definition
  (Pi C (Sort 0) (Pi ctx C (Pi gs (List (Pi s C Vote))
    (Pi yes (Id Vote (Ref decide C ctx gs) pass) (Ref Clearance C ctx gs)))))
  (fn C (fn ctx (fn gs (fn yes
    (Pair yes (fn why (fn A
      (J Vote pass
        (fn v (fn e (IndG Vote (Params) (fn w (Sort 0))
            (Cases (Case pass Unit) (Case veto A)) (Indices) v)))
        () veto
        (Ref trans Vote pass (Ref decide C ctx gs) veto
          (Ref sym Vote (Ref decide C ctx gs) pass yes)
          (Ref veto-holds C ctx gs why))))))))))))

; The owner names both the request under review and the rule it permits.
; Keep the actual premise, not a quoted verdict. Issuance checks it and
; binds the grant to the current declaration revision.
(= (policy:with-proof $C $x $gs $yes $rule)
   (quote (Requires (Has (Ref approve $C $x $gs $yes) (Ref Clearance $C $x $gs)) $rule)))

(= (policy:require $C $x $gs $rule)
   (policy:with-proof $C $x $gs (quote (Refl pass)) $rule))

(= (policy:grant $owner $C $x $gs $rule)
   (world:grant $owner (policy:require $C $x $gs $rule)))
