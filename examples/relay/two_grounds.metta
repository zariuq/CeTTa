; Two entries report the same vote. A handler sees that vote,
; while an explanation can point to the particular entry.
!(import! &self relay_trails)
!(import! &self relay_gates)

(: votes (Definition (List Vote)
   (cons Vote pass (cons Vote pass (cons Vote veto (nil Vote))))))
(: at-vote (Definition (Pi v Vote (Sort 0))
   (fn v (Occurs Vote v (Ref votes)))))
(: support (Definition (Pi q (Access Nat) (Pi v Vote (Sort 0)))
   (fn q (Ref at-vote))))
(: echo-vote (Definition (Program (Access Nat) (fn q Vote) Vote)
   (AskFor (Access Nat) (fn q Vote) Vote (look Nat zero)
     (fn v (Return (Access Nat) (fn q Vote) Vote v)))))
(: route (Definition (Sort 0)
   (Ref Trail (Access Nat) (fn q Vote) Vote (Ref support) (Ref echo-vote))))
(: grounds (Definition (Sort 0)
   (Ref AllResults (Access Nat) (fn q Vote) Vote (Ref at-vote) (Ref echo-vote))))

(: at-zero (Definition (Ref at-vote pass)
    (first-at Vote pass (cons Vote pass (cons Vote veto (nil Vote))))))
(: at-one (Definition (Ref at-vote pass)
    (past-one Vote pass pass (cons Vote pass (cons Vote veto (nil Vote)))
      (first-at Vote pass (cons Vote veto (nil Vote))))))
(: at-two (Definition (Ref at-vote veto)
    (past-one Vote veto pass (cons Vote pass (cons Vote veto (nil Vote)))
      (past-one Vote veto pass (cons Vote veto (nil Vote))
        (first-at Vote veto (nil Vote))))))

(: first-pass (Definition (Ref route) (Pair pass (Pair (Ref at-zero) ()))))
(: second-pass (Definition (Ref route) (Pair pass (Pair (Ref at-one) ()))))

(: one-for-each (Definition (Pi q (Access Nat) (Pi v Vote (Ref support q v)))
   (fn q (fn v (IndG Vote (Params) (fn w (Ref support q w))
     (Cases (Case pass (Ref at-zero)) (Case veto (Ref at-two))) (Indices) v)))))
(: collect-vote (Definition (Pi t (Ref route) Vote)
   (fn t (Snd (Ref trace-one (Access Nat) (fn q Vote) Vote (Ref support) (Ref echo-vote) t)))))
(: selected-proof (Definition (Pi t (Ref route) (Ref at-vote (Ref collect-vote t)))
   (fn t (Fst (Snd t)))))
(: collapsed (Definition (Ref grounds)
   (Ref cover-replies (Access Nat) (fn q Vote) Vote (Ref support) (Ref at-vote)
       (Ref one-for-each) (Ref echo-vote) (Ref selected-proof))))

(: original-index (Definition (Pi t (Ref route) Nat)
   (fn t (Ref position-of Vote (Ref collect-vote t) (Ref votes) (Ref selected-proof t)))))
(: assigned-index (Definition (Pi h (Ref grounds) (Pi t (Ref route) Nat))
   (fn h (fn t (Ref position-of Vote (Ref collect-vote t) (Ref votes)
     (Ref reason-along (Access Nat) (fn q Vote) Vote (Ref support) (Ref at-vote)
        (Ref echo-vote) h t))))))

!(Ref collect-vote (Ref first-pass))
!(Ref collect-vote (Ref second-pass))
!(Ref original-index (Ref first-pass))
!(Ref original-index (Ref second-pass))
!(Ref assigned-index (Ref collapsed) (Ref first-pass))
!(Ref assigned-index (Ref collapsed) (Ref second-pass))

; The two positions cannot be reconstructed by ANY reason depending
; only on the reply in this program.
(: separates (Definition (Pi p (Id Nat zero (succ zero)) Void)
   (fn p (J Nat zero
      (fn n (fn eq (IndG Nat (Params) (fn k (Sort 0))
            (Cases (Case zero Unit) (Case succ (fn k (fn earlier Void))))
            (Indices) n)))
      () (succ zero) p))))
(: preserves-all (Definition (Pi h (Ref grounds) (Sort 0))
   (fn h (Pi t (Ref route) (Id Nat (Ref original-index t) (Ref assigned-index h t))))))
(: information-lost (Definition
   (Pi h (Ref grounds) (Pi keeps (Ref preserves-all h) Void))
   (fn h (fn keeps
     (Ref separates
       (Ref trans Nat zero (Ref assigned-index h (Ref first-pass)) (succ zero)
          (App keeps (Ref first-pass))
          (Ref sym Nat (succ zero) (Ref assigned-index h (Ref second-pass))
             (App keeps (Ref second-pass)))))))))
!(car-atom (type:check (Ref information-lost)
   (Pi h (Ref grounds) (Pi keeps (Ref preserves-all h) Void))))
