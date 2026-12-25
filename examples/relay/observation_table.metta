!(import! &self tables (hit lookup map-lookup map-table Match miss Table))
!(import! &self formation (kernel:lift))
!(import! &self lists (cons List nil))

; A returned empty list is an observation. No reply is not one.
(: Report (Inductive 0 (Sort 0)
     (Constructors (missing Report) (recorded (Pi values (List Nat) Report)))))
(: Next (Inductive 0 (Sort 0) (Constructors (ask Next) (clear Next) (inspect Next))))
(: respond (Definition (Pi r Report Next)
  (fn r (IndG Report (Params) (fn v Next)
    (Cases (Case missing ask)
      (Case recorded (fn vs (IndG List (Params Nat) (fn xs Next)
        (Cases (Case nil clear) (Case cons (fn n (fn ns (fn rest inspect)))))
        (Indices) vs))))
    (Indices) r))))

(: same-key (Definition (Pi key Nat (Pi label Nat Match))
  (fn key
    (IndG Nat (Params) (fn n (Pi k Nat Match))
      (Cases
        (Case zero (fn k (IndG Nat (Params) (fn m Match)
           (Cases (Case zero hit) (Case succ (fn m (fn r miss)))) (Indices) k)))
        (Case succ (fn n (fn rec (fn k
          (IndG Nat (Params) (fn m Match)
            (Cases (Case zero miss) (Case succ (fn m (fn r (App rec m)))))
            (Indices) k))))))
      (Indices) key))))

(: observations (Definition (Ref Table Nat Report)
  (Pair missing
    (cons (Sigma key Nat Report) (Pair zero (recorded (nil Nat)))
      (cons (Sigma key Nat Report) (Pair zero (recorded (cons Nat zero (nil Nat))))
          (nil (Sigma key Nat Report)))))))

; Use the small result table through a higher universe.
(: Storage (Definition (Sort 2) (Ref Table Nat Next)))
(: compiled (Definition (Ref Storage)
  (Ref map-table Nat Report Next (Ref respond) (Ref observations))))
(: answer (Definition (Pi n Nat Next)
  (fn n (Ref lookup Nat Next (Ref same-key) (Ref compiled) n))))
(: exact (Definition
  (Pi n Nat (Id Next (Ref answer n)
    (Ref respond (Ref lookup Nat Report (Ref same-key) (Ref observations) n))))
  (Ref map-lookup Nat Report Next (Ref respond) (Ref same-key) (Ref observations))))

!(Ref answer zero)
!(Ref answer (succ zero))
!(type:normal (Ref exact zero))
!(type:normal (Ref exact (succ zero)))

; Both are questions about the authored procedure, not saved answers.
!(case (kernel:lift host:relay-kernel "kernel"
    (quote ((Has (Refl clear) (Id Next (Ref answer zero) clear))
            (Has (Refl ask) (Id Next (Ref answer (succ zero)) ask)))))
   (((Audited $who ((Receipt $id $answer))) $answer) ($other $other)))
