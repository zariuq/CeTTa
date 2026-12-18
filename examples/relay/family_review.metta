!(import! &self relay_formation)
; Two instruments report numbers, in different units. Only readings
; from the named instrument can extend one series.
(: Instrument (Inductive 0 (Sort 0)
  (Constructors (gauge Instrument) (clock Instrument))))
(: Reading (Inductive 0 (Pi device Instrument (Sort 0))
  (Constructors (depth (Pi n Nat (Reading gauge)))
                (ticks (Pi n Nat (Reading clock))))))
(: Series (Inductive 1 (Pi d Instrument (Pi n Nat (Sort 0)))
  (Constructors
    (start (Pi d Instrument (Series d zero)))
    (record (Pi d Instrument (Pi n Nat (Pi a (Reading d)
      (Pi earlier (Series d n) (Series d (succ n))))))))))

!(type:infer (record gauge zero (depth (succ zero)) (start gauge)))
!(type:infer (record gauge zero (ticks (succ zero)) (start gauge)))

!(bind! &selected (formation:source (quote (Instrument Reading Series))))
!(bind! &checked (formation:paths &selected))
!(formation:source (quote (Reading Instrument Series)))
!(formation:source (quote (Reading Missing)))

; A reviewer is optional. Neither a copied receipt nor the request
; itself is authority to install anything.
!(case (formation:review host:formation "formation" 128 &checked)
    (((Audited $who ((Receipt $id $answer))) $answer)
     ($other $other)))

(: latest (Definition
  (Pi n Nat (Series gauge (succ zero)))
  (fn n Nat (record gauge zero (depth n) (start gauge)))))
(: retains (Opaque
  (Pi n Nat (Id (Series gauge (succ zero)) (Ref latest n) (Ref latest n)))
  (fn n Nat (Refl (Ref latest n)))))

!(bind! &whole (formation:paths
    (formation:source (quote (Instrument Reading Series latest retains)))))
!(type:normal (Ref latest (succ zero)))
!(case (formation:check host:formation "formation" 128 &whole
    (quote (Ref retains zero))
    (quote (Id (Series gauge (succ zero)) (Ref latest zero) (Ref latest zero))))
  (((Audited $who ((Receipt $id $answer))) $answer)
   ($other $other)))

; The public definition computes. Its proof stays opaque, even to a
; comparison requesting its literal implementation.
!(bind! &methods (formation:source (quote (latest retains))))
!(case (formation:compare host:formation "formation" 128 256 &checked &methods
    (quote (Ref latest zero))
    (quote (record gauge zero (depth zero) (start gauge)))
    (quote (Series gauge (succ zero))))
  (((Audited $who ((Receipt $id $answer))) $answer)
   ($other $other)))
!(case (formation:compare host:formation "formation" 128 256 &checked &methods
    (quote (Ref retains zero)) (quote (Refl (Ref latest zero)))
    (quote (Id (Series gauge (succ zero)) (Ref latest zero) (Ref latest zero))))
  (((Audited $who ((Receipt $id $answer))) $answer)
   ($other $other)))
