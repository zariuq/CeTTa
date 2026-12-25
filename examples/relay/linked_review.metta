; Compare a handwritten method to a linked definition. Both are local.
; Only the host chooses a numerical reviewer; no submitted code runs.
!(import! &self link)
!(import-as! &self equations eqs)
!(import-as! &self affine aff)
!(bind! &m (eqs:install (quote (Source
  (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.plus zero $x) $x))
  (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))
  (Record (: rec.times (Pi n Nat (Pi m Nat Nat))))
  (Record (= (rec.times zero $x) zero))
  (Record (= (rec.times (succ $k) $b) (rec.plus $b (rec.times $k $b))))))))
!(bind! &local (new-space))
!(bind! &p (in &local (method:prepare (fn n (* 7 n)))))
!(bind! &candidate (EquationMethod &local &p))
!(link:reuse &m rec.times 7 &candidate)

; The structural comparison above can fail while the numerical
; review below succeeds at every depth.
(= (ask)
   (case (link:reviewed host:linked-plan "reader" &m rec.times 7 &candidate)
     (((Reviewed $who $key $method) (Answer (aff:apply $method 42)))
      ($why $why))))
!(ask)
!(link:check-many host:linked-plan "reader" &m
    (let $plan (method:plan &p)
      (quote ((Claim rec.times 7 $plan)
              (Claim rec.times 8 $plan)
              (Claim rec.times 1
                (IntegerMethod (*) (Entry 1 0 (Set 0 * (Slot 0) (Slot 0)) (Return (Slot 0)))))))))
