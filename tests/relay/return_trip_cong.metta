!(import! &self identity (cong2))
!(include "itinerary.metta")
; Also check the proof with explicit binary congruence. Its helper
; takes an unannotated lambda whose domains depend on earlier inputs.
!(bind! &law (quote (Source
  (Record (: rec.back (Pi a Nat (Pi b Nat (Pi p (Route a b)
    (Id (Route a b) (rec.reverse b a (rec.reverse a b p)) p))))))
  (Record (= (rec.back $a $b (Hop $a $b))
    (Refl (Hop $a $b))))
  (Record (= (rec.back $a $b (Join $a $k $b $p $q))
    (Ref cong2 (Route $a $k) (Route $k $b) (Route $a $b)
       (fn l (fn r (Join $a $k $b l r)))
       (rec.reverse $k $a (rec.reverse $a $k $p)) $p
       (rec.reverse $b $k (rec.reverse $k $b $q)) $q
       (rec.back $a $k $p) (rec.back $k $b $q)))))))
!(bind! &manual (ind:library &base ((On Route &doc) (On Route &law))))
!(bind! &request (quote (Pi a Nat (Pi b Nat (Pi p (Route a b)
   (Id (Route a b) (Ref rec.reverse b a (Ref rec.reverse a b p)) p))))))
!(bind! &second (road:export &manual (quote (Ref rec.back)) &request &journey))
!(let $text &second
   (if (== (get-metatype $text) Grounded)
      (lean:check-ndjson (lean:theory sealed) $text) $text))
!(let $text &second $text)
