!(import! &self develop (auto))
!(import! &self region)
!(import-as! &self equations eqs)
!(import-as! &self family-equations ind)

; A join remembers the intermediate station and both routes.
(: Route (Inductive 0 (Pi i Nat (Pi j Nat (Sort 0)))
  (Constructors
    (Hop (Pi i Nat (Pi j Nat (Route i j))))
    (Join (Pi i Nat (Pi k Nat (Pi j Nat (Pi l (Route i k) (Pi r (Route k j) (Route i j))))))))))
!(bind! &base (region:freeze))
!(bind! &doc (quote (Source
  (Record (: rec.reverse (Pi a Nat (Pi b Nat (Pi path (Route a b) (Route b a))))))
  (Record (= (rec.reverse $a $b (Join $a $middle $b $p $q))
   (Join $b $middle $a (rec.reverse $middle $b $q) (rec.reverse $a $middle $p))))
  (Record (= (rec.reverse $a $b (Hop $a $b)) (Hop $b $a))))))

!(bind! &program (ind:translate &base Route &doc))
!(bind! &m (module:install &program))
!(bind! &trip (quote (Join zero (succ zero) (succ (succ zero))
  (Hop zero (succ zero)) (Hop (succ zero) (succ (succ zero))))))

; At a fixed station, reversal is an operation on loops.
(= (loop:source $program $T $p $station)
   (let* (($loop (quote (Route $station $station)))
          ($extra (quote (
            (Record (: back (Definition $T $p)))
            (Record (: turn (Definition (Pi v $loop $loop)
               (fn v (Ref rec.reverse $station $station v)))))
            (Record (: cancel (Definition (Pi v $loop (Id $loop (Ref turn (Ref turn v)) v))
               (Ref back $station $station))))))))
     (eqs:append $program $extra)))

!(import-as! &self lean-terms out)
!(import-as! &self lib_lean lean)

(= (road:links)
   (quote ((Universe 0 One)
           (Link Nat "Nat" () ())
           (Link Route "Itinerary.Path" () ())
           (Link Hop "Itinerary.Path.hop" () ())
           (Link Join "Itinerary.Path.join" () ())
           (Link Id "Eq" (One) ())
           (Link (TypeOf Refl) "Eq.refl" (One) ())
           (Link J "Eq.rec" (0 One) ())
           (Link (Elim Route Id) "Itinerary.Path.rec" (0) ())
           (Link (Elim Route Route) "Itinerary.Path.rec" (One) ()))))

(= (road:export $m $t $T $file)
   (let $text (out:receiver $file
           (Document "a12850191738de5084e4b70e5d20b7b4fe317132bd4c8552358a98f11311e510" 15150))
      (if (== (get-metatype $text) Grounded)
          (out:from-module $m $text (road:links) (Has $t $T) "Itinerary.roundTrip") $text)))

(= (road:check $m $t $T)
   (let (Answers ($row)) (module:query $m (quote (type:check $t $T)))
     (car-atom $row)))
