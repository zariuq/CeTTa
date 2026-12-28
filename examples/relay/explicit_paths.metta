; Take the same written program to two interpretations of identity.
!(import! &self judgment)
!(import-as! &self mathematics math)
!(import! &self path)
!(import! &self theory)
!(bind! &m (math:freeze))
!(bind! &from (quote (Sort 0)))
!(bind! &to (quote (Sort 2)))
!(bind! &request (let* (($A &from) ($T (path:type &from &to)))
    (quote (Has (fn x $A (fn y $A (fn p (Id $A x y) p))) $T))))
!(let (Has $f $T) &request
   (Pair (theory:check Dependent (quote (checks $f $T)) 500000)
         (theory:check ExplicitPaths (quote (checks $f $T)) 500000)))

!(let* (((Expansion $key (Has $src $T) (Has $raw $U) $article (Has $short $V))
          (judgment:expand &m &request 500000))
        ((Has $other $W) (path:lift &from &to)))
   (Path
     (theory:replay ExplicitPaths (quote (elaborate $src $T $raw)) $article 500000)
     (theory:replay ExplicitPaths (quote (elaborate $src $T $src)) $article 500000)
     (type:equal $T $short $other)
     (case (type:equal $T $short $src) (((Rejected $why $q) $why) ($r $r)))
     (type:normal (App (App (App $short Nat) Nat) (Refl Nat)))))

; A dependent pair: the second field is evidence about the first.
; Both references to p must move with p when the carrier changes.
(= (loop-space $u)
   (quote (Sigma p (Id $u Nat Nat) (Id (Id $u Nat Nat) p p))))
!(bind! &around (let* (($small (loop-space &from)) ($wide (loop-space &to)))
   (quote (Has (fn z $small z) (Pi z $small $wide)))))
!(let (Has $f $ty) (judgment:explicit &m &around 500000)
   (type:normal (App $f (Pair (Refl Nat) (Refl (Refl Nat))))))
