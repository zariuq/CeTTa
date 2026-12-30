; Endpoint equality alone cannot recover a lost intermediate stop.
!(bind! &lost (quote (Source
  (Record (: rec.reverse (Pi a Nat (Pi b Nat (Pi path (Route a b) (Route b a))))))
  (Record (= (rec.reverse $a $b (Join $a $k $b $p $q)) (Hop $b $a)))
  (Record (= (rec.reverse $a $b (Hop $a $b)) (Hop $b $a))))))
!(bind! &revised (ind:install &base Route &lost))
!(let $p &trip (module:query &revised (quote (rec.reverse (succ (succ zero)) zero
  (rec.reverse zero (succ (succ zero)) $p)))))
!(take (auto &revised ByConstructors &question) 2 3000000)

; The stored proof of the expanded goal and the read of the current
; equations have different lifetimes.
!(road:check &revised &proof &claim)
!(road:check &revised &proof (quote (Pi a Nat (Pi b Nat (Pi p (Route a b)
   (Id (Route a b) (rec.reverse b a (rec.reverse a b p)) p))))))
!(let $t &twice (region:derive &m &home (quote (type:normal $t))))
!(let $t &twice (region:derive &loops &home (quote (type:normal $t))))
!(region:derive &loops &home (quote (type:normal (fn v (Route zero zero) (Ref turn v)))))

; A paused attempt is about the module it started with.
!(bind! &early (auto &m ByConstructors &question))
!(take &early 1 1)
!(let (Page ((Proved (Definition $T $p))) complete) (take &early 2 3000000)
   (road:check &m $p $T))

; A change confined to the indices of a recursive call fails admission.
!(let (Source $header $_join $hop) &doc
  (ind:install &base Route (quote (Source $header $hop
    (Record (= (rec.reverse $a $b (Join $a $k $b $p $q))
      (Join $b $k $a (rec.reverse $a $k $q) (rec.reverse $a $k $p))))))))
!(let $doc &article $doc)
