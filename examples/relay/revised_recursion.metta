; Move succ into a recursive call. This is safe with f(0,x)=x.
; A numerical comparison may justify reusing an existing method.
; Its former source, derivation and execution history remain distinct.
!(import-as! &self affine aff)
!(import-as! &self equations eqs)
!(bind! &a (eqs:install (quote (Source
    (Record (: rec.before (Pi n Nat (Pi m Nat Nat))))
    (Record (= (rec.before zero $x) $x))
    (Record (= (rec.before (succ $k) $x) (succ (rec.before $k $x))))))))
!(bind! &b (eqs:install (quote (Source
    (Record (: rec.after (Pi n Nat (Pi m Nat Nat))))
    (Record (= (rec.after (succ $j) $y) (rec.after $j (succ $y))))
    (Record (= (rec.after zero $y) $y))))))
!(bind! &p (aff:prepare &a 3))
!(aff:apply &p 4)
!(aff:review &b 3 (aff:plan &p))
!(aff:compare &a &b)
!(case (aff:reuse host:equation-plan "compiler" &a &b 3 &p)
   (((Reviewed $id $hash $kept) (aff:apply $kept 12))
    ($other $other)))
!(aff:stats &p)
