; ./cetta --quiet --lang relay examples/relay/bounds.metta
; A proposition, a condition and a command are three different things.
!(import-as! &self "bound_readings.metta" bounds)
!(import! &self langdef)
!(import! &self nat)
!(import! &self vectors (Cons Nil))
!(bind! &r (bounds:reader))

; The two positions of “se mleca” trade places. Dropping se changes the claim.
!(bind! &q (bounds:read &r "1 is less than 2"))
!(bounds:say &r Lojban &q)
!(bounds:read &r "li re se mleca li pa")
!(bounds:decide 12 &q)
!(bounds:decide 12 (bounds:read &r "li re mleca li pa"))
!(bounds:decide 1 &q)

; Real Informath trees for "$ 1 $ is less than $ 2 $". The last tree
; treats 1 as a name. Knowing its spelling doesn't provide its value.
!(bounds:say &r Informath &q)
!(bounds:read &r "AdjProp (Adj2Adj Lt_Adj2 (TermExp (NumberTerm 2))) (TermExp (NumberTerm 1))")
!(bind! &named (bounds:read &r
  "Adj2Prop Lt_Adj2 (TermExp (IdentTerm (StrIdent \"1\"))) (TermExp (NumberTerm 2))"))
!(OpenReading &named)

; Suppose "1" names a sensor, currently reading 3. This changes the
; named comparison, not the numerical one. The grammar chooses neither.
!(bind! &sensor (fn arg (if (== arg (Name "1")) (Number 3) arg)))
!(bounds:decide 12 (bounds:under &sensor &named))
!(bounds:decide 12 (bounds:under &sensor &q))

; A true proposition alone doesn't say what to read or where to put it.
!(bounds:say &r Pyash &q)
!(bind! &action (bounds:read &r
  "ob num 2 be giant from num 1 then ob name box at num 1 be read to name blue do"))
!(let (When $test $request) &action (SameGuard (== &q $test) $request))
!(bind! &english (bounds:say &r English &action))
!(English &english)
!(bounds:say &r Pyash (bounds:read &r &english))

; A checked Vec Nat 2 containing 7 and 9, indexed from zero.
!(bind! &box (let* (($x (nat:term 7)) ($y (nat:term 9)))
   (quote (Cons Nat (succ zero) $x (Cons Nat zero $y (Nil Nat))))))
!(bounds:preview 12 &action "box" &box)
!(bounds:preview 12 (bounds:read &r
  "ob num 2 be tiny from num 1 then ob name box at num 1 be read to name blue do") "box" &box)
!(bounds:preview 12 (bounds:read &r
  "ob num 1 be tiny from num 2 then ob name box at num 2 be read to name blue do") "box" &box)
!(langdef:close-parser &r)
