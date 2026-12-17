; Both recipients accept the same text at the same type.
; Its meaning is relative to the receiver's mathematical environment.
!(import! &self relay_channels)
(: answer (Definition Nat zero))
!(bind! &initial (math:freeze))
!(bind! &next (quote (AskFor Nat (fn i Nat Nat) Nat zero
      (fn x (Return Nat (fn i Nat Nat) Nat x)))))
!(bind! &p (port:open &initial saved &next))
!(bind! &a (port:grant &p east (quote (Ref answer))))
!(bind! &draft (propose &a))
!(remove-atom &self (quote (: answer (Definition Nat zero))))
(: answer (Definition Nat (succ zero)))
!(bind! &revised (math:freeze))
!(bind! &r (port:open &revised current &next))
!(bind! &b (port:grant &r east (quote (Ref answer))))
!(commit &a &draft)
!(commit &b (propose &b))
!(port:read &p)
!(port:read &r)
