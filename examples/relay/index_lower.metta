; A candidate t-ISA lowering for one class of signed bounds tests.
; v0 is the frame. The signed index enters in v1, the result leaves v2.
!(import! &self relay_numerals)
(= (index:lower $fn)
   (case (scope:generalize $fn)
     (((Contextual 0 (fn i (if (< i 0) 0 (if (< i $n) 1 0))))
       (if (nat:integer? $n)
           (if (< $n 9223372036854775808)
              (quote (TProg () ((1 TyU64 0))
                       (TSeq (TInstr (TCmp CondUlt TyU64 2 1 (OpImm $n))) (TReturn 1 2))))
              Outside)
           Outside))
      ($else Outside))))
