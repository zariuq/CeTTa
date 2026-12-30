; count as a t-ISA program, written with the library. n and s stay in registers;
; every step pays one unit, and a step that the allowance does not cover stores
; both and returns REFUSED, so that the next run goes on from there.
!(import! &self "../../native/tcalc/tisa/text/tisa.metta")

(= (count-program)
   (tisa:program count
     (Regions (Region state RW 16 8) (Region constants RO 16 8) (Region other RW 0 8))
     (Registers (As n v1) (As s v2) (As at v3) (As done v4))
     (Init)
     (Seq (Base at state) (Load state n at 0) (Load state s at 8)
          (TFundedLoop 1
            (Seq (CmpI Eq done n 0)
                 (If done TLeave (Seq (SAddChk s s n) (SSubChkI n n 1))))
            (Seq (Store state at 0 n) (Store state at 8 s) (Return REFUSED n)))
          (Return FIRED s))))

; Every operation with a constant, the checked products, and division.
(= (operations-program)
   (tisa:program operations
     (Regions (Region state RW 16 8) (Region constants RO 16 8) (Region other RW 0 8))
     (Registers (As at v3) (As x v1) (As y v2))
     (Init)
     (Seq (Base at state) (Load state x at 0) (Load state y at 8)
          (SMulChk v4 x y) (SMulChkI v4 v4 3) (SAddChkI v4 v4 1) (SSubChkI v4 v4 18446744073709551615)
          (SDiv v5 x y) (SDivI v5 v5 7) (SRem v6 x y) (SRemI v6 v6 10)
          (AddI v7 x 5) (SubI v7 v7 6) (AndI v7 v7 255) (OrI v7 v7 1) (XorI v7 v7 4) (MulI v7 v7 9)
          (BinI BinSRem TyU32Z v8 v7 1000)
          (StoreI state at 0 18446744073709551615) (StoreI 4 state at 8 5)
          (Return FIRED v8))))

!(tisa:hol-text (count-program))
!(tisa:sexpr-text (count-program))
!(tisa:hol-text (operations-program))
!(tisa:sexpr-text (operations-program))
