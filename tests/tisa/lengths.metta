; A single unsigned minimum, specialized at two word widths for the checked caller.
!(import! &self "../../native/tcalc/tisa/text/tisa.metta")

(= (length-program $type)
   (tisa:program prefix_length (Regions)
     (Registers (As left v1) (As right v2) (As fits v6) (As count v7))
     (Init (Entry left $type) (Entry right $type))
     (Seq (TFund 1) (Cmp $type Ule fits left right)
          (TFund 1) (Select $type count fits left right)
          (Return FIRED count))))

!(tisa:write-text (length-program TyU64) (system:arg 0))
!(tisa:write-text (length-program TyU32Z) (system:arg 1))
