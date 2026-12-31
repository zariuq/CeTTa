!(import! &self (library gslt_petta))

; Keep the program in the compiler's space until the reader asks for it.
!(let $p (gslt:to-metta "langdef/basis/Records.module" "RegistersWithTerms" LNil)
   (add-atom &self (= (registers:definition) (quote $p))))
