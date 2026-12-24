; ./cetta --lang petta examples/tcalc_family.metta FILE FAMILY QUESTION FIRST LAST WORK
!(import! &self "../lib/tcalc_gslt_family.metta")
!(gslt:run-family (repr (argv 1)) (repr (argv 2)) (repr (argv 3)) LNil
   (rounds (argv 4) (argv 5) (argv 6)))
