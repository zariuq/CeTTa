; Author a loop using names, check both serializations and reject changes
; to the source tables that no longer describe well-formed constructors.
!(import! &self "../../native/tcalc/tisa/text/tisa.metta")
!(import! &self proc)

(= (tt:require $ok $why)
   (if (== $ok true) true (tisa:reject $why)))

(= (tt:example)
   (tisa:program scan (Regions)
     (Registers (As next v1) (As end v2) (As hit v3))
     (Init (Entry end TyU64) (Entry next TyU64))
     (Seq (TFundedLoop 3
            (Block candidate (AddI next next 1) (Cmp Eq hit next end) (If hit TLeave))
            (Block suspended (TFund 3)))
          (Return FIRED next))))

(= (tt:controls)
   (let* (($program (tisa:the-program tt:example))
          ((TisaProgram scan $tree $notes) $program)
          ($expected (TProg () ((1 TyU64 0) (2 TyU64 0))
            (TSeq (TFundedLoop 3 (TSeq (TInstr (TBinImm BinAdd TyU64 1 1 1))
                                       (TSeq (TInstr (TCmp CondEq TyU64 3 1 (OpReg 2))) (TIf 3 TLeave TSkip)))
                               (TFund 3)) (TReturn 1 1))))
          ($_tree (tt:require (== $tree $expected) (ChangedLoop $tree)))
          ($hol (str:join "" (
              "(TProg [] [(1,TyU64,0); (2,TyU64,0)] (TSeq (TFundedLoop 3 "
              "(TSeq (TInstr (TBinImm BinAdd TyU64 1 1 (word 1))) (TSeq (TInstr (TCmp CondEq TyU64 3 1 (OpReg 2))) "
              "(TIf 3 TLeave TSkip))) (TFund 3)) (TReturn 1 1)))")))
          ($_sexpr (tt:require (== (tisa:sexpr-text $program) (repr $expected)) WrongSExpression))
          ($_hol (tt:require (== (tisa:hol-text $program) $hol) WrongHOL))
          ($paths (map-atom $notes (Note $path block $label $_text) ($path $label)))
          ($_paths (tt:require (== $paths (("0.0" candidate) ("0.1" suspended))) (WrongControlPaths $paths)))
          ($ops ((AddI BinAdd) (SubI BinSub) (AndI BinAnd) (OrI BinOr) (XorI BinXor)
                 (MulI BinMulLo) (SAddChkI BinSAddChk) (SSubChkI BinSSubChk)))
          ($forms (map-atom $ops ($short $wire)
                    (let* (($alias (tisa:instruction-form ($short v4 v5 18446744073709551615)))
                           ($value (tisa:instr $alias (Env (tisa:machine-registers) ()))))
                      (tt:require (== $value (TBinImm $wire TyU64 4 5 18446744073709551615))
                                  (LostFullWidthOperand $alias $value))))))
     (tt:require (== (size-atom $forms) 8) MissingImmediateForms)))

(= (tt:mutations)
   (("(Row 7 FUNDED_LOOP" "(Row 6 FUNDED_LOOP" "dense table expects ID 7")
    ("TBinImm    BIN" "TBinImm    Unknown" "names no row in TISA_OP.code")
    ("BinSAddChk CHECKED true" "BinSAddChk TAGGED true" "declared column type")
    ("PRICE   REPEAT PAUSE" "PRICE   REPEAT ABSENT" "names no row in TISA_PART.part")
    ("(Row ADD      ALU" "(Row REM      ALU" "names no row in TISA_BIN.code")))

(= (tt:reject-row $cesta $file $source ($from $to $why))
   (let* (($pieces (str:split $from $source))
          ($_present (tt:require (== (size-atom $pieces) 2) (MissingOrAmbiguousRow $from)))
          (() (fs:write $file (str:join $to $pieces)))
          ($result (proc:run ($cesta "tables" "check" $file) ()))
          (() (fs:remove $file)))
     (case $result
       (((proc:result (proc:exited $status) proc:normal "" $error
               (proc:capture 0 0 $n $n proc:eof proc:eof (proc:input 0 0)))
          (tt:require (and (> $status 0) (>= (str:find-index $why $error) 0))
                      (WrongRefusal $why $status $error)))
        ($_ (tisa:reject (InvalidInstructionTableAccepted $from)))))))

(= (tt:tables $cesta)
   (let* (($path "native/tcalc/tisa/Instructions.data")
          ($source (fs:read-text $path))
          ($file (format-args "runtime/tisa-mutation-{}-{}.data" ((system:getpid) (system:monotonic-ns))))
          ($ok (proc:run ($cesta "tables" "check" $path) ()))
          ($_check (case $ok
                     (((proc:result (proc:exited 0) proc:normal $rows ""
                          (proc:capture $n $n 0 0 proc:eof proc:eof (proc:input 0 0)))
                       (tt:require (> $n 0) EmptyCatalog))
                      ($_ (tisa:reject InvalidInstructionTables)))))
          ($checks (map-atom (tt:mutations) $mutation (tt:reject-row $cesta $file $source $mutation))))
     (tt:require (== (size-atom $checks) 5) MissingCatalogControls)))

(= (tt:main)
   (let* (($_forms (tt:controls))
          ($_tables (tt:tables (str:concat (system:arg 0) ""))))
     Checked))

!(case (collapse (tt:main))
   (((Checked) (system:write stdout "PASS t-ISA source forms, full words, lexical paths and five rejected table mutations.\n"))
    ($_ (tisa:reject MissingInstructionTest))))
