; tisa.metta -- authoring t-ISA programs (CeTTa, PeTTa lane).
;
; A t-ISA program has one text: the HOL term tisa_print_program prints in HOL
; style (tcalc/tisa/tisa_print.c). HOL Light proves theorems about that text,
; C loads it (tcalc/native/text/tisa_load.h) to run the reference evaluator and
; the native code, and this library writes it. The library is outside the
; trust boundary: whatever it does, the proofs are about the text it emits.
;
; Four layers:
;
;   forms       statements and instructions written as data (section 4), with
;               registers and regions by name, structured sequencing, register
;               aliases (With) and annotations (Block, Invariant, Spec, Note)
;   templates   ordinary MeTTa functions that return forms; parameterized by
;               registers and regions, they compose by inlining
;   resolution  (tisa:program NAME REGIONS REGISTERS INIT BODY) binds every
;               name, checks every field against tisa.h, expands the forms and
;               collects the annotations with their statement paths
;               (section 5); the result is
;                 (TisaProgram NAME (TProg DECLS INITS ROOT) NOTES)
;               where the TProg atom is the S-expression spelling, the atom
;               tisa_x86.metta emits
;   text        (tisa:hol-text PROGRAM) is the HOL text, character for
;               character as tisa_print_program writes it (section 7); notes
;               are written to a side file, never into the program text
;               (section 8)
;
; Statement paths are tisa_print.c's: child indices joined by ".", "" the
; root; SEQ first 0, second 1; IF then 1, else 2; a loop's body 0, a funded
; loop's pause 1.
; Input outside these forms stops the run with a message and exit status 3.

!(import! &self str)
!(import! &self fs)
!(import! &self system)

; ---- 1. Failure --------------------------------------------------------------

(= (tisa:reject $why)
   (let $shown (system:write stderr (str:concat "tisa.metta: " (str:concat (repr $why) "\n")))
     (system:exit 3)))

; ---- 2. Fields ------------------------------------------------------------------
;
; Every number must fit the field of tisa.h that holds it: registers v0..v11,
; regions 0..8, uint8_t shift, lsb, width and scale fields, int32_t
; displacements, uint32_t caps and units, uint64_t immediates; a frame word
; index is 0..23.

(= (tisa:number? $x) (== (get-type $x) Number))

(= (tisa:in $x $lo $hi $what)
   (if (tisa:number? $x)
       (if (and (>= $x $lo) (< $x $hi)) $x (tisa:reject ($what $x out-of-range)))
       (tisa:reject ($what $x not-a-number))))

(= (tisa:u8 $x $what) (tisa:in $x 0 256 $what))
(= (tisa:u32 $x $what) (tisa:in $x 0 4294967296 $what))
(= (tisa:u64 $x) (tisa:in $x 0 18446744073709551616 word))
(= (tisa:s32 $x) (tisa:in $x -2147483648 2147483648 displacement))

(= (tisa:ty $t)
   (case $t
     ((TyU64 TyU64) (TyU32Z TyU32Z) (TyI32S TyI32S) (TyBool TyBool) (TyPtr TyPtr)
      ($t0 (tisa:reject (type $t0))))))

(= (tisa:binop $o)
   (case $o
     ((BinAdd BinAdd) (BinSub BinSub) (BinAnd BinAnd) (BinOr BinOr) (BinXor BinXor)
      (BinMulLo BinMulLo) (BinSAddChk BinSAddChk) (BinSSubChk BinSSubChk)
      (BinSMulChk BinSMulChk) (BinSDiv BinSDiv) (BinSRem BinSRem)
      ($o0 (tisa:reject (binary-operation $o0))))))

; An operation at a type: the checked ones have words of 64 bits only.
(= (tisa:binop-at $o $t)
   (let* (($op (tisa:binop $o)) ($ty (tisa:ty $t)))
     (if (and (or (== $op BinSAddChk) (or (== $op BinSSubChk) (== $op BinSMulChk))) (not (== $ty TyU64)))
         (tisa:reject (checked-binary-type $op $ty))
         (At $op $ty))))

(= (tisa:shiftop $o)
   (case $o
     ((ShiftLeft ShiftLeft) (ShiftRightU ShiftRightU) (ShiftRightS ShiftRightS)
      ($o0 (tisa:reject (shift-operation $o0))))))

; Comparisons by their short names or the datatype's.
(= (tisa:cond $c)
   (case $c
     ((Eq CondEq) (Ne CondNe) (Ult CondUlt) (Ule CondUle) (Slt CondSlt) (Sle CondSle)
      (CondEq CondEq) (CondNe CondNe) (CondUlt CondUlt) (CondUle CondUle)
      (CondSlt CondSlt) (CondSle CondSle)
      ($c0 (tisa:reject (comparison $c0))))))

; RETURN's outcome: FIRED 1, REFUSED 0, UNSUPPORTED 2 (SEMANTICS.txt, section 3).
(= (tisa:outcome $o)
   (case $o
     ((FIRED 1) (REFUSED 0) (UNSUPPORTED 2) (1 1) (0 0) (2 2)
      ($o0 (tisa:reject (return-outcome $o0))))))

(= (tisa:mode $m)
   (case $m
     ((RW 2) (RO 1) (NONE 0) ($m0 (tisa:reject (region-mode $m0))))))

; ---- 3. Names ----------------------------------------------------------------------
;
; The environment (Env REGISTERS REGIONS) holds (Bound NAME NUMBER) entries,
; innermost first. v0..v11 always name themselves; a number names its
; register. A name never heads an expression, here or in the forms: PeTTa
; would call a function of that name (a register named empty would call the
; builtin empty), so every binding has a constructor at its head.

(= (tisa:machine-registers)
   ((Bound v0 0) (Bound v1 1) (Bound v2 2) (Bound v3 3) (Bound v4 4) (Bound v5 5)
    (Bound v6 6) (Bound v7 7) (Bound v8 8) (Bound v9 9) (Bound v10 10) (Bound v11 11)))

(= (tisa:lookup $name $entries $what)
   (if (== $entries ())
       (tisa:reject (unbound $what $name))
       (let ((Bound $key $value) $rest) (decons-atom $entries)
         (if (== $key $name) $value (tisa:lookup $name $rest $what)))))

(= (tisa:reg $r (Env $regs $regions))
   (if (tisa:number? $r) (tisa:in $r 0 12 register) (tisa:lookup $r $regs register)))

(= (tisa:region $r (Env $regs $regions))
   (if (tisa:number? $r) (tisa:in $r 0 9 region) (tisa:lookup $r $regions region)))

; Region 255 is the frame: a load from it is a TLoadFrame.
(= (tisa:load-region $r $env) (tisa:region $r $env))

; Frame words: region r's base is word 2r, its length 2r + 1; 18 status,
; 19 ret_val, 20 fuel_budget, 21 fuel_used, 22 arg0, 23 arg1.
(= (tisa:frame-word $j $env)
   (case $j
     (((FBase $r1) (* 2 (tisa:region $r1 $env)))
      ((FLen $r2) (+ 1 (* 2 (tisa:region $r2 $env))))
      ($j3 (tisa:in $j3 0 24 frame-word)))))

; (As NAME TARGET): NAME stands for TARGET's register; TARGET is a name of the
; enclosing scope, vK, or a number.
(= (tisa:bind-register $bind $env)
   (case $bind
     (((As $name1 $target1)
       (let (Env $regs1 $regions1) $env
         (Env (cons-atom (Bound $name1 (tisa:reg $target1 $env)) $regs1) $regions1)))
      ($other2 (tisa:reject (register-binding $other2 expected (As NAME REGISTER)))))))

(= (tisa:bind-registers $binds $env)
   (foldl-atom $binds $env $acc $bind (tisa:bind-register $bind $acc)))

; The leading (As ...) bindings of a With, and the statements after them.
(= (tisa:split-bindings $args $binds)
   (if (== $args ())
       ((reverse $binds) ())
       (let ($first $rest) (decons-atom $args)
         (if (== (get-metatype $first) Expression)
             (if (== (car-atom $first) As)
                 (tisa:split-bindings $rest (cons-atom $first $binds))
                 ((reverse $binds) $args))
             ((reverse $binds) $args)))))

; ---- 4. Forms -----------------------------------------------------------------------
;
; Statements:
;   (Seq S ...)               S ... in order (right-nested TSeq); (Seq) is TSkip
;   Skip                      TSkip
;   (If C THEN)  (If C THEN ELSE)
;   (Loop X N CAP S ...)      X := 0; while X < N: S ...; X := X + 1
;   (EarlyLoop X N K CAP S ...)  as Loop, stopping when K is 0 (before and
;                             after each body)
;   (Return OUTCOME R)        OUTCOME is FIRED, REFUSED or UNSUPPORTED
;   (With (As NAME REG) ... S ...)  register aliases for S ...
;   (Block NAME S ...)        S ... as one statement, named: its text goes to
;                             the notes, for a HOL definition
;   (Invariant NAME TEXT LOOP)          a loop invariant (HOL text)
;   (Spec NAME PRE POST FAIL S ...)     a block specification: HOL texts
;                             P : tisa_state->bool, Q : tisa_state->bool,
;                             R : num->tisa_state->bool, as tisa_spec P S Q R
;   (Note KIND NAME (TEXT ...) S ...)   any other annotation
; and every datatype form: TSkip (TSeq A B) (TIf C A B) (TCountLoop X N CAP B)
; (TEarlyLoop X N K CAP B) (TReturn O R) (TFund U) (TFundedLoop U BODY PAUSE)
; TLeave (TInstr I). FUND and the funded loop have no shorthand: only a compiler
; places the points where a program pays (SEMANTICS.txt, section 8). Each entry
; of a funded loop pays U units and runs BODY, or runs PAUSE when they are not
; there; TLeave, at the end of BODY, goes on behind the loop (tisa.h).
;
; Instructions (as statements), U64 unless a type comes first:
;   (Imm [T] D K)  (Mov [T] D A)
;   (Add D A B) (Sub ..) (And ..) (Or ..) (Xor ..) (Mul ..)  (Bin OP T D A B)
;   (SAddChk D A B) (SSubChk ..) (SMulChk ..)     ends the run on overflow
;   (SDiv D A B) (SRem ..)                        signed, towards zero (tisa.h)
;   (AddI D A K) and so on, (BinI OP T D A K)     K a constant word
;   (Shl D A S) (Shr D A S) (Sar D A S)  (Shift OP T D A S)
;   (Extract [T] D A LSB WIDTH)
;   (Cmp [T] COND D A B)  (CmpI [T] COND D A K)   COND: Eq Ne Ult Ule Slt Sle
;   (Select [T] D K A B)                          D := K ? A : B
;   (Addr REGION D P INDEX SCALE DISP)            INDEX: a register or None
;   (Load REGION D P DISP)  (Load WIDTH T REGION D P DISP)
;   (Store REGION P DISP V)  (Store WIDTH REGION P DISP V)
;   (StoreI REGION P DISP K) (StoreI WIDTH REGION P DISP K)   K a constant word
;   (Base D REGION) (Len D REGION) (Arg0 D) (Arg1 D) (FrameWord T D WORD)
; and the datatype forms (TImm T D K) ... (TStore W R P O V), with names in
; register and region fields, (FBase REGION) and (FLen REGION) as frame words.

(= (tisa:index $i) (if (== $i None) NONE (if (== $i NONE) NONE (SOME $i))))

; An instruction form as the datatype's instruction, or NotAnInstruction.
(= (tisa:instruction-form $s)
   (case $s
     (((Imm $d1 $k1) (TImm TyU64 $d1 $k1))
      ((Imm $t2 $d2 $k2) (TImm $t2 $d2 $k2))
      ((Mov $d3 $a3) (TMov TyU64 $d3 $a3))
      ((Mov $t4 $d4 $a4) (TMov $t4 $d4 $a4))
      ((Add $d5 $a5 $b5) (TBin BinAdd TyU64 $d5 $a5 $b5))
      ((Sub $d6 $a6 $b6) (TBin BinSub TyU64 $d6 $a6 $b6))
      ((And $d7 $a7 $b7) (TBin BinAnd TyU64 $d7 $a7 $b7))
      ((Or $d8 $a8 $b8) (TBin BinOr TyU64 $d8 $a8 $b8))
      ((Xor $d9 $a9 $b9) (TBin BinXor TyU64 $d9 $a9 $b9))
      ((Mul $d10 $a10 $b10) (TBin BinMulLo TyU64 $d10 $a10 $b10))
      ((SAddChk $d45 $a45 $b45) (TBin BinSAddChk TyU64 $d45 $a45 $b45))
      ((SSubChk $d46 $a46 $b46) (TBin BinSSubChk TyU64 $d46 $a46 $b46))
      ((Bin $o11 $t11 $d11 $a11 $b11) (TBin $o11 $t11 $d11 $a11 $b11))
      ((AddI $d47 $a47 $k47) (TBinImm BinAdd TyU64 $d47 $a47 $k47))
      ((SubI $d48 $a48 $k48) (TBinImm BinSub TyU64 $d48 $a48 $k48))
      ((AndI $d49 $a49 $k49) (TBinImm BinAnd TyU64 $d49 $a49 $k49))
      ((OrI $d50 $a50 $k50) (TBinImm BinOr TyU64 $d50 $a50 $k50))
      ((XorI $d51 $a51 $k51) (TBinImm BinXor TyU64 $d51 $a51 $k51))
      ((MulI $d52 $a52 $k52) (TBinImm BinMulLo TyU64 $d52 $a52 $k52))
      ((SAddChkI $d53 $a53 $k53) (TBinImm BinSAddChk TyU64 $d53 $a53 $k53))
      ((SSubChkI $d54 $a54 $k54) (TBinImm BinSSubChk TyU64 $d54 $a54 $k54))
      ((SMulChk $d57 $a57 $b57) (TBin BinSMulChk TyU64 $d57 $a57 $b57))
      ((SMulChkI $d58 $a58 $k58) (TBinImm BinSMulChk TyU64 $d58 $a58 $k58))
      ((SDiv $d59 $a59 $b59) (TBin BinSDiv TyU64 $d59 $a59 $b59))
      ((SDivI $d60 $a60 $k60) (TBinImm BinSDiv TyU64 $d60 $a60 $k60))
      ((SRem $d61 $a61 $b61) (TBin BinSRem TyU64 $d61 $a61 $b61))
      ((SRemI $d62 $a62 $k62) (TBinImm BinSRem TyU64 $d62 $a62 $k62))
      ((BinI $o55 $t55 $d55 $a55 $k55) (TBinImm $o55 $t55 $d55 $a55 $k55))
      ((Shl $d12 $a12 $s12) (TShift ShiftLeft TyU64 $d12 $a12 $s12))
      ((Shr $d13 $a13 $s13) (TShift ShiftRightU TyU64 $d13 $a13 $s13))
      ((Sar $d14 $a14 $s14) (TShift ShiftRightS TyU64 $d14 $a14 $s14))
      ((Shift $o15 $t15 $d15 $a15 $s15) (TShift $o15 $t15 $d15 $a15 $s15))
      ((Extract $d16 $a16 $l16 $w16) (TExtract TyU64 $d16 $a16 $l16 $w16))
      ((Extract $t17 $d17 $a17 $l17 $w17) (TExtract $t17 $d17 $a17 $l17 $w17))
      ((Cmp $c18 $d18 $a18 $b18) (TCmp $c18 TyU64 $d18 $a18 (OpReg $b18)))
      ((Cmp $t19 $c19 $d19 $a19 $b19) (TCmp $c19 $t19 $d19 $a19 (OpReg $b19)))
      ((CmpI $c20 $d20 $a20 $k20) (TCmp $c20 TyU64 $d20 $a20 (OpImm $k20)))
      ((CmpI $t21 $c21 $d21 $a21 $k21) (TCmp $c21 $t21 $d21 $a21 (OpImm $k21)))
      ((Select $d22 $k22 $a22 $b22) (TSelect TyU64 $d22 $k22 $a22 $b22))
      ((Select $t23 $d23 $k23 $a23 $b23) (TSelect $t23 $d23 $k23 $a23 $b23))
      ((Addr $r24 $d24 $p24 $i24 $s24 $o24) (TAddr $r24 $d24 $p24 (tisa:index $i24) $s24 $o24))
      ((Load $r25 $d25 $p25 $o25) (TLoad TyU64 8 $r25 $d25 $p25 $o25))
      ((Load $w26 $t26 $r26 $d26 $p26 $o26) (TLoad $t26 $w26 $r26 $d26 $p26 $o26))
      ((Store $r27 $p27 $o27 $v27) (TStore 8 $r27 $p27 $o27 $v27))
      ((Store $w28 $r28 $p28 $o28 $v28) (TStore $w28 $r28 $p28 $o28 $v28))
      ((StoreI $r63 $p63 $o63 $k63) (TStoreImm 8 $r63 $p63 $o63 $k63))
      ((StoreI $w64 $r64 $p64 $o64 $k64) (TStoreImm $w64 $r64 $p64 $o64 $k64))
      ((Base $d29 $r29) (TLoadFrame TyPtr $d29 (FBase $r29)))
      ((Len $d30 $r30) (TLoadFrame TyU64 $d30 (FLen $r30)))
      ((Arg0 $d31) (TLoadFrame TyU64 $d31 22))
      ((Arg1 $d32) (TLoadFrame TyU64 $d32 23))
      ((FrameWord $t33 $d33 $j33) (TLoadFrame $t33 $d33 $j33))
      ((TImm $t34 $d34 $k34) $s)
      ((TMov $t35 $d35 $a35) $s)
      ((TBin $o36 $t36 $d36 $a36 $b36) $s)
      ((TBinImm $o56 $t56 $d56 $a56 $k56) $s)
      ((TShift $o37 $t37 $d37 $a37 $s37) $s)
      ((TExtract $t38 $d38 $a38 $l38 $w38) $s)
      ((TCmp $c39 $t39 $d39 $a39 $r39) $s)
      ((TSelect $t40 $d40 $k40 $a40 $b40) $s)
      ((TAddr $r41 $d41 $p41 $i41 $s41 $o41) $s)
      ((TLoad $t42 $w42 $r42 $d42 $p42 $o42) $s)
      ((TLoadFrame $t43 $d43 $j43) $s)
      ((TStore $w44 $r44 $p44 $o44 $v44) $s)
      ((TStoreImm $w65 $r65 $p65 $o65 $k65) $s)
      ($other NotAnInstruction))))

; A datatype instruction with every name bound and every field checked.
(= (tisa:instr $i $env)
   (case $i
     (((TImm $t1 $d1 $k1) (TImm (tisa:ty $t1) (tisa:reg $d1 $env) (tisa:u64 $k1)))
      ((TMov $t2 $d2 $a2) (TMov (tisa:ty $t2) (tisa:reg $d2 $env) (tisa:reg $a2 $env)))
      ((TBin $o3 $t3 $d3 $a3 $b3)
       (let (At $op $ty) (tisa:binop-at $o3 $t3)
         (TBin $op $ty (tisa:reg $d3 $env) (tisa:reg $a3 $env) (tisa:reg $b3 $env))))
      ((TBinImm $o14 $t14 $d14 $a14 $k14)
       (let (At $op14 $ty14) (tisa:binop-at $o14 $t14)
         (TBinImm $op14 $ty14 (tisa:reg $d14 $env) (tisa:reg $a14 $env) (tisa:u64 $k14))))
      ((TShift $o4 $t4 $d4 $a4 $s4)
       (TShift (tisa:shiftop $o4) (tisa:ty $t4) (tisa:reg $d4 $env) (tisa:reg $a4 $env) (tisa:u8 $s4 shift-amount)))
      ((TExtract $t5 $d5 $a5 $l5 $w5)
       (TExtract (tisa:ty $t5) (tisa:reg $d5 $env) (tisa:reg $a5 $env) (tisa:u8 $l5 extract-lsb) (tisa:u8 $w5 extract-width)))
      ((TCmp $c6 $t6 $d6 $a6 (OpReg $b6))
       (TCmp (tisa:cond $c6) (tisa:ty $t6) (tisa:reg $d6 $env) (tisa:reg $a6 $env) (OpReg (tisa:reg $b6 $env))))
      ((TCmp $c7 $t7 $d7 $a7 (OpImm $k7))
       (TCmp (tisa:cond $c7) (tisa:ty $t7) (tisa:reg $d7 $env) (tisa:reg $a7 $env) (OpImm (tisa:u64 $k7))))
      ((TSelect $t8 $d8 $k8 $a8 $b8)
       (TSelect (tisa:ty $t8) (tisa:reg $d8 $env) (tisa:reg $k8 $env) (tisa:reg $a8 $env) (tisa:reg $b8 $env)))
      ((TAddr $r9 $d9 $p9 NONE $s9 $o9)
       (TAddr (tisa:region $r9 $env) (tisa:reg $d9 $env) (tisa:reg $p9 $env) NONE (tisa:u8 $s9 scale) (tisa:s32 $o9)))
      ((TAddr $r10 $d10 $p10 (SOME $x10) $s10 $o10)
       (TAddr (tisa:region $r10 $env) (tisa:reg $d10 $env) (tisa:reg $p10 $env) (SOME (tisa:reg $x10 $env))
              (tisa:u8 $s10 scale) (tisa:s32 $o10)))
      ((TLoad $t11 $w11 $r11 $d11 $p11 $o11)
       (TLoad (tisa:ty $t11) (tisa:u8 $w11 width) (tisa:load-region $r11 $env) (tisa:reg $d11 $env)
              (tisa:reg $p11 $env) (tisa:s32 $o11)))
      ((TLoadFrame $t12 $d12 $j12)
       (TLoadFrame (tisa:ty $t12) (tisa:reg $d12 $env) (tisa:frame-word $j12 $env)))
      ((TStore $w13 $r13 $p13 $o13 $v13)
       (TStore (tisa:u8 $w13 width) (tisa:region $r13 $env) (tisa:reg $p13 $env) (tisa:s32 $o13) (tisa:reg $v13 $env)))
      ((TStoreImm $w15 $r15 $p15 $o15 $k15)
       (TStoreImm (tisa:u8 $w15 width) (tisa:region $r15 $env) (tisa:reg $p15 $env) (tisa:s32 $o15) (tisa:u64 $k15)))
      ($other (tisa:reject (instruction $other))))))

; ---- 5. Resolution -------------------------------------------------------------------
;
; (tisa:resolve S ENV PATH NOTES) is (R CORE NOTES'): CORE the statement with
; every form expanded and every name bound; PATH the statement's path as
; child indices, innermost first; NOTES the annotations so far, newest first,
; each (Note PATH KIND NAME TEXTS) with TEXTS a list of HOL texts, or
; (BlockText CORE) for a block's own text.

(= (tisa:seq-of $items)
   (if (== $items ())
       TSkip
       (let ($first $rest) (decons-atom $items)
         (if (== $rest ()) $first (TSeq $first (cons-atom Seq $rest))))))

(= (tisa:resolve $s $env $path $notes)
   (if (== (get-metatype $s) Expression)
       (tisa:resolve-form $s $env $path $notes)
       (case $s
         ((TSkip (R TSkip $notes))
          (Skip (R TSkip $notes))
          (TLeave (R TLeave $notes))
          ($s0 (tisa:reject (statement $s0)))))))

(= (tisa:resolve-form $s $env $path $notes)
   (case $s
     (((Seq) (R TSkip $notes))
      ((TSeq $a1 $b1)
       (let* (((R $a1r $n1) (tisa:resolve $a1 $env (cons-atom 0 $path) $notes))
              ((R $b1r $n1b) (tisa:resolve $b1 $env (cons-atom 1 $path) $n1)))
         (R (TSeq $a1r $b1r) $n1b)))
      ((TIf $c2 $a2 $b2) (tisa:resolve-if $c2 $a2 $b2 $env $path $notes))
      ((If $c3 $a3) (tisa:resolve-if $c3 $a3 TSkip $env $path $notes))
      ((If $c4 $a4 $b4) (tisa:resolve-if $c4 $a4 $b4 $env $path $notes))
      ((TCountLoop $x5 $n5 $cap5 $body5)
       (let (R $body5r $n5b) (tisa:resolve $body5 $env (cons-atom 0 $path) $notes)
         (R (TCountLoop (tisa:reg $x5 $env) (tisa:reg $n5 $env) (tisa:u32 $cap5 loop-cap) $body5r) $n5b)))
      ((TEarlyLoop $x6 $n6 $k6 $cap6 $body6)
       (let (R $body6r $n6b) (tisa:resolve $body6 $env (cons-atom 0 $path) $notes)
         (R (TEarlyLoop (tisa:reg $x6 $env) (tisa:reg $n6 $env) (tisa:reg $k6 $env) (tisa:u32 $cap6 loop-cap) $body6r)
            $n6b)))
      ((TReturn $o7 $r7) (R (TReturn (tisa:outcome $o7) (tisa:reg $r7 $env)) $notes))
      ((Return $o8 $r8) (R (TReturn (tisa:outcome $o8) (tisa:reg $r8 $env)) $notes))
      ((TFund $u9) (R (TFund (tisa:in $u9 1 4294967296 fund-units)) $notes))
      ((TFundedLoop $u12 $body12 $pause12)
       (let* (((R $body12r $n12) (tisa:resolve $body12 $env (cons-atom 0 $path) $notes))
              ((R $pause12r $n12b) (tisa:resolve $pause12 $env (cons-atom 1 $path) $n12)))
         (R (TFundedLoop (tisa:in $u12 1 4294967296 entry-units) $body12r $pause12r) $n12b)))
      ((TInstr $i10) (R (TInstr (tisa:instr $i10 $env)) $notes))
      ((Invariant $name11 $text11 $loop11)
       (tisa:annotate invariant $name11 ($text11) ($loop11) $env $path $notes))
      ($other (tisa:resolve-variadic $other $env $path $notes)))))

(= (tisa:resolve-if $c $a $b $env $path $notes)
   (let* (((R $ar $na) (tisa:resolve $a $env (cons-atom 1 $path) $notes))
          ((R $br $nb) (tisa:resolve $b $env (cons-atom 2 $path) $na)))
     (R (TIf (tisa:reg $c $env) $ar $br) $nb)))

; Forms with a variable number of statements, then instructions.
(= (tisa:resolve-variadic $s $env $path $notes)
   (let ($head $args) (decons-atom $s)
     (case $head
       ((Seq (tisa:resolve (tisa:seq-of $args) $env $path $notes))
        (Loop (tisa:resolve-loop $args $env $path $notes))
        (EarlyLoop (tisa:resolve-early-loop $args $env $path $notes))
        (With (let ($binds $body) (tisa:split-bindings $args ())
                (tisa:resolve (tisa:seq-of $body) (tisa:bind-registers $binds $env) $path $notes)))
        (Block (let ($name $body) (decons-atom $args)
                 (tisa:annotate block $name Own $body $env $path $notes)))
        (Spec (let ($name $more) (decons-atom $args)
                (let (($pre $post $fail) $body) (tisa:split 3 $more)
                  (tisa:annotate spec $name ($pre $post $fail) $body $env $path $notes))))
        (Note (let ($kind $more) (decons-atom $args)
                (let (($name $texts) $body) (tisa:split 2 $more)
                  (tisa:annotate $kind $name $texts $body $env $path $notes))))
        ($h (let $i (tisa:instruction-form $s)
              (if (== $i NotAnInstruction)
                  (tisa:reject (statement $s))
                  (R (TInstr (tisa:instr $i $env)) $notes))))))))

; The first n elements of a list, and the rest.
(= (tisa:split $n $items)
   (if (== $n 0)
       (() $items)
       (if (== $items ())
           (tisa:reject (too-few-arguments $n))
           (let* ((($x $rest) (decons-atom $items))
                  (($taken $left) (tisa:split (- $n 1) $rest)))
             ((cons-atom $x $taken) $left)))))

(= (tisa:resolve-loop $args $env $path $notes)
   (let (($x $n $cap) $body) (tisa:split 3 $args)
     (tisa:resolve (TCountLoop $x $n $cap (tisa:seq-of $body)) $env $path $notes)))

(= (tisa:resolve-early-loop $args $env $path $notes)
   (let (($x $n $k $cap) $body) (tisa:split 4 $args)
     (tisa:resolve (TEarlyLoop $x $n $k $cap (tisa:seq-of $body)) $env $path $notes)))

; An annotated statement: its notes come after the notes before it and before
; the notes inside it, so that the notes are listed in statement order.
(= (tisa:annotate $kind $name $texts $body $env $path $notes)
   (let (R $core $inner) (tisa:resolve (tisa:seq-of $body) $env $path ())
     (let $note (Note (tisa:path-text $path) $kind $name (if (== $texts Own) (BlockText $core) $texts))
       (R $core (append $inner (cons-atom $note $notes))))))

(= (tisa:path-text $path)
   (str:join "." (map-atom (reverse $path) $k (str:number->string $k))))

; ---- 6. Programs ----------------------------------------------------------------------
;
; (tisa:program NAME (Regions (Region NAME MODE MIN ALIGN) ...)
;                  (Registers (As NAME REG) ...)
;                  (Init (Entry NAME TYPE) | (Entry NAME TyPtr REGION) ...)
;                  BODY)
; Regions are numbered in order (MODE RW, RO or NONE). Registers bind names
; to v0..v11 (a name may also be bound to an earlier name). Init lists the
; registers set on entry, v1..v5 (SEMANTICS.txt, section 3).

(= (tisa:regions $decls $k $env-acc $decl-acc)
   (if (== $decls ())
       (Decls (reverse $decl-acc) $env-acc)
       (let ($d $more) (decons-atom $decls)
         (case $d
           (((Region $name $mode $min $align)
             (tisa:regions $more (+ $k 1) (cons-atom (Bound $name $k) $env-acc)
                         (cons-atom ((tisa:mode $mode) (tisa:u32 $min region-length) (tisa:u32 $align region-alignment))
                                    $decl-acc)))
            ($other (tisa:reject (region-declaration $other expected (Region NAME MODE MIN ALIGN)))))))))

(= (tisa:init-entry $entry $env)
   (case $entry
     (((Entry $n1 $t1) (let $r1 (tisa:reg $n1 $env)
                         (if (== $t1 TyPtr) (tisa:reject (pointer-needs-a-region $n1))
                             ((tisa:in $r1 1 6 entry-register) (tisa:ty $t1) 0))))
      ((Entry $n2 TyPtr $g2) ((tisa:in (tisa:reg $n2 $env) 1 6 entry-register) TyPtr (tisa:region $g2 $env)))
      ($e3 (tisa:reject (init-entry $e3 expected (Entry NAME TYPE)))))))

; Insertion by register number; a register listed twice is refused.
(= (tisa:insert-init $e $sorted)
   (if (== $sorted ())
       ($e)
       (let* ((($first $rest) (decons-atom $sorted))
              (($r $t $g) $e)
              (($r0 $t0 $g0) $first))
         (if (< $r $r0)
             (cons-atom $e $sorted)
             (if (== $r $r0)
                 (tisa:reject (entry-register-twice $r))
                 (cons-atom $first (tisa:insert-init $e $rest)))))))

(= (tisa:inits $entries $env)
   (foldl-atom $entries () $acc $e (tisa:insert-init (tisa:init-entry $e $env) $acc)))

(= (tisa:program $name $regions $registers $init $body)
   (let* ((($rh $decls) (decons-atom $regions))
          (($gh $binds) (decons-atom $registers))
          (($ih $entries) (decons-atom $init))
          ($checked (if (and (== $rh Regions) (and (== $gh Registers) (== $ih Init)))
                        ok
                        (tisa:reject (program-expects Regions Registers Init))))
          ((Decls $decl-list $region-env) (tisa:regions $decls 0 () ()))
          ($env (tisa:bind-registers $binds (Env (tisa:machine-registers) $region-env)))
          ($init-list (tisa:inits $entries $env))
          ((R $root $notes) (tisa:resolve $body $env () ())))
     (TisaProgram $name (TProg $decl-list $init-list $root) (reverse $notes))))

; Exactly one program, or a loud stop: a form that resolves to nothing, or to
; several things, is an error in the program, never a silent drop. MAKE names
; a function of no arguments that returns the program, so that the program is
; made inside the count.
(= (tisa:the-program $make)
   (let $all (collapse ($make))
     (if (== (length $all) 1)
         (car-atom $all)
         (tisa:reject (program $make resolved-to (length $all) results)))))

; ---- 7. The HOL text --------------------------------------------------------------------
;
; tisa_print.c in HOL style, piece by piece: a printer takes the pieces so
; far (newest first) and adds its own.

(= (tisa:num $n) (str:number->string $n))
(= (tisa:sym $s) (str:symbol->string $s))
(= (tisa:cat $pieces) (str:join "" $pieces))

(= (tisa:word-text $k) (tisa:cat ("(word " (tisa:num $k) ")")))
(= (tisa:int-text $o)
   (if (< $o 0)
       (tisa:cat ("(-- &" (tisa:num (- 0 $o)) ":int)"))
       (tisa:cat ("(&" (tisa:num $o) ":int)"))))

(= (tisa:instr-text $i)
   (case $i
     (((TImm $t1 $d1 $k1)
       (tisa:cat ("(TImm " (tisa:sym $t1) " " (tisa:num $d1) " " (tisa:word-text $k1) ")")))
      ((TMov $t2 $d2 $a2)
       (tisa:cat ("(TMov " (tisa:sym $t2) " " (tisa:num $d2) " " (tisa:num $a2) ")")))
      ((TBin $o3 $t3 $d3 $a3 $b3)
       (tisa:cat ("(TBin " (tisa:sym $o3) " " (tisa:sym $t3) " " (tisa:num $d3) " " (tisa:num $a3) " " (tisa:num $b3) ")")))
      ((TBinImm $o14 $t14 $d14 $a14 $k14)
       (tisa:cat ("(TBinImm " (tisa:sym $o14) " " (tisa:sym $t14) " " (tisa:num $d14) " " (tisa:num $a14) " " (tisa:word-text $k14) ")")))
      ((TShift $o4 $t4 $d4 $a4 $s4)
       (tisa:cat ("(TShift " (tisa:sym $o4) " " (tisa:sym $t4) " " (tisa:num $d4) " " (tisa:num $a4) " " (tisa:num $s4) ")")))
      ((TExtract $t5 $d5 $a5 $l5 $w5)
       (tisa:cat ("(TExtract " (tisa:sym $t5) " " (tisa:num $d5) " " (tisa:num $a5) " " (tisa:num $l5) " " (tisa:num $w5) ")")))
      ((TCmp $c6 $t6 $d6 $a6 (OpImm $k6))
       (tisa:cat ("(TCmp " (tisa:sym $c6) " " (tisa:sym $t6) " " (tisa:num $d6) " " (tisa:num $a6)
                " (OpImm " (tisa:word-text $k6) "))")))
      ((TCmp $c7 $t7 $d7 $a7 (OpReg $b7))
       (tisa:cat ("(TCmp " (tisa:sym $c7) " " (tisa:sym $t7) " " (tisa:num $d7) " " (tisa:num $a7)
                " (OpReg " (tisa:num $b7) "))")))
      ((TSelect $t8 $d8 $k8 $a8 $b8)
       (tisa:cat ("(TSelect " (tisa:sym $t8) " " (tisa:num $d8) " " (tisa:num $k8) " " (tisa:num $a8) " " (tisa:num $b8) ")")))
      ((TAddr $r9 $d9 $p9 NONE $s9 $o9)
       (tisa:cat ("(TAddr " (tisa:num $r9) " " (tisa:num $d9) " " (tisa:num $p9) " NONE " (tisa:num $s9) " "
                (tisa:int-text $o9) ")")))
      ((TAddr $r10 $d10 $p10 (SOME $x10) $s10 $o10)
       (tisa:cat ("(TAddr " (tisa:num $r10) " " (tisa:num $d10) " " (tisa:num $p10) " (SOME " (tisa:num $x10) ") "
                (tisa:num $s10) " " (tisa:int-text $o10) ")")))
      ((TLoad $t11 $w11 $r11 $d11 $p11 $o11)
       (tisa:cat ("(TLoad " (tisa:sym $t11) " " (tisa:num $w11) " " (tisa:num $r11) " " (tisa:num $d11) " "
                (tisa:num $p11) " " (tisa:int-text $o11) ")")))
      ((TLoadFrame $t12 $d12 $j12)
       (tisa:cat ("(TLoadFrame " (tisa:sym $t12) " " (tisa:num $d12) " " (tisa:num $j12) ")")))
      ((TStore $w13 $r13 $p13 $o13 $v13)
       (tisa:cat ("(TStore " (tisa:num $w13) " " (tisa:num $r13) " " (tisa:num $p13) " " (tisa:int-text $o13) " "
                (tisa:num $v13) ")")))
      ((TStoreImm $w15 $r15 $p15 $o15 $k15)
       (tisa:cat ("(TStoreImm " (tisa:num $w15) " " (tisa:num $r15) " " (tisa:num $p15) " " (tisa:int-text $o15) " "
                (tisa:word-text $k15) ")")))
      ($other (tisa:reject (print-instruction $other))))))

(= (tisa:stmt-pieces $s $acc)
   (case $s
     ((TSkip (cons-atom "TSkip" $acc))
      (TLeave (cons-atom "TLeave" $acc))
      ((TInstr $i1) (cons-atom (tisa:cat ("(TInstr " (tisa:instr-text $i1) ")")) $acc))
      ((TSeq $a2 $b2)
       (cons-atom ")" (tisa:stmt-pieces $b2 (cons-atom " " (tisa:stmt-pieces $a2 (cons-atom "(TSeq " $acc))))))
      ((TIf $c3 $a3 $b3)
       (cons-atom ")" (tisa:stmt-pieces $b3 (cons-atom " " (tisa:stmt-pieces $a3
         (cons-atom (tisa:cat ("(TIf " (tisa:num $c3) " ")) $acc))))))
      ((TCountLoop $x4 $n4 $cap4 $body4)
       (cons-atom ")" (tisa:stmt-pieces $body4
         (cons-atom (tisa:cat ("(TCountLoop " (tisa:num $x4) " " (tisa:num $n4) " " (tisa:num $cap4) " ")) $acc))))
      ((TEarlyLoop $x5 $n5 $k5 $cap5 $body5)
       (cons-atom ")" (tisa:stmt-pieces $body5
         (cons-atom (tisa:cat ("(TEarlyLoop " (tisa:num $x5) " " (tisa:num $n5) " " (tisa:num $k5) " " (tisa:num $cap5) " "))
                    $acc))))
      ((TFundedLoop $u8 $body8 $pause8)
       (cons-atom ")" (tisa:stmt-pieces $pause8 (cons-atom " " (tisa:stmt-pieces $body8
         (cons-atom (tisa:cat ("(TFundedLoop " (tisa:num $u8) " ")) $acc))))))
      ((TReturn $o6 $r6) (cons-atom (tisa:cat ("(TReturn " (tisa:num $o6) " " (tisa:num $r6) ")")) $acc))
      ((TFund $u7) (cons-atom (tisa:cat ("(TFund " (tisa:num $u7) ")")) $acc))
      ($other (tisa:reject (print-statement $other))))))

(= (tisa:stmt-text $s) (tisa:cat (reverse (tisa:stmt-pieces $s ()))))

(= (tisa:decl-text ($m $min $align)) (tisa:cat ("(" (tisa:num $m) "," (tisa:num $min) "," (tisa:num $align) ")")))
(= (tisa:init-text ($r $t $g)) (tisa:cat ("(" (tisa:num $r) "," (tisa:sym $t) "," (tisa:num $g) ")")))

(= (tisa:prog-text (TProg $decls $inits $root))
   (tisa:cat ("(TProg [" (str:join "; " (map-atom $decls $d (tisa:decl-text $d)))
            "] [" (str:join "; " (map-atom $inits $e (tisa:init-text $e)))
            "] " (tisa:stmt-text $root) ")")))

; The HOL text of a resolved program.
(= (tisa:hol-text (TisaProgram $name $prog $notes)) (tisa:prog-text $prog))

; The S-expression text (tisa_print_program's other style) is the atom's own.
(= (tisa:sexpr-text (TisaProgram $name $prog $notes)) (repr $prog))

; ---- 8. Notes ----------------------------------------------------------------------------
;
; One line per annotation, in statement order, loadable as OCaml once
; tisa_note is defined:
;   tisa_note "PROGRAM" "PATH" "KIND" "NAME" [`TEXT`; ...];;
; A block's text is its statement's HOL text.

(= (tisa:note-texts $texts)
   (case $texts
     (((BlockText $core) (tisa:cat ("[`" (tisa:stmt-text $core) "`]")))
      ($list (tisa:cat ("[" (str:join "; " (map-atom $list $t (tisa:cat ("`" $t "`")))) "]"))))))

(= (tisa:note-line $program (Note $path $kind $name $texts))
   (tisa:cat ("tisa_note \"" (tisa:sym $program) "\" \"" $path "\" \"" (tisa:sym $kind) "\" \"" (tisa:sym $name) "\" "
            (tisa:note-texts $texts) ";;\n")))

(= (tisa:notes-text (TisaProgram $name $prog $notes))
   (tisa:cat (map-atom $notes $n (tisa:note-line $name $n))))

; ---- 9. Files ------------------------------------------------------------------------------
;
; The program text without a final newline, exactly as tisa_print_program
; writes it; the notes as lines.

(= (tisa:write-text $program $path) (fs:write $path (tisa:hol-text $program)))
(= (tisa:write-notes $program $path) (fs:write $path (tisa:notes-text $program)))

; (tisa:write MAKE TEXT NOTES): the one program MAKE returns, to both files.
(= (tisa:write $make $text-path $notes-path)
   (let* (($program (tisa:the-program $make))
          ($text (tisa:write-text $program $text-path))
          ($notes (tisa:write-notes $program $notes-path)))
     (Wrote $text-path $notes-path)))
