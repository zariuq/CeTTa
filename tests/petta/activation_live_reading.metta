; P-DEF-4 live-reading regression suite for planned equation activations.
; On baseline f4761852 under CETTA_OPEN_EQUATIONS_REFERENCE=1, all six E4
; paths below fail to see the newly installed late-fnN equation; with the
; shared live-reading guards (petta_machine_live_plan and
; petta_machine_call_free_data_holds) all six evaluate live to 99 / Yes.

; E4a: root planned DATA occurrence.
(FnTag inst1 install-late1)
(= (install-late1) (add-atom &self (= (late-fn1 1) 99)))
(= (dyn-root $tag $k)
   (let* (($f (match &self (FnTag $tag $fn) $fn))
          ($_ ($f)))
     (late-fn1 1)))
!(CaseE4Root (dyn-root inst1 $o))

; E4b: nested call-free DATA constructor (Box (late-fn2 1)).
(FnTag inst2 install-late2)
(= (install-late2) (add-atom &self (= (late-fn2 1) 99)))
(= (dyn-nested-data $tag $k)
   (let* (($f (match &self (FnTag $tag $fn) $fn))
          ($_ ($f)))
     (Box (late-fn2 1))))
!(CaseE4NestedData (dyn-nested-data inst2 $o))

; E4c: pure data segment (Pair (+ 1 2) (late-fn3 1)).
(FnTag inst3 install-late3)
(= (install-late3) (add-atom &self (= (late-fn3 1) 99)))
(= (dyn-pure-data-seg $tag $k)
   (let* (($f (match &self (FnTag $tag $fn) $fn))
          ($_ ($f)))
     (Pair (+ 1 2) (late-fn3 1))))
!(CaseE4PureDataSeg (dyn-pure-data-seg inst3 $o))

; E4d: scalar if tail-segment branch reaching planned DATA.
(FnTag inst4 install-late4)
(= (install-late4) (add-atom &self (= (late-fn4 1) 99)))
(= (dyn-scalar-if-branch $tag $n $k)
   (let* (($f (match &self (FnTag $tag $fn) $fn))
          ($_ ($f)))
     (if (== $n 1) (late-fn4 1) 0)))
!(CaseE4ScalarIf (dyn-scalar-if-branch inst4 1 $o))

; E4e: prepared condition inside if with call-free DATA argument.
(= (is-ninety-nine $x) (== $x 99))
(FnTag inst5 install-late5)
(= (install-late5) (add-atom &self (= (late-fn5 1) 99)))
(= (dyn-prepared-cond $tag $k)
   (let* (($f (match &self (FnTag $tag $fn) $fn))
          ($_ ($f)))
     (if (is-ninety-nine (late-fn5 1)) Yes No)))
!(CaseE4PreparedCond (dyn-prepared-cond inst5 $o))

; E4f: relation-slot argument sequence where an earlier call mutates the
; program before a later DATA argument is read.
(= (pair2 $a $b) (Pair $a $b))
(FnTag inst6 install-late6)
(= (install-late6) (add-atom &self (= (late-fn6 1) 99)))
(= (dyn-slot-arg $tag $k)
   (let $f (match &self (FnTag $tag $fn) $fn)
     (pair2 ($f) (late-fn6 1))))
!(CaseE4SlotArg (dyn-slot-arg inst6 $o))

; get-metatype operand probe: get-metatype itself preserves the program, but
; an effectful operand that installs an equation still triggers live reading.
(= (ins-mt) (let $_ (add-atom &self (= (mt-late 1) 77)) foo))
(= (run-mt $o) (let $m (get-metatype (ins-mt)) (Pair $m (mt-late 1))))
!(CaseMtOperand (run-mt $open))
