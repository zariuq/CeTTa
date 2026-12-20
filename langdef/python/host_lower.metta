; What Lower.module asks the host (LowerHost.metta): the ISO C11 text of each
; statement it lowers, written from templates.  A text is a tree the host
; writes out in order: strings as they are, integers in decimal, and
;   (low:const X)   the index of X in the module's constant table
;   (low:pre X)     X entered in that table here (no text), so the constants
;                   are numbered in the order the lowering asks for them
;   (low:span X)    the index of the span X in the module's span table
;   (low:nested X)  no text: the code object X is lowered after this one
;   (low:decl T)    the text T among the module's declarations
;   (low:fn FID CODE FAST MODULE)  no text: the function py_fn_FID lowers
;                   CODE; FAST, MODULE whether it is called positionally
;                   and whether it is the module's body
; any other expression the texts of its elements in order, (low:nil) none.
; The state (low:st TMP IC LBL FID FAST ITERS): the next temporary,
; inline-cache, label and function numbers of the module, whether the function
; being lowered keeps its locals in its C array L[] (fast), and the
; temporaries of its body only a for loop iterates (pyhost:private-iters).
!(import! &self str)
!(import! &self integer)
!(import! &self NativeAbi)

; The lowering as a text stage (native/rule_components/rc_text_stage.h): its
; words, each a term of its constructor, and the state a module's lowering
; begins in: no temporaries, inline caches, labels or functions yet, no fast
; locals, no temporaries a loop owns.
(= (text-stage:vocabulary)
   (text:words (LBegin) (LCode () ()) (LFinish ()) (low:out () ()) (low:nil) (low:const ()) (low:pre ())
     (low:span ()) (low:nested ()) (low:decl ()) (low:fn () () () ()) (LCons () ()) (LNil) (low:cat)
     (c:code () () () () () () () () ()) (low:st 0 0 0 0 false ())))

; ---------------------------------------------------------------- abrupt completion
; Where a raise of the exception EXC (a C expression) goes in the handler stack H:
; the innermost try, handler, finally, finally clause or with on the way out
(= (pyhost:low-raise-prop $h $exc)
   (case $h
     (((lh:top) ("{ eh_exc = (" $exc "); goto fn_raise; }\n"))
      ((lh:try $id $up) ("{ eh_exc = (" $exc "); goto eh_catch_" $id "; }\n"))
      ((lh:handling $id $up) ("{ pend_k = NATIVE_PEND_RAISE; pend_v = nw_from_atom_ptr(" $exc "); goto eh_uh_" $id "; }\n"))
      ((lh:finally $id $up) ("{ pend_k = NATIVE_PEND_RAISE; pend_v = nw_from_atom_ptr(" $exc "); goto eh_fin_" $id "; }\n"))
      ((lh:finrun $id $up) ("{ pend_k = NATIVE_PEND_RAISE; pend_v = nw_from_atom_ptr(" $exc "); goto eh_fr_" $id "; }\n"))
      ((lh:with $id $up) ("{ pend_k = NATIVE_PEND_RAISE; pend_v = nw_from_atom_ptr(" $exc "); goto eh_with_" $id "; }\n"))
      ((lh:block $l $id $up) (pyhost:low-raise-prop $up $exc))
      ((lh:loop $l $id $up) (pyhost:low-raise-prop $up $exc)))))

; a fresh raise: the exception started (its traceback entry), then where it goes
(= (pyhost:low-raise-fresh $h $exc)
   ("{ Atom *_re = rt->raise_start(vm, &nf, " $exc "); " (pyhost:low-raise-prop $h "_re") "}\n"))

; a return of the value V (a C expression): through the cleanups on the way out
(= (pyhost:low-return-val $h $v)
   (case $h
     (((lh:top) ("{ NativeWord _rv = (" $v "); rt->frame_pop(vm, &nf); return native_ok(_rv); }\n"))
      ((lh:handling $id $up) ("{ pend_k = NATIVE_PEND_RETURN; pend_v = (" $v "); goto eh_uh_" $id "; }\n"))
      ((lh:finally $id $up) ("{ pend_k = NATIVE_PEND_RETURN; pend_v = (" $v "); goto eh_fin_" $id "; }\n"))
      ((lh:finrun $id $up) ("{ pend_k = NATIVE_PEND_RETURN; pend_v = (" $v "); goto eh_fr_" $id "; }\n"))
      ((lh:with $id $up) ("{ pend_k = NATIVE_PEND_RETURN; pend_v = (" $v "); goto eh_with_" $id "; }\n"))
      ((lh:try $id $up) (pyhost:low-return-val $up $v))
      ((lh:block $l $id $up) (pyhost:low-return-val $up $v))
      ((lh:loop $l $id $up) (pyhost:low-return-val $up $v)))))

; a break (CONT false) or continue (CONT true) of the label L: to its block or
; loop, through the first cleanup met on the way (CLEAN, (low:none) before one)
(= (pyhost:low-jump $l $h $cont) (pyhost:low-jump-scan $l $h $cont (low:none)))
(= (pyhost:low-jump-scan $l $h $cont $clean)
   (case $h
     (((lh:top) (low:nil))
      ((lh:loop $l2 $id $up)
        (if (== $l2 $l) (pyhost:low-jump-to $id $cont $clean) (pyhost:low-jump-scan $l $up $cont $clean)))
      ((lh:block $l2 $id $up)
        (if $cont (pyhost:low-jump-scan $l $up $cont $clean)
          (if (== $l2 $l) (pyhost:low-jump-to $id $cont $clean) (pyhost:low-jump-scan $l $up $cont $clean))))
      ((lh:handling $id $up) (pyhost:low-jump-scan $l $up $cont (pyhost:low-first-clean $clean "eh_uh" $id)))
      ((lh:finally $id $up) (pyhost:low-jump-scan $l $up $cont (pyhost:low-first-clean $clean "eh_fin" $id)))
      ((lh:finrun $id $up) (pyhost:low-jump-scan $l $up $cont (pyhost:low-first-clean $clean "eh_fr" $id)))
      ((lh:with $id $up) (pyhost:low-jump-scan $l $up $cont (pyhost:low-first-clean $clean "eh_with" $id)))
      ((lh:try $id $up) (pyhost:low-jump-scan $l $up $cont $clean)))))
(= (pyhost:low-first-clean $clean $pfx $id) (case $clean (((low:none) (low:clean $pfx $id)) ($c $c))))
(= (pyhost:low-jump-to $id $cont $clean)
   (case $clean
     (((low:none) ("goto " (if $cont "lp_cont" "lbl_brk") "_" $id ";\n"))
      ((low:clean $pfx $cid)
        ("{ pend_k = " (if $cont "NATIVE_PEND_CONTINUE" "NATIVE_PEND_BREAK") "; pend_l = " $id "; goto " $pfx "_" $cid "; }\n")))))

; a completion saved in PK, PV, PL (C names) dispatched again in H: a raise or
; a return as above, a break or continue to the labels H holds up to its next
; cleanup, and through that cleanup beyond them
(= (pyhost:low-redispatch $h $pk $pv $pl)
   ("if (" $pk " != NATIVE_PEND_NONE) {\n"
    "  int _dpk = (" $pk "); NativeWord _dpv = (" $pv "); int _dpl = (" $pl "); (void)_dpl;\n"
    "  if (_dpk == NATIVE_PEND_RAISE) { " (pyhost:low-raise-prop $h "nw_atom_ptr(_dpv)")
    "  } else if (_dpk == NATIVE_PEND_RETURN) { " (pyhost:low-return-val $h "_dpv")
    "  } else if (_dpk == NATIVE_PEND_BREAK) {\n" (pyhost:low-break-chain $h false)
    "  } else if (_dpk == NATIVE_PEND_CONTINUE) {\n" (pyhost:low-continue-chain $h false)
    "  }\n}\n"))
(= (pyhost:low-else $any) (if $any "else " ""))
(= (pyhost:low-chain-clean $kind $pfx $id $any)
   ("    " (pyhost:low-else $any) "{ pend_k = " $kind "; pend_l = _dpl; goto " $pfx "_" $id "; }\n"))
(= (pyhost:low-break-chain $h $any)
   (case $h
     (((lh:top) (low:nil))
      ((lh:block $l $id $up)
        (("    " (pyhost:low-else $any) "if (_dpl == " $id ") goto lbl_brk_" $id ";\n") (pyhost:low-break-chain $up true)))
      ((lh:loop $l $id $up)
        (("    " (pyhost:low-else $any) "if (_dpl == " $id ") goto lbl_brk_" $id ";\n") (pyhost:low-break-chain $up true)))
      ((lh:handling $id $up) (pyhost:low-chain-clean "NATIVE_PEND_BREAK" "eh_uh" $id $any))
      ((lh:finally $id $up) (pyhost:low-chain-clean "NATIVE_PEND_BREAK" "eh_fin" $id $any))
      ((lh:finrun $id $up) (pyhost:low-chain-clean "NATIVE_PEND_BREAK" "eh_fr" $id $any))
      ((lh:with $id $up) (pyhost:low-chain-clean "NATIVE_PEND_BREAK" "eh_with" $id $any))
      ((lh:try $id $up) (pyhost:low-break-chain $up $any)))))
(= (pyhost:low-continue-chain $h $any)
   (case $h
     (((lh:top) (low:nil))
      ((lh:loop $l $id $up)
        (("    " (pyhost:low-else $any) "if (_dpl == " $id ") goto lp_cont_" $id ";\n") (pyhost:low-continue-chain $up true)))
      ((lh:block $l $id $up) (pyhost:low-continue-chain $up $any))
      ((lh:handling $id $up) (pyhost:low-chain-clean "NATIVE_PEND_CONTINUE" "eh_uh" $id $any))
      ((lh:finally $id $up) (pyhost:low-chain-clean "NATIVE_PEND_CONTINUE" "eh_fin" $id $any))
      ((lh:finrun $id $up) (pyhost:low-chain-clean "NATIVE_PEND_CONTINUE" "eh_fr" $id $any))
      ((lh:with $id $up) (pyhost:low-chain-clean "NATIVE_PEND_CONTINUE" "eh_with" $id $any))
      ((lh:try $id $up) (pyhost:low-continue-chain $up $any)))))

; ---------------------------------------------------------------- the state
(= (pyhost:low-fast (low:st $t $ic $l $f $fast $its)) $fast)
(= (pyhost:low-tmp (low:st $t $ic $l $f $fast $its)) $t)
(= (pyhost:low-next-tmp (low:st $t $ic $l $f $fast $its)) (low:st (+ $t 1) $ic $l $f $fast $its))
(= (pyhost:low-ic (low:st $t $ic $l $f $fast $its)) $ic)
(= (pyhost:low-next-ic (low:st $t $ic $l $f $fast $its)) (low:st $t (+ $ic 1) $l $f $fast $its))
(= (pyhost:low-lbl (low:st $t $ic $l $f $fast $its)) $l)
(= (pyhost:low-next-lbl (low:st $t $ic $l $f $fast $its)) (low:st $t $ic (+ $l 1) $f $fast $its))
; whether the temporary operand X, (c:tmp I), only a for loop iterates
(= (pyhost:low-iterated $x (low:st $t $ic $l $f $fast $its))
   (case $x (((c:tmp $i) (pyhost:in-list $i $its)) ($other false))))
(= (pyhost:in-list $x $xs)
   (if (== $xs ()) false (let ($y $rest) (decons-atom $xs) (if (== $x $y) true (pyhost:in-list $x $rest)))))

; The temporaries of a body that only a for loop's iteration reads (Core.module's
; FOR): each assigned (c:iter X) and otherwise only the operand of (c:next), so
; the loop's own iterator lives in no other place (the runtime may keep it
; outside the heap: rt->for_iter, rt->for_next); the code objects the body
; holds are their own
(= (pyhost:private-iters $body) (pyhost:private-of (pyhost:iter-targets $body ()) $body))
(= (pyhost:iter-targets $x $acc)
   (if (== (get-metatype $x) Expression)
     (case $x
       (((c:assign (c:tmp $i) (c:iter $o)) (pyhost:iter-targets $o (cons-atom $i $acc)))
        ((c:code $nm $q $a $ns $cs $fs $fl $b $cf) $acc)
        ($other (pyhost:iter-targets-in $x $acc))))
     $acc))
(= (pyhost:iter-targets-in $xs $acc)
   (if (== $xs ()) $acc
     (let ($y $rest) (decons-atom $xs) (pyhost:iter-targets-in $rest (pyhost:iter-targets $y $acc)))))
(= (pyhost:private-of $is $body)
   (if (== $is ()) ()
     (let ($i $rest) (decons-atom $is)
       (let $more (pyhost:private-of $rest $body)
         (if (pyhost:only-iterated $i $body) (cons-atom $i $more) $more)))))
; every (c:tmp I) of X the target of an (c:iter) assignment or the operand of (c:next)
(= (pyhost:only-iterated $i $x)
   (if (== (get-metatype $x) Expression)
     (case $x
       (((c:tmp $j) (!= $j $i))
        ((c:assign (c:tmp $j) (c:iter $o)) (if (== $j $i) (pyhost:only-iterated $i $o) (pyhost:only-iterated-in $i $x)))
        ((c:next (c:tmp $j)) true)
        ((c:code $nm $q $a $ns $cs $fs $fl $b $cf) true)
        ($other (pyhost:only-iterated-in $i $x))))
     true))
(= (pyhost:only-iterated-in $i $xs)
   (if (== $xs ()) true
     (let ($y $rest) (decons-atom $xs) (if (pyhost:only-iterated $i $y) (pyhost:only-iterated-in $i $rest) false))))

; ---------------------------------------------------------------- operands
; whether V is a machine integer the value word holds unboxed: 62 bits
(= (pyhost:low-small-int $v)
   (if (== (get-type $v) Number)
       (if (== (integer:and $v -1) $v)
           (if (< $v -2305843009213693952) false (< $v 2305843009213693952))
           false)
       false))
; a constant's value word, or (low:none) when it is no singleton or small integer
(= (pyhost:low-const-word $v)
   (case $v
     (((py:None) "NW_NONE")
      ((py:True) "NW_TRUE")
      ((py:False) "NW_FALSE")
      ($other
        (if (== (get-type $v) Bool) (if $v "NW_TRUE" "NW_FALSE")
          (if (== (get-metatype $v) Symbol) (pyhost:low-symbol-word (str:symbol->string $v))
            (if (pyhost:low-small-int $v) ("nw_from_i64(INT64_C(" $v "))") (low:none))))))))
(= (pyhost:low-symbol-word $name)
   (case $name
     (("true" "NW_TRUE") ("false" "NW_FALSE") ("py:True" "NW_TRUE") ("py:False" "NW_FALSE")
      ($other (low:none)))))

; the atom A evaluated into the C variable DST: (low:out TEXT STATE)
(= (pyhost:low-eval $a $dst $h $st)
   (case $a
     (((c:const $v)
        (let $w (pyhost:low-const-word $v)
          (case $w
            (((low:none) (low:out ((low:pre $v) $dst " = nw_from_atom_ptr(consts[" (low:const $v) "]);\n") $st))
             ($word (low:out ($dst " = " $word ";\n") $st))))))
      ((c:local $i)
        (if (pyhost:low-fast $st)
            (low:out ($dst " = L[" $i "]; if (" $dst " == NW_UNBOUND) { NativeRet _ur = rt->unbound_local(vm, code_atom, " $i "); "
                      (pyhost:low-raise-fresh $h "_ur.outcome.term") "}\n") $st)
            (low:out ("{ NativeRet _lr = rt->load_vec_local(vm, &nf, " $i "); if (!native_is_ok(_lr)) "
                      (pyhost:low-raise-fresh $h "_lr.outcome.term") $dst " = _lr.nv; }\n") $st)))
      ((c:tmp $i)
        (if (pyhost:low-fast $st)
            (low:out ($dst " = L[" $i "];\n") $st)
            (low:out ("{ NativeRet _lr = rt->load_vec_tmp(vm, &nf, " $i "); " $dst " = _lr.nv; }\n") $st)))
      ((c:global $n)
        (let $ic (pyhost:low-ic $st)
          (low:out ((low:pre $n) "{ static NativeGlobalIC _gic_" $ic " = {0}; NativeRet _gr = rt->load_global(vm, &nf, consts["
                    (low:const $n) "], &_gic_" $ic "); if (!native_is_ok(_gr)) " (pyhost:low-raise-fresh $h "_gr.outcome.term")
                    $dst " = _gr.nv; }\n")
                   (pyhost:low-next-ic $st))))
      ((c:name $n)
        (let $ic (pyhost:low-ic $st)
          (low:out ((low:pre $n) "{ static MutReadCache _nrc_" $ic " = {0}; NativeRet _nr = rt->load_name(vm, &nf, consts["
                    (low:const $n) "], &_nrc_" $ic "); if (!native_is_ok(_nr)) " (pyhost:low-raise-fresh $h "_nr.outcome.term")
                    $dst " = _nr.nv; }\n")
                   (pyhost:low-next-ic $st))))
      ((c:cell $i)
        (low:out ("{ NativeRet _cr = rt->load_cell(vm, &nf, " $i "); if (!native_is_ok(_cr)) "
                  (pyhost:low-raise-fresh $h "_cr.outcome.term") $dst " = _cr.nv; }\n") $st))
      ((c:cellref $i)
        (low:out ("{ NativeRet _cr = rt->load_cellref(vm, &nf, " $i "); " $dst " = _cr.nv; }\n") $st))
      ((c:dict-or-cell $i $n)
        (low:out ((low:pre $n) "{ NativeRet _dr = rt->load_dict_or_cell(vm, &nf, " $i ", consts[" (low:const $n) "]); if (!native_is_ok(_dr)) "
                  (pyhost:low-raise-fresh $h "_dr.outcome.term") $dst " = _dr.nv; }\n") $st))
      ((c:dict-or-global $i $n)
        (low:out ((low:pre $n) "{ NativeRet _dr = rt->load_dict_or_global(vm, &nf, " $i ", consts[" (low:const $n) "]); if (!native_is_ok(_dr)) "
                  (pyhost:low-raise-fresh $h "_dr.outcome.term") $dst " = _dr.nv; }\n") $st))
      ((c:namespace) (low:out ($dst " = nw_from_atom_ptr(ns);\n") $st))
      ($other
        (low:out ((low:pre $a) "{ NativeRet _ar = rt->eval_core_atom(vm, &nf, consts[" (low:const $a) "]); if (!native_is_ok(_ar)) "
                  (pyhost:low-raise-fresh $h "_ar.outcome.term") $dst " = _ar.nv; }\n") $st)))))

; atoms evaluated in order into DST[0], DST[1], ... (DST a C array's name): (low:out TEXT STATE)
(= (pyhost:low-eval-list $xs $dst $i $h $st $acc)
   (case $xs
     (((LCons $x $rest)
        (let (low:out $t $st1) (pyhost:low-eval $x ($dst "[" $i "]") $h $st)
          (pyhost:low-eval-list $rest $dst (+ $i 1) $h $st1 ($acc $t))))
      ($other (low:out $acc $st)))))

; the C value VAL stored where the target T says: (low:out TEXT STATE)
(= (pyhost:low-store $t $val $h $st)
   (case $t
     (((c:discard) (low:out ("(void)(" $val ");\n") $st))
      ((c:local $i) (low:out (pyhost:low-store-slot $i $val $st) $st))
      ((c:tmp $i) (low:out (pyhost:low-store-slot $i $val $st) $st))
      ((c:cell $i) (low:out ("rt->store_cell(vm, &nf, " $i ", " $val ");\n") $st))
      ((c:dict-or-cell $i $n) (low:out ("rt->store_cell(vm, &nf, " $i ", " $val ");\n") $st))
      ((c:global $n) (low:out ((low:pre $n) "rt->store_global(vm, &nf, consts[" (low:const $n) "], " $val ");\n") $st))
      ((c:name $n)
        (let $ic (pyhost:low-ic $st)
          (low:out ((low:pre $n) "{ static MutAddCache _nac_" $ic " = {0}; NativeRet _sr = rt->store_name(vm, &nf, consts["
                    (low:const $n) "], " $val ", &_nac_" $ic "); if (!native_is_ok(_sr)) "
                    (pyhost:low-raise-fresh $h "_sr.outcome.term") "}\n")
                   (pyhost:low-next-ic $st))))
      ($other (low:out (low:nil) $st)))))
(= (pyhost:low-store-slot $i $val $st)
   (if (pyhost:low-fast $st)
       ("L[" $i "] = (" $val "); if (nf.locals_id) rt->store_vec_slot(vm, &nf, " $i ", L[" $i "]);\n")
       ("rt->store_vec_slot(vm, &nf, " $i ", " $val ");\n")))

; ---------------------------------------------------------------- operations
; the operators' codes in the runtime are the native interface's
; (NativeAbi.metta: abi:binary-code, abi:compare-code, abi:unary-code)
; the length of a list's (LCons x rest) chain when it has at most sixteen
; elements, else -1
(= (pyhost:low-count $xs $n)
   (case $xs
     (((LCons $x $rest) (if (== $n 16) -1 (pyhost:low-count $rest (+ $n 1))))
      ($other $n))))
(= (pyhost:low-at-least-one $n) (if (< $n 1) 1 $n))

; the code objects in an atom, in order, each as (low:nested CODE): the ones it
; holds itself, not those inside them
(= (pyhost:low-codes $a)
   (if (== (get-metatype $a) Expression)
       (if (pyhost:low-is-code $a) (low:nested $a) (pyhost:low-codes-in $a (low:nil)))
       (low:nil)))
(= (pyhost:low-is-code $a)
   (case $a (((c:code $nm $q $args $ns $cs $fs $fl $body $cf) true) ($other false))))
(= (pyhost:low-codes-in $xs $acc)
   (if (== (size-atom $xs) 0) $acc
     (let ($x $rest) (decons-atom $xs) (pyhost:low-codes-in $rest ($acc (pyhost:low-codes $x))))))

; the variable of temporary TID named PFX: _PFX_TID
(= (pyhost:low-var $pfx $tid) ("_" $pfx "_" $tid))

; an operation whose result goes to the target T: the result's C expression is
; _r_TID.nv after the error check
(= (pyhost:low-result $tid $t $h $st)
   (let (low:out $s $st1) (pyhost:low-store $t ("_r_" $tid ".nv") $h $st)
     (low:out ("if (!native_is_ok(_r_" $tid ")) " (pyhost:low-raise-fresh $h ("_r_" $tid ".outcome.term")) $s "}\n") $st1)))
; an operation without a result: the error check
(= (pyhost:low-checked $tid $h)
   ("if (!native_is_ok(_r_" $tid ")) " (pyhost:low-raise-fresh $h ("_r_" $tid ".outcome.term")) "}\n"))

; target = operation, TID its temporary number (the state's next one already)
(= (pyhost:low-op $t $op $tid $h $st)
   (case $op
     (((c:atom $e)
        (let (low:out $te $st1) (pyhost:low-eval $e (pyhost:low-var "v" $tid) $h $st)
          (let (low:out $ts $st2) (pyhost:low-store $t (pyhost:low-var "v" $tid) $h $st1)
            (low:out ("{ NativeWord _v_" $tid " = NW_NONE;\n" $te $ts "}\n") $st2))))
      ((c:binop $o $a $b) (pyhost:low-binop "native_binop_fast" $t $op $o $a $b $tid $h $st))
      ((c:inplace $o $a $b) (pyhost:low-binop "native_inplace_fast" $t $op $o $a $b $tid $h $st))
      ((c:compare $o $a $b)
        (let $code (abi:compare-code $o)
          (if (< $code 0) (pyhost:low-generic $t $op $tid $h $st)
            (pyhost:low-two "native_cmp_fast(vm, rt, " $code $t $a $b $tid $h $st))))
      ((c:unary $o $a)
        (let $code (abi:unary-code $o)
          (if (< $code 0) (pyhost:low-generic $t $op $tid $h $st)
            (let (low:out $ta $st1) (pyhost:low-eval $a (pyhost:low-var "a" $tid) $h $st)
              (let (low:out $tr $st2) (pyhost:low-result $tid $t $h $st1)
                (low:out ("{ NativeWord _a_" $tid " = NW_NONE;\n" $ta
                          "NativeRet _r_" $tid " = rt->unary(vm, " $code ", _a_" $tid "); " $tr) $st2))))))
      ((c:getattr $o $n)
        (let $ic (pyhost:low-ic $st)
          (let (low:out $to $st1) (pyhost:low-eval $o (pyhost:low-var "o" $tid) $h (pyhost:low-next-ic $st))
            (let (low:out $tr $st2) (pyhost:low-result $tid $t $h $st1)
              (low:out ((low:pre $n) "{ static NativeAttrIC _aic_" $ic " = {0}; NativeWord _o_" $tid " = NW_NONE;\n" $to
                        "NativeRet _r_" $tid " = rt->getattr(vm, _o_" $tid ", consts[" (low:const $n) "], &_aic_" $ic "); " $tr)
                       $st2)))))
      ((c:set-attr $o $n $v) (pyhost:low-set-attr $o $n $v $tid $h $st))
      ((c:del-attr $o $n) (pyhost:low-del-attr $o $n $tid $h $st))
      ((c:getitem $o $k)
        (let (low:out $to $st1) (pyhost:low-eval $o (pyhost:low-var "o" $tid) $h $st)
          (let (low:out $tk $st2) (pyhost:low-eval $k (pyhost:low-var "k" $tid) $h $st1)
            (let (low:out $tr $st3) (pyhost:low-result $tid $t $h $st2)
              (low:out ("{ NativeWord _o_" $tid " = NW_NONE, _k_" $tid " = NW_NONE;\n" $to $tk
                        "NativeRet _r_" $tid " = rt->getitem(vm, _o_" $tid ", _k_" $tid "); " $tr) $st3)))))
      ((c:set-item $o $k $v) (pyhost:low-set-item $o $k $v $tid $h $st))
      ((c:del-item $o $k) (pyhost:low-del-item $o $k $tid $h $st))
      ((c:iter $o) (pyhost:low-one (if (pyhost:low-iterated $t $st) "rt->for_iter(vm, _o_" "rt->iter(vm, _o_") $t $o $tid $h $st))
      ((c:next $o) (pyhost:low-one (if (pyhost:low-iterated $o $st) "rt->for_next(vm, _o_" "rt->next(vm, _o_") $t $o $tid $h $st))
      ((c:exhausted $o)
        (let (low:out $to $st1) (pyhost:low-eval $o (pyhost:low-var "o" $tid) $h $st)
          (let (low:out $ts $st2) (pyhost:low-store $t (pyhost:low-var "ex" $tid) $h $st1)
            (low:out ("{ NativeWord _o_" $tid " = NW_NONE;\n" $to "NativeWord _ex_" $tid " = nw_is_exhausted(_o_" $tid
                      ") ? NW_TRUE : NW_FALSE;\n" $ts "}\n") $st2))))
      ((c:dict (LNil))
        (let (low:out $ts $st1) (pyhost:low-store $t ("_r_" $tid ".nv") $h $st)
          (low:out ("{ NativeRet _r_" $tid " = rt->build_dict_empty(vm);\n" $ts "}\n") $st1)))
      ((c:list $xs) (pyhost:low-build "build_list" $t $op $xs $tid $h $st))
      ((c:tuple $xs) (pyhost:low-build "build_tuple" $t $op $xs $tid $h $st))
      ((c:list-append $l $x)
        (let (low:out $tl $st1) (pyhost:low-eval $l (pyhost:low-var "l" $tid) $h $st)
          (let (low:out $tx $st2) (pyhost:low-eval $x (pyhost:low-var "x" $tid) $h $st1)
            (let (low:out $ts $st3) (pyhost:low-store $t "NW_NONE" $h $st2)
              (low:out ("{ NativeWord _l_" $tid " = NW_NONE, _x_" $tid " = NW_NONE;\n" $tl $tx
                        "rt->list_append(vm, _l_" $tid ", _x_" $tid ");\n" $ts "}\n") $st3)))))
      ((c:call $f $args (LNil)) (pyhost:low-call $t $op $f $args $tid $h $st))
      ((c:call-method $o $n $args (LNil)) (pyhost:low-call-method $t $op $o $n $args $tid $h $st))
      ($other (pyhost:low-generic $t $op $tid $h $st)))))

; an operation the runtime evaluates as Machine.module would (py_eval_op)
(= (pyhost:low-generic $t $op $tid $h $st)
   (let (low:out $tr $st1) (pyhost:low-result $tid $t $h $st)
     (low:out ((low:pre $op) "{ NativeRet _r_" $tid " = rt->eval_core_op(vm, &nf, consts[" (low:const $op) "]); " $tr) $st1)))

(= (pyhost:low-binop $fn $t $op $o $a $b $tid $h $st)
   (let $code (abi:binary-code $o)
     (if (< $code 0) (pyhost:low-generic $t $op $tid $h $st)
       (pyhost:low-two ($fn "(vm, rt, ") $code $t $a $b $tid $h $st))))
; two operands, then CALL (its text up to the code) CODE, _a_TID, _b_TID
(= (pyhost:low-two $call $code $t $a $b $tid $h $st)
   (let (low:out $ta $st1) (pyhost:low-eval $a (pyhost:low-var "a" $tid) $h $st)
     (let (low:out $tb $st2) (pyhost:low-eval $b (pyhost:low-var "b" $tid) $h $st1)
       (let (low:out $tr $st3) (pyhost:low-result $tid $t $h $st2)
         (low:out ("{ NativeWord _a_" $tid " = NW_NONE, _b_" $tid " = NW_NONE;\n" $ta $tb
                   "NativeRet _r_" $tid " = " $call $code ", _a_" $tid ", _b_" $tid "); " $tr) $st3)))))
; one operand _o_TID, then CALL (its text up to the operand's name)
(= (pyhost:low-one $call $t $o $tid $h $st)
   (let (low:out $to $st1) (pyhost:low-eval $o (pyhost:low-var "o" $tid) $h $st)
     (let (low:out $tr $st2) (pyhost:low-result $tid $t $h $st1)
       (low:out ("{ NativeWord _o_" $tid " = NW_NONE;\n" $to "NativeRet _r_" $tid " = " $call $tid "); " $tr) $st2))))

; value before object (Python's order), the object, then the attribute stored
(= (pyhost:low-set-attr $o $n $v $tid $h $st)
   (let $ic (pyhost:low-ic $st)
     (let (low:out $tv $st1) (pyhost:low-eval $v (pyhost:low-var "sv" $tid) $h (pyhost:low-next-ic $st))
       (let (low:out $to $st2) (pyhost:low-eval $o (pyhost:low-var "so" $tid) $h $st1)
         (low:out ((low:pre $n) "{ static NativeAttrIC _aic_" $ic " = {0}; NativeWord _sv_" $tid " = NW_NONE, _so_" $tid " = NW_NONE;\n"
                   $tv $to "NativeRet _r_" $tid " = rt->setattr(vm, _so_" $tid ", consts[" (low:const $n) "], _sv_" $tid ", &_aic_" $ic "); "
                   (pyhost:low-checked $tid $h))
                  $st2)))))
(= (pyhost:low-del-attr $o $n $tid $h $st)
   (let (low:out $to $st1) (pyhost:low-eval $o (pyhost:low-var "o" $tid) $h $st)
     (low:out ((low:pre $n) "{ NativeWord _o_" $tid " = NW_NONE;\n" $to "NativeRet _r_" $tid " = rt->delattr(vm, _o_" $tid ", consts["
               (low:const $n) "]); " (pyhost:low-checked $tid $h))
              $st1)))
; value, then object, then key (Python's order)
(= (pyhost:low-set-item $o $k $v $tid $h $st)
   (let (low:out $tv $st1) (pyhost:low-eval $v (pyhost:low-var "sv" $tid) $h $st)
     (let (low:out $to $st2) (pyhost:low-eval $o (pyhost:low-var "so" $tid) $h $st1)
       (let (low:out $tk $st3) (pyhost:low-eval $k (pyhost:low-var "sk" $tid) $h $st2)
         (low:out ("{ NativeWord _sv_" $tid " = NW_NONE, _so_" $tid " = NW_NONE, _sk_" $tid " = NW_NONE;\n" $tv $to $tk
                   "NativeRet _r_" $tid " = rt->setitem(vm, _so_" $tid ", _sk_" $tid ", _sv_" $tid "); " (pyhost:low-checked $tid $h))
                  $st3)))))
(= (pyhost:low-del-item $o $k $tid $h $st)
   (let (low:out $to $st1) (pyhost:low-eval $o (pyhost:low-var "o" $tid) $h $st)
     (let (low:out $tk $st2) (pyhost:low-eval $k (pyhost:low-var "k" $tid) $h $st1)
       (low:out ("{ NativeWord _o_" $tid " = NW_NONE, _k_" $tid " = NW_NONE;\n" $to $tk
                 "NativeRet _r_" $tid " = rt->delitem(vm, _o_" $tid ", _k_" $tid "); " (pyhost:low-checked $tid $h))
                $st2))))

; a list or tuple of at most sixteen items built from their values
(= (pyhost:low-build $fn $t $op $xs $tid $h $st)
   (let $n (pyhost:low-count $xs 0)
     (if (< $n 0) (pyhost:low-generic $t $op $tid $h $st)
       (let (low:out $te $st1) (pyhost:low-eval-list $xs ("_els_" $tid) 0 $h $st (low:nil))
         (let (low:out $ts $st2) (pyhost:low-store $t ("_r_" $tid ".nv") $h $st1)
           (low:out ("{ NativeWord _els_" $tid "[" (pyhost:low-at-least-one $n) "];\n" $te
                     "NativeRet _r_" $tid " = rt->" $fn "(vm, _els_" $tid ", " $n ");\n" $ts "}\n") $st2))))))

; a call with positional arguments only (at most sixteen), through its inline cache
(= (pyhost:low-call $t $op $f $args $tid $h $st)
   (let $n (pyhost:low-count $args 0)
     (if (< $n 0) (pyhost:low-generic $t $op $tid $h $st)
       (let $ic (pyhost:low-ic $st)
         (let (low:out $tf $st1) (pyhost:low-eval $f (pyhost:low-var "fn" $tid) $h (pyhost:low-next-ic $st))
           (let (low:out $ta $st2) (pyhost:low-eval-list $args ("_ca_" $tid) 0 $h $st1 (low:nil))
             (let (low:out $tr $st3) (pyhost:low-result $tid $t $h $st2)
               (low:out ("{ static NativeCallIC _cic_" $ic " = {0}; NativeWord _fn_" $tid " = NW_NONE; NativeWord _ca_" $tid "["
                         (pyhost:low-at-least-one $n) "];\n" $tf $ta
                         "NativeRet _r_" $tid " = rt->call_pos(vm, &nf, _fn_" $tid ", _ca_" $tid ", " $n ", &_cic_" $ic "); " $tr)
                        $st3))))))))

; a method call: the method resolved before the arguments are evaluated (Python's order)
(= (pyhost:low-call-method $t $op $o $n $args $tid $h $st)
   (let $k (pyhost:low-count $args 0)
     (if (< $k 0) (pyhost:low-generic $t $op $tid $h $st)
       (let $ic (pyhost:low-ic $st)
         (let $st0 (pyhost:low-next-ic (pyhost:low-next-ic $st))
           (let (low:out $to $st1) (pyhost:low-eval $o (pyhost:low-var "mo" $tid) $h $st0)
             (let (low:out $ta $st2) (pyhost:low-eval-list $args ("_ca_" $tid) 0 $h $st1 (low:nil))
               (let (low:out $tr $st3) (pyhost:low-result $tid $t $h $st2)
                 (low:out ((low:pre $n) "{ static NativeAttrIC _mic_" $ic " = {0}; static NativeCallIC _mcic_" (+ $ic 1)
                           " = {0}; NativeWord _mo_" $tid " = NW_NONE; bool _mub_" $tid " = false; NativeWord _ca_" $tid "["
                           (pyhost:low-at-least-one $k) "];\n" $to
                           "NativeRet _mr_" $tid " = rt->resolve_method(vm, _mo_" $tid ", consts[" (low:const $n) "], &_mic_" $ic
                           ", &_mub_" $tid "); if (!native_is_ok(_mr_" $tid ")) "
                           (pyhost:low-raise-fresh $h ("_mr_" $tid ".outcome.term")) $ta
                           "NativeRet _r_" $tid " = rt->call_method(vm, &nf, _mr_" $tid ".nv, _mub_" $tid ", _mo_" $tid ", _ca_" $tid
                           ", " $k ", &_mcic_" (+ $ic 1) "); " $tr)
                          $st3)))))))))

; ---------------------------------------------------------------- statements
; target = operation (c:assign, c:do): the code objects it holds lowered after
; this one
(= (pyhost:low-assign $t $op $h $st)
   (let $tid (pyhost:low-tmp $st)
     (let (low:out $text $st1) (pyhost:low-op $t $op $tid $h (pyhost:low-next-tmp $st))
       (low:out ((pyhost:low-codes $op) $text) $st1))))
; an item or attribute stored or deleted as a statement (c:set-item and kin)
(= (pyhost:low-effect $op $h $st)
   (let $tid (pyhost:low-tmp $st)
     (let $st1 (pyhost:low-next-tmp $st)
       (case $op
         (((c:set-attr $o $n $v) (pyhost:low-set-attr $o $n $v $tid $h $st1))
          ((c:set-item $o $k $v) (pyhost:low-set-item $o $k $v $tid $h $st1))
          ((c:del-item $o $k) (pyhost:low-del-item $o $k $tid $h $st1))
          ((c:del-attr $o $n) (pyhost:low-del-attr $o $n $tid $h $st1))
          ($other (low:out (low:nil) $st1)))))))

(= (pyhost:low-delete $t $h $st)
   (let $tid (pyhost:low-tmp $st)
     (let $st1 (pyhost:low-next-tmp $st)
       (case $t
         (((c:local $i)
            (if (pyhost:low-fast $st1)
                (low:out ("{ if (L[" $i "] == NW_UNBOUND) { NativeRet _ur = rt->unbound_local(vm, code_atom, " $i "); "
                          (pyhost:low-raise-fresh $h "_ur.outcome.term")
                          "} L[" $i "] = NW_UNBOUND; if (nf.locals_id) rt->store_vec_slot(vm, &nf, " $i ", NW_UNBOUND); }\n")
                         $st1)
                (low:out (pyhost:low-del-target $tid "0, " $i ", NULL" $h) $st1)))
          ((c:cell $i) (low:out (pyhost:low-del-target $tid "1, " $i ", NULL" $h) $st1))
          ((c:global $n) (low:out ((low:pre $n) (pyhost:low-del-target $tid "2, 0, consts[" (low:const $n) "]" $h)) $st1))
          ((c:name $n) (low:out ((low:pre $n) (pyhost:low-del-target $tid "3, 0, consts[" (low:const $n) "]" $h)) $st1))
          ($other (low:out (low:nil) $st1)))))))
(= (pyhost:low-del-target $tid $kind $slot $name $h)
   ("{ NativeRet _dr_" $tid " = rt->del_target(vm, &nf, " $kind $slot $name "); if (!native_is_ok(_dr_" $tid ")) "
    (pyhost:low-raise-fresh $h ("_dr_" $tid ".outcome.term")) "}\n"))

(= (pyhost:low-if-head $a $h $st)
   (let $tid (pyhost:low-tmp $st)
     (let (low:out $ta $st1) (pyhost:low-eval $a (pyhost:low-var "cv" $tid) $h (pyhost:low-next-tmp $st))
       (low:out ("{ NativeWord _cv_" $tid " = NW_NONE; Atom *_ce_" $tid " = NULL;\n" $ta
                 "int _ct_" $tid " = native_truth_fast(vm, rt, _cv_" $tid ", &_ce_" $tid "); if (_ct_" $tid " < 0) "
                 (pyhost:low-raise-fresh $h ("_ce_" $tid)) "if (_ct_" $tid ") {\n")
                $st1))))

(= (pyhost:low-if-else) "} else {\n")
(= (pyhost:low-if-end) "} }\n")

; where the statements after it stand
(= (pyhost:low-span $sp) ("nf.cur_span = " (low:span $sp) ";\n"))

(= (pyhost:low-break $l $h) (pyhost:low-jump $l $h false))
(= (pyhost:low-continue $l $h) (pyhost:low-jump $l $h true))

; a label's number, and the state after it: (low:out-id TEXT ID STATE)
(= (pyhost:low-block-begin $st) (low:out-id "{\n" (pyhost:low-lbl $st) (pyhost:low-next-lbl $st)))
(= (pyhost:low-loop-begin $st)
   (low:out-id "while (1) {\n  if ((++gc_tick & 4095u) == 0u) rt->gc_safepoint(vm);\n" (pyhost:low-lbl $st) (pyhost:low-next-lbl $st)))
(= (pyhost:low-block-end $id) ("} lbl_brk_" $id ": ;\n"))
(= (pyhost:low-loop-end $id) ("lp_cont_" $id ": ; } lbl_brk_" $id ": ;\n"))

(= (pyhost:low-return $a $h $st)
   (let $tid (pyhost:low-tmp $st)
     (let (low:out $ta $st1) (pyhost:low-eval $a (pyhost:low-var "ret" $tid) $h (pyhost:low-next-tmp $st))
       (low:out ("{ NativeWord _ret_" $tid " = NW_NONE;\n" $ta (pyhost:low-return-val $h ("_ret_" $tid)) "}\n") $st1))))

(= (pyhost:low-throw $t $a $h $st)
   (let $tid (pyhost:low-tmp $st)
     (low:out ((low:pre $t) (low:pre $a) "{ NativeRet _tr_" $tid " = rt->check_exc(vm, &nf, consts[" (low:const $t) "], consts["
               (low:const $a) "]); " (pyhost:low-thrown $tid $h))
              (pyhost:low-next-tmp $st))))
(= (pyhost:low-throw-from $t $a $tc $ca $h $st)
   (let $tid (pyhost:low-tmp $st)
     (low:out ((low:pre $t) (low:pre $a) (low:pre $tc) (low:pre $ca)
               "{ NativeRet _tr_" $tid " = rt->with_cause(vm, &nf, consts[" (low:const $t) "], consts[" (low:const $a)
               "], consts[" (low:const $tc) "], consts[" (low:const $ca) "]); " (pyhost:low-thrown $tid $h))
              (pyhost:low-next-tmp $st))))
(= (pyhost:low-thrown $tid $h)
   ("Atom *_te_" $tid " = native_is_ok(_tr_" $tid ") ? rt->nv_to_atom(vm, _tr_" $tid ".nv) : _tr_" $tid ".outcome.term; "
    (pyhost:low-raise-fresh $h ("_te_" $tid)) "}\n"))
(= (pyhost:low-rethrow $h $st)
   (let $tid (pyhost:low-tmp $st)
     (low:out ("{ NativeRet _rr_" $tid " = rt->handled_now(vm); if (native_is_ok(_rr_" $tid ")) { Atom *_re_" $tid
               " = rt->nv_to_atom(vm, _rr_" $tid ".nv); " (pyhost:low-raise-prop $h ("_re_" $tid)) "} else "
               (pyhost:low-raise-fresh $h ("_rr_" $tid ".outcome.term")) "}\n")
              (pyhost:low-next-tmp $st))))
(= (pyhost:low-reraise $a $h $st)
   (let $tid (pyhost:low-tmp $st)
     (let (low:out $ta $st1) (pyhost:low-eval $a (pyhost:low-var "rv" $tid) $h (pyhost:low-next-tmp $st))
       (low:out ("{ NativeWord _rv_" $tid " = NW_NONE;\n" $ta "Atom *_re_" $tid " = rt->nv_to_atom(vm, _rv_" $tid "); "
                 (pyhost:low-raise-prop $h ("_re_" $tid)) "}\n")
                $st1))))

; try / except: the handler's exception kept in the temporary SLOT
(= (pyhost:low-try-catch $id $slot $st)
   ("goto eh_try_done_" $id ";\neh_catch_" $id ":\n{ Atom *_ce_" $id " = eh_exc; rt->handle_push(vm, _ce_" $id ");\n"
    (if (pyhost:low-fast $st)
        ("  L[" $slot "] = nw_from_atom_ptr(_ce_" $id "); if (nf.locals_id) rt->store_vec_slot(vm, &nf, " $slot ", L[" $slot "]);\n")
        ("  rt->store_vec_slot(vm, &nf, " $slot ", nw_from_atom_ptr(_ce_" $id "));\n"))))
(= (pyhost:low-try-end $id $h)
   ("  pend_k = NATIVE_PEND_NONE;\neh_uh_" $id ":\n  { int _uk_" $id " = pend_k; NativeWord _uv_" $id " = pend_v; int _ul_" $id
    " = pend_l; pend_k = NATIVE_PEND_NONE;\n    rt->handle_pop(vm);\n"
    (pyhost:low-redispatch $h ("_uk_" $id) ("_uv_" $id) ("_ul_" $id)) "  }\n}\neh_try_done_" $id ": ; }\n"))

; try / finally
(= (pyhost:low-fin-body $id)
   ("  pend_k = NATIVE_PEND_NONE;\neh_fin_" $id ":\n{ int _fk_" $id " = pend_k; NativeWord _fv_" $id " = pend_v; int _fl_" $id
    " = pend_l; pend_k = NATIVE_PEND_NONE;\n  if (_fk_" $id " == NATIVE_PEND_RAISE) rt->handle_push(vm, nw_atom_ptr(_fv_" $id "));\n"))
(= (pyhost:low-fin-end $id $h)
   ("  if (_fk_" $id " == NATIVE_PEND_RAISE) rt->handle_pop(vm);\n"
    (pyhost:low-redispatch $h ("_fk_" $id) ("_fv_" $id) ("_fl_" $id))
    "  goto eh_fin_done_" $id ";\neh_fr_" $id ":\n  { int _ak_" $id " = pend_k; NativeWord _av_" $id " = pend_v; int _al_" $id
    " = pend_l; pend_k = NATIVE_PEND_NONE;\n    if (_fk_" $id " == NATIVE_PEND_RAISE) rt->handle_pop(vm);\n"
    (pyhost:low-redispatch $h ("_ak_" $id) ("_av_" $id) ("_al_" $id)) "  }\n}\neh_fin_done_" $id ": ; }\n"))

; with: the manager M evaluated, entered by its site's cache (with_enter: the
; plan made for its class, or the host's), its __enter__ value stored in the
; target TV; left as it was entered (with_leave)
(= (pyhost:low-with-begin $m $tv $h $st)
   (let $id (pyhost:low-lbl $st)
    (let $ic (pyhost:low-ic $st)
     (let (low:out $tm $st1) (pyhost:low-eval $m ("_wm_" $id) $h (pyhost:low-next-ic (pyhost:low-next-lbl $st)))
       (let (low:out $ts $st2) (pyhost:low-store $tv ("_wr_" $id ".nv") $h $st1)
         (low:out-id ("{ static NativeAttrIC _wic_" $ic " = {0}; int32_t _wsp_" $id " = nf.cur_span; NativeWord _wm_" $id
                      " = NW_NONE; Atom *_wex_" $id " = NULL; void *_wpl_" $id " = NULL;\n" $tm
                      "  NativeRet _wr_" $id " = rt->with_enter(vm, &nf, _wm_" $id ", &_wic_" $ic ", &_wex_" $id ", &_wpl_" $id
                      ");\n  if (!native_is_ok(_wr_" $id ")) " (pyhost:low-raise-fresh $h ("_wr_" $id ".outcome.term")) $ts)
                     $id $st2))))))
(= (pyhost:low-with-end $id $h)
   ("  pend_k = NATIVE_PEND_NONE;\neh_with_" $id ":\n  { int _wk_" $id " = pend_k; NativeWord _wv_" $id " = pend_v; int _wl_" $id
    " = pend_l; pend_k = NATIVE_PEND_NONE;\n    nf.cur_span = _wsp_" $id ";\n    bool _wsup_" $id " = false;\n    Atom *_wexc_" $id
    " = (_wk_" $id " == NATIVE_PEND_RAISE) ? nw_atom_ptr(_wv_" $id ") : NULL;\n    NativeRet _wxr_" $id " = rt->with_leave(vm, &nf, _wm_" $id
    ", _wex_" $id ", _wpl_" $id ", _wexc_" $id ", &_wsup_" $id ");\n    if (!native_is_ok(_wxr_" $id ")) "
    (pyhost:low-raise-fresh $h ("_wxr_" $id ".outcome.term"))
    "    if (!(_wk_" $id " == NATIVE_PEND_RAISE && _wsup_" $id ")) {\n" (pyhost:low-redispatch $h ("_wk_" $id) ("_wv_" $id) ("_wl_" $id))
    "    }\n  }\n}\n"))

; ---------------------------------------------------------------- functions and the module
(= (pyhost:low-fn-params)
   "(NativeVM *vm, const NativeRuntime *rt, Atom *const *consts, Atom *const *spans, Atom *g, Atom *ns, Atom *code_atom, int npos, const NativeWord *pos_args, Atom *const *frees, uint64_t existing_locals_id)")

; a function's head, given its code object and its analysis (core-info KIND
; CELLS EH LOOP YIELD FAST); its number the state's next: (low:out-id TEXT FID STATE)
(= (pyhost:low-fn-begin $code $info $st)
   (let (c:code $nm $q (c:args $npo $np $nk $star $dstar $names) $nslots $cs $fs $fl $body $cf) $code
     (let (core-info $kind $hc $eh $lp $yld $fc) $info
       (let (low:st $t $ic $l $fid $old $olditers) $st
         (let $call (== $fc (yes))
           (let $fast (if $call (<= $nslots 256) false)
             (low:out-id
               ((low:pre $code) (low:fn $fid $code $call (== $kind (k-mod)))
                (low:decl ("static NativeRet py_fn_" $fid (pyhost:low-fn-params) ";\n"))
                "static NativeRet py_fn_" $fid (pyhost:low-fn-params) " {\n"
                "  NATIVE_FN_BEGIN\n"
                (if $fast (pyhost:low-fast-frame $nslots (pyhost:low-cells-made $cs $fs "L[" "]" "L[" "] = "))
                    (pyhost:low-vec-frame $nslots (+ (+ $npo $np) (if (== $star (py:True)) 1 0))
                      (if $call (pyhost:low-cells-made $cs $fs "rt->load_vec_tmp(vm, &nf, " ").nv" "rt->store_vec_slot(vm, &nf, " ", ")
                                (low:nil))))
                "  rt->frame_push(vm, &nf);\n")
               $fid (low:st $t $ic $l (+ $fid 1) $fast (pyhost:private-iters $body)))))))))
(= (pyhost:low-fast-frame $n $cells)
   ("  NativeWord L[" (pyhost:low-at-least-one $n) "];\n"
    (if (< 0 $n)
        ("  if (existing_locals_id != 0u) {\n    for (int _i = 0; _i < " $n "; _i++) L[_i] = NW_UNBOUND;\n  } else {\n"
         "    for (int _i = 0; _i < npos && _i < " $n "; _i++) L[_i] = pos_args[_i];\n    for (int _i = npos; _i < " $n
         "; _i++) L[_i] = NW_UNBOUND;\n" $cells "  }\n")
        (low:nil))
    "  NativeFrame nf = { NULL, code_atom, g, ns, L, " $n "u, existing_locals_id, spans, -1, 0u };\n"
    "  if (existing_locals_id != 0u) rt->frame_sync_from_vec(vm, &nf);\n"))
; a frame whose locals are the heap's vector: the caller's (the host bound the
; arguments), or a new one given the positional arguments of a direct call (a
; code of NPARAMS positional parameters and its *args slot; a module's has
; none), then its CELLS
; made (pyhost:low-cells-made)
(= (pyhost:low-vec-frame $n $nparams $cells)
   ("  NativeFrame nf = { NULL, code_atom, g, ns, NULL, " $n "u, existing_locals_id, spans, -1, 0u };\n"
    (if (if (< 0 $nparams) true (!= $cells (low:nil)))
        ("  if (nf.locals_id == 0u) {\n    nf.locals_id = rt->frame_materialize(vm, &nf);\n"
         (if (< 0 $nparams)
             ("    for (int _i = 0; _i < npos && _i < " $nparams "; _i++) rt->store_vec_slot(vm, &nf, _i, pos_args[_i]);\n")
             (low:nil))
         $cells "  }\n")
        "  if (nf.locals_id == 0u) nf.locals_id = rt->frame_materialize(vm, &nf);\n")))
; a direct call's cells (CPython's MAKE_CELL and COPY_FREE_VARS): each slot of
; CELLS (the captured locals) given a new cell of its value (read as GET-PRE
; SLOT GET-POST), each slot of FREES the closure's cell in that order (written
; as PUT-PRE SLOT PUT-POST VALUE)
(= (pyhost:low-cells-made $cells $frees $gpre $gpost $ppre $ppost)
   (if (if (== $cells (LNil)) (== $frees (LNil)) false) (low:nil)
     ((pyhost:low-make-cells $cells $gpre $gpost $ppre $ppost) (pyhost:low-copy-frees $frees 0 $ppre $ppost))))
(= (pyhost:low-make-cells $cells $gpre $gpost $ppre $ppost)
   (case $cells
     (((LCons $i $rest)
       (("    " $ppre $i $ppost "rt->make_cell(vm, " $gpre $i $gpost ")" (pyhost:low-close $ppre) ";\n")
        (pyhost:low-make-cells $rest $gpre $gpost $ppre $ppost)))
      ($other (low:nil)))))
(= (pyhost:low-copy-frees $frees $k $ppre $ppost)
   (case $frees
     (((LCons $i $rest)
       (("    " $ppre $i $ppost "nw_from_atom_ptr(frees[" $k "])" (pyhost:low-close $ppre) ";\n")
        (pyhost:low-copy-frees $rest (+ $k 1) $ppre $ppost)))
      ($other (low:nil)))))
; the call's closing parenthesis when a value is put by a call, none when by an assignment
(= (pyhost:low-close $ppre) (if (== $ppre "L[") "" ")"))
(= (pyhost:low-fn-end)
   ("  rt->frame_pop(vm, &nf);\n  return native_ok(NW_NONE);\nfn_raise:\n  eh_exc = rt->traceback_leave(vm, &nf, eh_exc);\n"
    "  rt->frame_pop(vm, &nf);\n  return native_err(eh_exc);\n}\n\n"))

; the module's text before its functions, and after them: the functions
; registered (FNS: its (low:fn FID CODE FAST MODULE) in order) and the entry
(= (pyhost:low-begin)
   "/* Generated by Python Lower.module (rulec) over CeTTa NativeValueWord (Cesta) */\n#include \"native/python/generated/py_native_abi_v1.h\"\n\n")
(= (pyhost:low-finish $fns)
   ("void native_module_bind(NativeVM *vm, const NativeRuntime *rt, Atom *const *consts, Atom *const *spans) {\n"
    "  (void)vm; (void)rt; (void)consts; (void)spans;\n" (pyhost:low-register $fns (low:nil)) "}\n\n"
    "NativeRet native_module_entry(NativeVM *vm, const NativeRuntime *rt, Atom *const *consts, Atom *const *spans, "
    "Atom *g, Atom *ns, Atom *code_atom, uint64_t locals_id) {\n"
    (if (pyhost:low-module-first $fns)
        "  return py_fn_0(vm, rt, consts, spans, g, ns, code_atom, 0, NULL, NULL, locals_id);\n"
        ("  (void)vm; (void)rt; (void)consts; (void)spans; (void)g; (void)ns; (void)code_atom; (void)locals_id;\n"
         "  return native_ok(NW_NONE);\n"))
    "}\n"))
; whether the first function lowered is the module's body
(= (pyhost:low-module-first $fns)
   (case $fns (((LCons (low:fn $fid $code $fast $mod) $rest) $mod) ($other false))))
(= (pyhost:low-register $fns $acc)
   (case $fns
     (((LNil) $acc)
      ((LCons (low:fn $fid $code $fast $mod) $rest)
        (pyhost:low-register $rest
          ($acc "  rt->register_fn(vm, consts[" (low:const $code) "], py_fn_" $fid ", consts, spans, " (if $fast 1 0) ");\n"))))))
