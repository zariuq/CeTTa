; Regression suite for PeTTa equation activation reading through the
; firing's activation frame (Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame).
; Every case carries an open caller argument (and uses tag-based dynamic head
; lookup where needed to avoid higher-order specialization) so each relation
; genuinely enters petta_machine_dispatch_activation_solve.

; (a) Freshness and intra-body sharing across two activations of a relation
; containing get-metatype.
(= (mk-shared $tag $k)
   (let $_ (get-metatype $loc)
     (Pair $tag $k $loc $loc)))
!(let* (((Pair one $k1 $a1 $a2) (mk-shared one $o1))
        ((Pair two $k2 $b1 $b2) (mk-shared two $o2))
        ($m-before (get-metatype $b1))
        ($a1 101)
        ($m-other (get-metatype $b1)))
   (CaseA $a2 $m-before $m-other))

; (b) Backtracking rollback across alternatives, including a failing branch
; that binds $loc before backtracking to a surviving branch.
(= (pick-branch $k $open)
   (let $_ (get-metatype $loc)
     (superpose ((let $loc A (Item $k $loc))
                 (let $loc B (Item $k $loc))))))
!(CaseB1 (collapse (pick-branch 1 $o)))

(= (rollback-check $k $open)
   (let $_ (get-metatype $loc)
     (superpose ((let* (($loc bound-and-fail) (1 2)) never)
                 (let $mt (get-metatype $loc) (Surv $k $mt))))))
!(CaseB2 (collapse (rollback-check 1 $o)))

; E1. A local escapes through a data write from two activations: two calls
; store two distinct unbound variables, and matching them back confirms both
; are unbound and distinct.
!(bind! &kb1 (new-space))
(= (stash $n $k) (let $_ (add-atom &kb1 (Held $n $loc)) (Res $k $loc)))
!(let* (((Res $k1 $r1) (stash 1 $o1))
        ((Res $k2 $r2) (stash 2 $o2))
        ($mr1 (get-metatype $r1))
        ($mr2 (get-metatype $r2))
        ($r1 111)
        ($mr2-after (get-metatype $r2))
        ($v1 (match &kb1 (Held 1 $x) $x))
        ($v2 (match &kb1 (Held 2 $y) $y))
        ($mv1 (get-metatype $v1))
        ($mv2 (get-metatype $v2))
        ($v1 222)
        ($mv2-after (get-metatype $v2)))
   (CaseE1 $mr1 $mr2 $mr2-after $mv1 $mv2 $mv2-after))

; E2. A local bound after it was written to a data space keeps its own unbound
; variable in the stored copy.
!(bind! &kb2 (new-space))
(= (write-then-bind $k)
   (let* (($_ (add-atom &kb2 (Box $loc)))
          ($loc 7))
     (Res $k $loc)))
!(let (Res $k $r) (write-then-bind $o)
   (match &kb2 (Box $v) (CaseE2 $r (get-metatype $v))))

; E3. get-metatype before and after binding a local, plus head-bound caller
; values of every metatype.
(= (mt-local $k)
   (let* (($r1 (get-metatype $loc))
          ($loc 3)
          ($r2 (get-metatype $loc)))
     (Pair $r1 $r2)))
(= (mt-arg $x $k) (get-metatype $x))
!(CaseE3 (mt-local $o0) (mt-arg $caller-v $o1) (mt-arg 42 $o2) (mt-arg foo $o3) (mt-arg (A 1) $o4))

; E4 + (d). Dynamic call installs a program equation mid-activation: live
; reading (L-revision) must fire at root DATA and every planned fast path.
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

; E5. Reentrant dynamic recursion through the same relation while its frame is
; live, each level owning its own local variable and the leaf sharing one.
(FnTag rec-fn rec)
(= (rec $tag $n $k)
   (if (== $n 0)
       (Leaf $loc $loc)
       (let $f (match &self (FnTag $tag $fn) $fn)
         (Node ($f $tag (- $n 1) $k) $loc))))
!(let* (((Node (Node (Node (Leaf $l0a $l0b) $l1) $l2) $l3) (rec rec-fn 3 $o))
        ($m0 (get-metatype $l0a))
        ($l0a 10)
        ($m1 (get-metatype $l1))
        ($l1 20)
        ($m2 (get-metatype $l2))
        ($l2 30)
        ($m3 (get-metatype $l3))
        ($l3 40))
   (CaseE5 $m0 $l0b $m1 $m2 $m3 $l1 $l2 $l3))

; E6. Dynamic println! of (P $loc $loc) across two activations: same local
; within each call, distinct across calls.
(FnTag pr-fn println!)
(= (show-pair $tag $k)
   (let* (($p (match &self (FnTag $tag $fn) $fn))
          ($_ ($p (P $loc $loc))))
     (Res $k $loc)))
!(let* (((Res $k1 $u1) (show-pair pr-fn $o1))
        ((Res $k2 $u2) (show-pair pr-fn $o2))
        ($mu1 (get-metatype $u1))
        ($u1 55)
        ($mu2 (get-metatype $u2)))
   (CaseE6 $mu1 $mu2))

; GUARDED_DYNAMIC entry kind (ii): case default arm after dynamic program edit
; during key evaluation (both direct call and call-free DATA wrapper, with a
; fresh activation local surviving into the default arm).
(FnTag inst-cdef install-cdef)
(= (install-cdef) (let $_ (add-atom &self (= (late-cdef 1) 77)) (empty)))
(= (dyn-case-def $tag $k)
   (let $f (match &self (FnTag $tag $fn) $fn)
     (case ($f)
       (((Never $x) $x)
        (Empty (Pair $loc (Box (late-cdef 1))))))))
!(let (Pair $v $b) (dyn-case-def inst-cdef $o)
   (CaseGDCaseDef (get-metatype $v) $b))

; GUARDED_DYNAMIC entry kind (iii): nested consumer activations where an inner
; GUARDED_DYNAMIC activation edits &self and the outer GUARDED_DYNAMIC consumer
; reaches planned DATA both after a let-consumer and after a collapse-consumer.
(FnTag inst-nest1 install-nest1)
(= (install-nest1) (add-atom &self (= (late-nest1 1) 66)))
(= (inner-dyn1 $tag $k)
   (let* (($f (match &self (FnTag $tag $fn) $fn))
          ($_ ($f)))
     (Inner $k (late-nest1 1))))
(= (outer-let-dyn $tag $k)
   (let (Inner $r $v) (inner-dyn1 $tag $k)
     (Outer $v (Box (late-nest1 1)))))
!(CaseGDNestedLet (outer-let-dyn inst-nest1 $o))

(FnTag inst-nest2 install-nest2)
(= (install-nest2) (add-atom &self (= (late-nest2 1) 67)))
(= (inner-dyn2 $tag $k)
   (let* (($f (match &self (FnTag $tag $fn) $fn))
          ($_ ($f)))
     (superpose ((late-nest2 1) (Box (late-nest2 1))))))
(= (outer-collapse-dyn $tag $k)
   (let $xs (collapse (inner-dyn2 $tag $k))
     (OuterCol $xs (Box (late-nest2 1)))))
!(CaseGDNestedCollapse (outer-collapse-dyn inst-nest2 $o))

; Obligation 2 (ii-eff): static program edit inside case key reaching Empty
; default arm (admitted without a static effect gate).
(= (eff-case-def $k)
   (case (let $_ (add-atom &self (= (late-cdef2 1) 78)) (empty))
     (((Never $x) $x)
      (Empty (Pair $loc (Box (late-cdef2 1)))))))
!(let (Pair $v $b) (eff-case-def $o)
   (CaseOb2CaseDefEff (get-metatype $v) $b))

; Obligation 2 (iii-eff): nested consumer whose inner activation statically
; edits &self.
(= (inner-eff1 $k)
   (let $_ (add-atom &self (= (late-nest3 1) 68))
     (Inner $k (late-nest3 1))))
(= (outer-let-eff $k)
   (let (Inner $r $v) (inner-eff1 $k)
     (Outer $v (Box (late-nest3 1)))))
!(CaseOb2NestedEff (outer-let-eff $o))

; Obligation 2 (iv): inner boundary after static add-atom and remove-atom,
; plus already-entered choice keeping entry-selected candidates while a fresh
; entry observes the removal.
(= (vanish-fn 1) 10)
(= (inner-eff $k)
   (let* (($_1 (add-atom &self (= (late-inner 1) 91)))
          ($_2 (remove-atom &self (= (vanish-fn 1) 10))))
     (InnerEff (late-inner 1) (Box (late-inner 1))
               (if (== 1 1) (late-inner 1) 0)
               (Pair (+ 1 2) (late-inner 1))
               (vanish-fn 1))))
!(CaseOb2InnerEff (inner-eff $o))

(= (keep-choice $x)
   (let $_ (remove-atom &self (= (keep-choice $y) Second)) First))
(= (keep-choice $y) Second)
!(let* (($r1 (collapse (keep-choice $o1)))
        ($r2 (collapse (keep-choice $o2))))
   (CaseOb2KeepChoice $r1 $r2))

; Obligation 3: distinct frame identities across 24 firings escaping into a
; space and into answers (with state mutation; checked under
; CETTA_PETTA_COLLECT_STRESS=1).
!(bind! &esc-sp (new-space))
!(bind! &esc-cnt (new-state 0))
(= (esc-space-step $n $k)
   (let* (($_1 (change-state! &esc-cnt (+ (get-state &esc-cnt) 1)))
          ($_2 (add-atom &esc-sp (Esc $n $loc $loc))))
     $n))
(= (esc-space-loop $n $k)
   (if (== $n 0)
       Done
       (let $_ (esc-space-step $n $k)
         (esc-space-loop (- $n 1) $k))))
!(let* (($_ (esc-space-loop 24 $o))
        ((Esc 1 $a1 $b1) (match &esc-sp (Esc 1 $x1 $y1) (Esc 1 $x1 $y1)))
        ((Esc 12 $a12 $b12) (match &esc-sp (Esc 12 $x12 $y12) (Esc 12 $x12 $y12)))
        ((Esc 24 $a24 $b24) (match &esc-sp (Esc 24 $x24 $y24) (Esc 24 $x24 $y24)))
        ($m1 (get-metatype $a1))
        ($m12 (get-metatype $a12))
        ($m24 (get-metatype $a24))
        ($a1 1001)
        ($m12-after1 (get-metatype $a12))
        ($m24-after1 (get-metatype $a24))
        ($a12 1012)
        ($m24-after12 (get-metatype $a24)))
   (CaseOb3Space (get-state &esc-cnt) $m1 $m12 $m24 $b1 $m12-after1 $m24-after1 $b12 $m24-after12))

!(bind! &ans-cnt (new-state 0))
(= (esc-ans-loop $n $k)
   (let $_ (change-state! &ans-cnt (+ (get-state &ans-cnt) 1))
     (if (== $n 0)
         Nil
         (Cons (Ans $n $loc $loc) (esc-ans-loop (- $n 1) $k)))))
(= (nth-ans $i (Cons $h $t))
   (if (== $i 0) $h (nth-ans (- $i 1) $t)))
!(let* (($xs (esc-ans-loop 24 $o))
        ((Ans 24 $p24 $q24) (nth-ans 0 $xs))
        ((Ans 12 $p12 $q12) (nth-ans 12 $xs))
        ((Ans 1 $p1 $q1) (nth-ans 23 $xs))
        ($mp24 (get-metatype $p24))
        ($mp12 (get-metatype $p12))
        ($mp1 (get-metatype $p1))
        ($p24 2024)
        ($mp12-after24 (get-metatype $p12))
        ($mp1-after24 (get-metatype $p1))
        ($p12 2012)
        ($mp1-after12 (get-metatype $p1)))
   (CaseOb3Ans (get-state &ans-cnt) $mp24 $mp12 $mp1 $q24 $mp12-after24 $mp1-after24 $q12 $mp1-after12))

; Reading under an activation must use this call's own values. Both
; alternatives of a selected open call run with the captured arguments.
(= (observed $v $tag)
   (if (== (get-metatype $v) Expression)
       (if (== (size-atom $v) 2)
           (superpose ((Hit $tag (car-atom $v)) (Hit $tag (car-atom $v))))
           (Wide $tag))
       (Leaf $tag (== (get-metatype $v) Variable))))
!(collapse (observed (Pair $open) token))
!(observed (Pair a b) token)
!(observed $free open)
!(observed a closed)
(= (read-twice $a $b) (== (size-atom $a) (size-atom $b)))
!(read-twice (A $u) (B $v))
!(read-twice (A $u) (B $v 0))

; A producer can fail, retry or write. Reusing the destination of a let
; must leave no alias from a failed sibling or extra call to the producer.
!(bind! &read-hits (new-state 0))
(= (read-choice $n)
   (let $_ (change-state! &read-hits (+ 1 (get-state &read-hits)))
      (superpose ((Pair $n 0) (Pair $n 1)))))
(= (read-bind $n)
   (let $item (read-choice $n)
     (let (Pair $n 1) $item (accepted $n))))
!(collapse (read-bind sample))
!(get-state &read-hits)
(= (read-alias $x $y) (let $x $y (let $y 4 (joined $x $y))))
!(read-alias $open-a $open-b)
!(collapse (read-alias 3 $open))
(= (read-computed $k) (if (== (size-atom (read-choice $k)) 3) ok bad))
!(collapse (read-computed 1))
!(get-state &read-hits)

; A specialized call can pass a still-bound list variable to a cons
; pattern. The head sees the list, including its open elements.
(= (frame-row) (box $v $v))
(= (frame-tag $x) (tagged $x))
(= (frame-head $f (cons $x $xs)) ($f $x))
(= (frame-through-cons)
   (let $rows (collapse (frame-row))
      (frame-head frame-tag $rows)))
!(collapse (let (tagged (box $u $v)) (frame-through-cons)
   (let $u left (Pair $u $v))))
!(collapse (let $rows (collapse (empty)) (frame-head frame-tag $rows)))
!(collapse (let $rows (collapse (frame-row))
   (let (tagged (box a b)) (frame-head frame-tag $rows) impossible)))
