; Pure-MeTTa structural definition matcher up to renaming of sorts,
; constructors, judgments (including exact input/output modes), binder names,
; and inference variables. Compares `.module` definitions directly via
; `gslt:read-theory-in`, never guessing from compiled code shape.
;
; Soundness invariants:
;   - Lexical variables (inference context + local `collect` binders) ALWAYS
;     shadow nullary constructors of the same spelling (`is-nullary-ref?`).
;   - Equations (`dequation`) and rewrites (`drewrite`) touching any sort or
;     constructor of the matched slice disqualify admission unless matched
;     isomorphically by the basis module itself.
;   - Supports both order-independent bag matching (`match-slice*`) and exact
;     clause-order finite-prefix matching (`match-slice*-ordered`) so order-
;     sensitive contexts (`once`, ordered choice) never license a clause swap.
; Every function is single-equation deterministic (safe in both PeTTa and HE).
!(import! &self (library tcalc_gslt_read))

; ---- LCons list helpers -----------------------------------------------------

(= (basis:len $xs)
   (case $xs
     ((LNil 0)
      ((LCons $_ $t) (+ 1 (basis:len $t))))))

(= (basis:mem $x $xs)
   (case $xs
     ((LNil False)
      ((LCons $h $t) (if (== $x $h) True (basis:mem $x $t))))))

(= (basis:append $xs $ys)
   (case $xs
     ((LNil $ys)
      ((LCons $h $t) (LCons $h (basis:append $t $ys))))))

(= (basis:drop-at $i $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $h $t) (if (== $i 0) $t (LCons $h (basis:drop-at (- $i 1) $t)))))))

(= (basis:dedup $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $h $t)
        (let $rest (basis:dedup $t)
          (if (basis:mem $h $rest) $rest (LCons $h $rest)))))))

(= (basis:intersects? $xs $ys)
   (case $xs
     ((LNil False)
      ((LCons $h $t) (if (basis:mem $h $ys) True (basis:intersects? $t $ys))))))

; ---- Bijective association-list map (enforces 1-to-1 renaming!) -------------

(= (basis:map-fwd $k $map)
   (case $map
     ((LNil None)
      ((LCons (Pair $a $b) $rest) (if (== $k $a) (Some $b) (basis:map-fwd $k $rest))))))

(= (basis:map-rev $v $map)
   (case $map
     ((LNil None)
      ((LCons (Pair $a $b) $rest) (if (== $v $b) (Some $a) (basis:map-rev $v $rest))))))

(= (basis:map-vals $map)
   (case $map
     ((LNil LNil)
      ((LCons (Pair $_a $b) $rest) (LCons $b (basis:map-vals $rest))))))

; Returns (Some $map2) iff $k -> $v is consistent with a 1-to-1 bijection.
(= (basis:bind-bij $k $v $map)
   (case (basis:map-fwd $k $map)
     (((Some $v0) (if (== $v0 $v) (Some $map) None))
      (None
        (case (basis:map-rev $v $map)
          (((Some $_k0) None)
           (None (Some (LCons (Pair $k $v) $map)))))))))

; Remove any prior binding for $k (on left) or $v (on right) when entering a
; shadowing local binder (e.g. `collect`'s element variable).
(= (basis:unbind-pair $k $v $map)
   (case $map
     ((LNil LNil)
      ((LCons (Pair $a $b) $rest)
        (if (or (== $a $k) (== $b $v))
            (basis:unbind-pair $k $v $rest)
            (LCons (Pair $a $b) (basis:unbind-pair $k $v $rest)))))))

; ---- Theory document item extractors ----------------------------------------

(= (basis:doc-items (gslt:theory-document $_name (gvalue $items $_ex $_or $_co $_no) $_blocks)) $items)

(= (basis:collect-sorts $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $it $t)
        (case $it
          (((item $_o $_l (dsort $s $_k)) (LCons $s (basis:collect-sorts $t)))
           ($_ (basis:collect-sorts $t))))))))

(= (basis:collect-terms $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $it $t)
        (case $it
          (((item $_o $_l (dterm $g)) (LCons $g (basis:collect-terms $t)))
           ($_ (basis:collect-terms $t))))))))

(= (basis:collect-judgments $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $it $t)
        (case $it
          (((item $_o $_l (djudgment $n $pt $in $k)) (LCons (JDecl $n $pt $in $k) (basis:collect-judgments $t)))
           ($_ (basis:collect-judgments $t))))))))

(= (basis:collect-inferences $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $it $t)
        (case $it
          (((item $_o $_l (dinference $n $ctx $prems $conc)) (LCons (Inf $n $ctx $prems $conc) (basis:collect-inferences $t)))
           ($_ (basis:collect-inferences $t))))))))

(= (basis:collect-equations $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $it $t)
        (case $it
          (((item $_o $_l (dequation (equation $n $ctx $prems $l $r $_b)))
            (LCons (Eq $n $ctx $prems $l $r) (basis:collect-equations $t)))
           ($_ (basis:collect-equations $t))))))))

(= (basis:collect-rewrites $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $it $t)
        (case $it
          (((item $_o $_l (drewrite (rewrite $n $ctx $prems $l $r $_b)))
            (LCons (Rew $n $ctx $prems $l $r) (basis:collect-rewrites $t)))
           ($_ (basis:collect-rewrites $t))))))))

(= (basis:nullary-ctors $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $g $t)
        (case $g
          (((grule $name $_sort LNil $_alg $_rep) (LCons $name (basis:nullary-ctors $t)))
           ($_ (basis:nullary-ctors $t))))))))

(= (basis:find-term $name $xs)
   (case $xs
     ((LNil None)
      ((LCons (grule $n $s $ps $a $r) $t)
        (if (== $name $n) (Some (grule $n $s $ps $a $r)) (basis:find-term $name $t))))))

(= (basis:find-judgment $name $xs)
   (case $xs
     ((LNil None)
      ((LCons (JDecl $n $pt $in $k) $t)
        (if (== $name $n) (Some (JDecl $n $pt $in $k)) (basis:find-judgment $name $t))))))

(= (basis:ctx-formals $ctx)
   (case $ctx
     (((scheme $_vs $fs) $fs)
      ($plain $plain))))

(= (basis:ctx-sort $var $ctx)
   (basis:ctx-sort-list $var (basis:ctx-formals $ctx)))

(= (basis:ctx-sort-list $var $xs)
   (case $xs
     ((LNil None)
      ((LCons ($v $ty) $t) (if (== $var $v) (Some $ty) (basis:ctx-sort-list $var $t))))))

(= (basis:ctx-drop-list $var $xs)
   (case $xs
     ((LNil LNil)
      ((LCons ($v $ty) $t)
        (if (== $var $v)
            (basis:ctx-drop-list $var $t)
            (LCons ($v $ty) (basis:ctx-drop-list $var $t)))))))

(= (basis:ctx-drop $var $ctx)
   (case $ctx
     (((scheme $vs $fs) (scheme $vs (basis:ctx-drop-list $var $fs)))
      ($plain (basis:ctx-drop-list $var $plain)))))

; ---- Theory summary bundle --------------------------------------------------

(= (basis:summarize $doc)
   (let* (($items (basis:doc-items $doc))
          ($sorts (basis:collect-sorts $items))
          ($terms (basis:collect-terms $items))
          ($nulls (basis:nullary-ctors $terms))
          ($judgs (basis:collect-judgments $items))
          ($infs (basis:collect-inferences $items))
          ($eqs (basis:collect-equations $items))
          ($rews (basis:collect-rewrites $items)))
     (ThInfo $sorts $terms $nulls $judgs $infs $eqs $rews)))

; ---- Lexical-first nullary constructor resolution ---------------------------

(= (basis:is-nullary? $name (ThInfo $_s $_t $nulls $_j $_i $_e $_r)) (basis:mem $name $nulls))

; A bare identifier is a nullary constructor ONLY when not shadowed by the
; inference context (or a local `collect` binder).
(= (basis:is-nullary-ref? $name $ctx $th)
   (if (== (basis:ctx-sort $name $ctx) None)
       (basis:is-nullary? $name $th)
       False))

(= (basis:is-nullary-left? $name $ctx $vmap $th)
   (if (and (== (basis:ctx-sort $name $ctx) None) (== (basis:map-fwd $name $vmap) None))
       (basis:is-nullary? $name $th)
       False))

(= (basis:is-nullary-right? $name $ctx $vmap $th)
   (if (and (== (basis:ctx-sort $name $ctx) None) (== (basis:map-rev $name $vmap) None))
       (basis:is-nullary? $name $th)
       False))

; ---- Type / parameter / judgment-signature matching -------------------------

(= (basis:match-type $t1 $t2 $env)
   (case ($t1 $t2)
     ((((tbase $s1) (tbase $s2))
        (let (Env $sm $cm $jm) $env
          (case (basis:bind-bij $s1 $s2 $sm)
            (((Some $sm2) (Some (Env $sm2 $cm $jm)))
             (None None)))))
      (((tarrow $a1 $b1) (tarrow $a2 $b2))
        (case (basis:match-type $a1 $a2 $env)
          (((Some $e1) (basis:match-type $b1 $b2 $e1))
           (None None))))
      (((tcoll $k1 $a1) (tcoll $k2 $a2))
        (if (== $k1 $k2) (basis:match-type $a1 $a2 $env) None))
      (((tmulti $a1) (tmulti $a2))
        (basis:match-type $a1 $a2 $env))
      ($_ None))))

(= (basis:match-types $xs1 $xs2 $env)
   (case ($xs1 $xs2)
     (((LNil LNil) (Some $env))
      (((LCons $t1 $r1) (LCons $t2 $r2))
        (case (basis:match-type $t1 $t2 $env)
          (((Some $e1) (basis:match-types $r1 $r2 $e1))
           (None None))))
      ($_ None))))

(= (basis:match-param $p1 $p2 $env)
   (case ($p1 $p2)
     ((((psimple $_n1 $t1) (psimple $_n2 $t2)) (basis:match-type $t1 $t2 $env))
      (((pabs $_b1 $_n1 $t1) (pabs $_b2 $_n2 $t2)) (basis:match-type $t1 $t2 $env))
      (((pmulti $_b1 $_n1 $t1) (pmulti $_b2 $_n2 $t2)) (basis:match-type $t1 $t2 $env))
      ($_ None))))

(= (basis:match-params $ps1 $ps2 $env)
   (case ($ps1 $ps2)
     (((LNil LNil) (Some $env))
      (((LCons $p1 $r1) (LCons $p2 $r2))
        (case (basis:match-param $p1 $p2 $env)
          (((Some $e1) (basis:match-params $r1 $r2 $e1))
           (None None))))
      ($_ None))))

(= (basis:match-algebra $a1 $a2 $th1 $th2 $env)
   (case ($a1 $a2)
     (((none none) (Some $env))
      (((algebra $f1 none) (algebra $f2 none))
        (if (== $f1 $f2) (Some $env) None))
      (((algebra $f1 (some $u1)) (algebra $f2 (some $u2)))
        (if (== $f1 $f2) (basis:match-ctor $u1 $u2 $th1 $th2 $env) None))
      ($_ (if (== (Key $a1) (Key $a2)) (Some $env) None)))))

(= (basis:match-ctor $c1 $c2 (ThInfo $_s1 $t1 $_n1 $_j1 $_i1 $_e1 $_r1) (ThInfo $_s2 $t2 $_n2 $_j2 $_i2 $_e2 $_r2) (Env $sm $cm $jm))
   (case (basis:bind-bij $c1 $c2 $cm)
     ((None None)
      ((Some $cm2)
        (case ((basis:find-term $c1 $t1) (basis:find-term $c2 $t2))
          ((((Some (grule $_1 $rs1 $ps1 $a1 $_r1b)) (Some (grule $_2 $rs2 $ps2 $a2 $_r2b)))
             (case (basis:match-type (tbase $rs1) (tbase $rs2) (Env $sm $cm2 $jm))
               (((Some $e1)
                 (case (basis:match-params $ps1 $ps2 $e1)
                   (((Some $e2)
                     (basis:match-algebra $a1 $a2
                       (ThInfo $_s1 $t1 $_n1 $_j1 $_i1 $_e1 $_r1)
                       (ThInfo $_s2 $t2 $_n2 $_j2 $_i2 $_e2 $_r2) $e2))
                    (None None))))
                (None None))))
           ($_ None)))))))

; Matches judgments INCLUDING exact input arity, output arity, sort telescope, and kind!
(= (basis:match-judg $j1 $j2 (ThInfo $_s1 $_t1 $_n1 $js1 $_i1 $_e1 $_r1) (ThInfo $_s2 $_t2 $_n2 $js2 $_i2 $_e2 $_r2) (Env $sm $cm $jm))
   (case (basis:bind-bij $j1 $j2 $jm)
     ((None None)
      ((Some $jm2)
        (case ((basis:find-judgment $j1 $js1) (basis:find-judgment $j2 $js2))
          ((((Some (JDecl $_1 (PortTelescope $h1 $ts1) $in1 $k1))
             (Some (JDecl $_2 (PortTelescope $h2 $ts2) $in2 $k2)))
             (if (and (== $in1 $in2) (and (== $k1 $k2) (and (== (basis:len $h1) (basis:len $h2)) (== (basis:len $ts1) (basis:len $ts2)))))
                 (basis:match-types $ts1 $ts2 (Env $sm $cm $jm2))
                 None))
           ($_ None)))))))

; ---- Pattern & premise matching (list-of-successes backtracking for bags & ==/=) --

(= (basis:opt-states $opt)
   (case $opt
     (((Some $st) (LCons $st LNil))
      (None LNil))))

(= (basis:match-var $v1 $v2 $ctx1 $ctx2 $env $vmap)
   (case (basis:bind-bij $v1 $v2 $vmap)
     ((None None)
      ((Some $vmap2)
        (case ((basis:ctx-sort $v1 $ctx1) (basis:ctx-sort $v2 $ctx2))
          ((((Some $ty1) (Some $ty2))
             (case (basis:match-type $ty1 $ty2 $env)
               (((Some $env2) (Some (State $env2 $vmap2)))
                (None None))))
           ((None None) (Some (State $env $vmap2)))
           ($_ None)))))))

; Order-independent matching of collection elements (bags and sets), returning
; ALL valid matching states so downstream arguments/premises can backtrack!
(= (basis:try-pair-pat $p1 $ps1-rest $ps2-all $idx $ps2-scan $th1 $th2 $ctx1 $ctx2 $env $vmap)
   (case $ps2-scan
     ((LNil LNil)
      ((LCons $p2 $more)
        (let* (($here (basis:match-pat-all $p1 $p2 $th1 $th2 $ctx1 $ctx2 $env $vmap))
               ($rest-ok (basis:match-pat-bag-from $here $ps1-rest (basis:drop-at $idx $ps2-all) $th1 $th2 $ctx1 $ctx2))
               ($later (basis:try-pair-pat $p1 $ps1-rest $ps2-all (+ $idx 1) $more $th1 $th2 $ctx1 $ctx2 $env $vmap)))
          (basis:append $rest-ok $later))))))

(= (basis:match-pat-bag-from $states $ps1 $ps2 $th1 $th2 $ctx1 $ctx2)
   (case $states
     ((LNil LNil)
      ((LCons (State $e1 $vm1) $more)
        (basis:append
          (basis:match-pat-bag $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $e1 $vm1)
          (basis:match-pat-bag-from $more $ps1 $ps2 $th1 $th2 $ctx1 $ctx2))))))

(= (basis:match-pat-bag $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
   (case ($ps1 $ps2)
     (((LNil LNil) (LCons (State $env $vmap) LNil))
      (((LCons $p1 $r1) $nonempty2)
        (if (== (basis:len (LCons $p1 $r1)) (basis:len $nonempty2))
            (basis:try-pair-pat $p1 $r1 $nonempty2 0 $nonempty2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
            LNil))
      ($_ LNil))))

(= (basis:match-rest $r1 $r2 $ctx1 $ctx2 $env $vmap)
   (case ($r1 $r2)
     (((none none) (LCons (State $env $vmap) LNil))
      (((some $v1) (some $v2)) (basis:opt-states (basis:match-var $v1 $v2 $ctx1 $ctx2 $env $vmap)))
      ($_ LNil))))

; Normalize nullary `(apply C LNil)` to a nullary constructor reference when matching.
(= (basis:norm-nullary $p $ctx $vmap $side $th)
   (case $p
     (((apply $c LNil) (if (basis:is-nullary? $c $th) (NullRef $c) $p))
      ((fvar $x)
        (let $is-null (if (== $side left) (basis:is-nullary-left? $x $ctx $vmap $th) (basis:is-nullary-right? $x $ctx $vmap $th))
          (if $is-null (NullRef $x) (VarRef $x))))
      ($_ $p))))

(= (basis:match-pat-all $p1 $p2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
   (let* (($n1 (basis:norm-nullary $p1 $ctx1 $vmap left $th1))
          ($n2 (basis:norm-nullary $p2 $ctx2 $vmap right $th2)))
     (case ($n1 $n2)
       ((((NullRef $c1) (NullRef $c2))
          (case (basis:match-ctor $c1 $c2 $th1 $th2 $env)
            (((Some $env2) (LCons (State $env2 $vmap) LNil))
             (None LNil))))
        (((VarRef $x1) (VarRef $x2))
          (basis:opt-states (basis:match-var $x1 $x2 $ctx1 $ctx2 $env $vmap)))
        (((bvar $i1) (bvar $i2))
          (if (== $i1 $i2) (LCons (State $env $vmap) LNil) LNil))
        (((lambda $_n1 $b1) (lambda $_n2 $b2))
          (basis:match-pat-all $b1 $b2 $th1 $th2 $ctx1 $ctx2 $env $vmap))
        (((mlambda $k1 $_n1 $b1) (mlambda $k2 $_n2 $b2))
          (if (== $k1 $k2) (basis:match-pat-all $b1 $b2 $th1 $th2 $ctx1 $ctx2 $env $vmap) LNil))
        (((subst $b1 $a1) (subst $b2 $a2))
          (basis:match-pat-pair-from
            (basis:match-pat-all $b1 $b2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
            $a1 $a2 $th1 $th2 $ctx1 $ctx2))
        (((coll $k1 $es1 $r1) (coll $k2 $es2 $r2))
          (if (== $k1 $k2)
              (let $rst (basis:match-rest $r1 $r2 $ctx1 $ctx2 $env $vmap)
                (if (== $k1 vec)
                    (basis:match-pats-from $rst $es1 $es2 $th1 $th2 $ctx1 $ctx2)
                    (basis:match-pat-bag-from $rst $es1 $es2 $th1 $th2 $ctx1 $ctx2)))
              LNil))
        (((apply $c1 $args1) (apply $c2 $args2))
          (if (and (== $c1 invoke) (== $c2 invoke))
              (basis:match-pats-all $args1 $args2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
              (if (or (== $c1 invoke) (== $c2 invoke))
                  LNil
                  (case (basis:match-ctor $c1 $c2 $th1 $th2 $env)
                    (((Some $env2) (basis:match-pats-all $args1 $args2 $th1 $th2 $ctx1 $ctx2 $env2 $vmap))
                     (None LNil))))))
        ($_ LNil)))))

(= (basis:match-pat-pair-from $states $a1 $a2 $th1 $th2 $ctx1 $ctx2)
   (case $states
     ((LNil LNil)
      ((LCons (State $e1 $vm1) $more)
        (basis:append
          (basis:match-pat-all $a1 $a2 $th1 $th2 $ctx1 $ctx2 $e1 $vm1)
          (basis:match-pat-pair-from $more $a1 $a2 $th1 $th2 $ctx1 $ctx2))))))

(= (basis:match-pats-from $states $ps1 $ps2 $th1 $th2 $ctx1 $ctx2)
   (case $states
     ((LNil LNil)
      ((LCons (State $e1 $vm1) $more)
        (basis:append
          (basis:match-pats-all $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $e1 $vm1)
          (basis:match-pats-from $more $ps1 $ps2 $th1 $th2 $ctx1 $ctx2))))))

(= (basis:match-pats-all $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
   (case ($ps1 $ps2)
     (((LNil LNil) (LCons (State $env $vmap) LNil))
      (((LCons $p1 $r1) (LCons $p2 $r2))
        (basis:match-pats-from
          (basis:match-pat-all $p1 $p2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
          $r1 $r2 $th1 $th2 $ctx1 $ctx2))
      ($_ LNil))))

(= (basis:match-proving-sides $op $l1 $r1 $l2 $r2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
   (let $direct
        (basis:match-pat-pair-from
          (basis:match-pat-all $l1 $l2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
          $r1 $r2 $th1 $th2 $ctx1 $ctx2)
     (if (or (== $op "=") (== $op "/="))
         (let $swapped
              (basis:match-pat-pair-from
                (basis:match-pat-all $l1 $r2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
                $r1 $l2 $th1 $th2 $ctx1 $ctx2)
           (basis:append $direct $swapped))
         $direct)))

(= (basis:reinsert-fwd $k $vm-outer $vm)
   (case (basis:map-fwd $k $vm-outer)
     (((Some $v) (LCons (Pair $k $v) $vm))
      (None $vm))))

(= (basis:reinsert-rev $v $vm-outer $vm)
   (case (basis:map-rev $v $vm-outer)
     (((Some $k) (if (== (basis:map-fwd $k $vm) None) (LCons (Pair $k $v) $vm) $vm))
      (None $vm))))

(= (basis:restore-shadowed $v1 $v2 $states $vm-outer)
   (case $states
     ((LNil LNil)
      ((LCons (State $e $vm-in) $more)
        (let* (($stripped (basis:unbind-pair $v1 $v2 $vm-in))
               ($with1 (basis:reinsert-fwd $v1 $vm-outer $stripped))
               ($with2 (basis:reinsert-rev $v2 $vm-outer $with1)))
          (LCons (State $e $with2) (basis:restore-shadowed $v1 $v2 $more $vm-outer)))))))

(= (basis:match-prem-all $p1 $p2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
   (case ($p1 $p2)
     ((((judgment $j1 $a1) (judgment $j2 $a2))
        (case (basis:match-judg $j1 $j2 $th1 $th2 $env)
          (((Some $env2) (basis:match-pats-all $a1 $a2 $th1 $th2 $ctx1 $ctx2 $env2 $vmap))
           (None LNil))))
      (((proving $op1 $s1a $s1b $l1 $r1) (proving $op2 $s2a $s2b $l2 $r2))
        (if (== $op1 $op2)
            (case (basis:match-type $s1a $s2a $env)
              (((Some $e1)
                (case (basis:match-type $s1b $s2b $e1)
                  (((Some $e2) (basis:match-proving-sides $op1 $l1 $r1 $l2 $r2 $th1 $th2 $ctx1 $ctx2 $e2 $vmap))
                   (None LNil))))
               (None LNil)))
            LNil))
      (((absent $c1) (absent $c2))
        (basis:match-prem-all $c1 $c2 $th1 $th2 $ctx1 $ctx2 $env $vmap))
      (((onceof $c1) (onceof $c2))
        (basis:match-prem-all $c1 $c2 $th1 $th2 $ctx1 $ctx2 $env $vmap))
      (((collecting $vs1 $v1 $c1) (collecting $vs2 $v2 $c2))
        (case (basis:match-var $vs1 $vs2 $ctx1 $ctx2 $env $vmap)
          (((Some (State $e1 $vm1))
            (let* (($local-vm (LCons (Pair $v1 $v2) (basis:unbind-pair $v1 $v2 $vm1)))
                   ($ctx1-sh (basis:ctx-drop $v1 $ctx1))
                   ($ctx2-sh (basis:ctx-drop $v2 $ctx2)))
              (basis:restore-shadowed $v1 $v2
                (basis:match-prem-all $c1 $c2 $th1 $th2 $ctx1-sh $ctx2-sh $e1 $local-vm)
                $vm1)))
           (None LNil))))
      (((opening $_h1 $ty1 $body1) (opening $_h2 $ty2 $body2))
        (case (basis:match-type $ty1 $ty2 $env)
          (((Some $e1) (basis:match-prems-all $body1 $body2 $th1 $th2 $ctx1 $ctx2 $e1 $vmap))
           (None LNil))))
      (((assuming $f1 $body1) (assuming $f2 $body2))
        (basis:match-prems-from
          (basis:match-prem-all $f1 $f2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
          $body1 $body2 $th1 $th2 $ctx1 $ctx2))
      ($_ LNil))))

(= (basis:match-prems-from $states $ps1 $ps2 $th1 $th2 $ctx1 $ctx2)
   (case $states
     ((LNil LNil)
      ((LCons (State $e1 $vm1) $more)
        (basis:append
          (basis:match-prems-all $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $e1 $vm1)
          (basis:match-prems-from $more $ps1 $ps2 $th1 $th2 $ctx1 $ctx2))))))

(= (basis:match-prems-all $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
   (case ($ps1 $ps2)
     (((LNil LNil) (LCons (State $env $vmap) LNil))
      (((LCons $p1 $r1) (LCons $p2 $r2))
        (basis:match-prems-from
          (basis:match-prem-all $p1 $p2 $th1 $th2 $ctx1 $ctx2 $env $vmap)
          $r1 $r2 $th1 $th2 $ctx1 $ctx2))
      ($_ LNil))))

(= (basis:states-envs $states)
   (case $states
     ((LNil LNil)
      ((LCons (State $e $_vm) $more) (LCons $e (basis:states-envs $more))))))

(= (basis:match-inf-envs (Inf $_n1 $ctx1 $prems1 $conc1) (Inf $_n2 $ctx2 $prems2 $conc2) $th1 $th2 $env)
   (basis:states-envs
     (basis:match-prems-from
       (basis:match-prem-all $conc1 $conc2 $th1 $th2 $ctx1 $ctx2 $env LNil)
       $prems1 $prems2 $th1 $th2 $ctx1 $ctx2)))

(= (basis:match-eq-envs (Eq $_n1 $ctx1 $ps1 $l1 $r1) (Eq $_n2 $ctx2 $ps2 $l2 $r2) $th1 $th2 $env)
   (basis:states-envs
     (basis:match-prems-from
       (basis:match-proving-sides "=" $l1 $r1 $l2 $r2 $th1 $th2 $ctx1 $ctx2 $env LNil)
       $ps1 $ps2 $th1 $th2 $ctx1 $ctx2)))

(= (basis:match-rew-envs (Rew $_n1 $ctx1 $ps1 $l1 $r1) (Rew $_n2 $ctx2 $ps2 $l2 $r2) $th1 $th2 $env)
   (basis:states-envs
     (basis:match-prems-from
       (basis:match-proving-sides "~>" $l1 $r1 $l2 $r2 $th1 $th2 $ctx1 $ctx2 $env LNil)
       $ps1 $ps2 $th1 $th2 $ctx1 $ctx2)))

(= (basis:try-envs-eq $envs $es1-rest $es2-rest $th1 $th2)
   (case $envs
     ((LNil None)
      ((LCons $e $more)
        (case (basis:match-eq-sets $es1-rest $es2-rest $th1 $th2 $e)
          (((Some $ef) (Some $ef))
           (None (basis:try-envs-eq $more $es1-rest $es2-rest $th1 $th2))))))))

(= (basis:try-pair-eq $e1 $es1-rest $es2-all $idx $es2-scan $th1 $th2 $env)
   (case $es2-scan
     ((LNil None)
      ((LCons $e2 $more)
        (let $envs (basis:match-eq-envs $e1 $e2 $th1 $th2 $env)
          (case (basis:try-envs-eq $envs $es1-rest (basis:drop-at $idx $es2-all) $th1 $th2)
            (((Some $ef) (Some $ef))
             (None (basis:try-pair-eq $e1 $es1-rest $es2-all (+ $idx 1) $more $th1 $th2 $env)))))))))

(= (basis:match-eq-sets $es1 $es2 $th1 $th2 $env)
   (case ($es1 $es2)
     (((LNil LNil) (Some $env))
      (((LCons $e1 $r1) $ne2)
        (if (== (basis:len (LCons $e1 $r1)) (basis:len $ne2))
            (basis:try-pair-eq $e1 $r1 $ne2 0 $ne2 $th1 $th2 $env)
            None))
      ($_ None))))

(= (basis:try-envs-rew $envs $rs1-rest $rs2-rest $th1 $th2)
   (case $envs
     ((LNil None)
      ((LCons $e $more)
        (case (basis:match-rew-sets $rs1-rest $rs2-rest $th1 $th2 $e)
          (((Some $ef) (Some $ef))
           (None (basis:try-envs-rew $more $rs1-rest $rs2-rest $th1 $th2))))))))

(= (basis:try-pair-rew $rw1 $rs1-rest $rs2-all $idx $rs2-scan $th1 $th2 $env)
   (case $rs2-scan
     ((LNil None)
      ((LCons $rw2 $more)
        (let $envs (basis:match-rew-envs $rw1 $rw2 $th1 $th2 $env)
          (case (basis:try-envs-rew $envs $rs1-rest (basis:drop-at $idx $rs2-all) $th1 $th2)
            (((Some $ef) (Some $ef))
             (None (basis:try-pair-rew $rw1 $rs1-rest $rs2-all (+ $idx 1) $more $th1 $th2 $env)))))))))

(= (basis:match-rew-sets $rs1 $rs2 $th1 $th2 $env)
   (case ($rs1 $rs2)
     (((LNil LNil) (Some $env))
      (((LCons $rw1 $r1) $ne2)
        (if (== (basis:len (LCons $rw1 $r1)) (basis:len $ne2))
            (basis:try-pair-rew $rw1 $r1 $ne2 0 $ne2 $th1 $th2 $env)
            None))
      ($_ None))))

; ---- Order-independent AND clause-order-preserving inference matchers -------

(= (basis:try-envs-inf $envs $infs1-rest $infs2-rest $th1 $th2)
   (case $envs
     ((LNil None)
      ((LCons $e $more)
        (case (basis:match-inf-sets $infs1-rest $infs2-rest $th1 $th2 $e)
          (((Some $env-final) (Some $env-final))
           (None (basis:try-envs-inf $more $infs1-rest $infs2-rest $th1 $th2))))))))

(= (basis:try-pair-inf $inf1 $infs1-rest $infs2-all $idx $infs2-scan $th1 $th2 $env)
   (case $infs2-scan
     ((LNil None)
      ((LCons $inf2 $more)
        (let $envs (basis:match-inf-envs $inf1 $inf2 $th1 $th2 $env)
          (case (basis:try-envs-inf $envs $infs1-rest (basis:drop-at $idx $infs2-all) $th1 $th2)
            (((Some $env-final) (Some $env-final))
             (None (basis:try-pair-inf $inf1 $infs1-rest $infs2-all (+ $idx 1) $more $th1 $th2 $env)))))))))

(= (basis:match-inf-sets $infs1 $infs2 $th1 $th2 $env)
   (case ($infs1 $infs2)
     (((LNil LNil) (Some $env))
      (((LCons $inf1 $rest1) $nonempty2)
        (if (== (basis:len (LCons $inf1 $rest1)) (basis:len $nonempty2))
            (basis:try-pair-inf $inf1 $rest1 $nonempty2 0 $nonempty2 $th1 $th2 $env)
            None))
      ($_ None))))

; Exact clause-order matching (required for prefix-preserving replacement in
; order-sensitive contexts such as `once` or `ordered-choice`).
(= (basis:try-envs-ordered $envs $infs1-rest $infs2-rest $th1 $th2)
   (case $envs
     ((LNil None)
      ((LCons $e $more)
        (case (basis:match-inf-ordered $infs1-rest $infs2-rest $th1 $th2 $e)
          (((Some $env-final) (Some $env-final))
           (None (basis:try-envs-ordered $more $infs1-rest $infs2-rest $th1 $th2))))))))

(= (basis:match-inf-ordered $infs1 $infs2 $th1 $th2 $env)
   (case ($infs1 $infs2)
     (((LNil LNil) (Some $env))
      (((LCons $inf1 $rest1) (LCons $inf2 $rest2))
        (if (== (basis:len $rest1) (basis:len $rest2))
            (basis:try-envs-ordered (basis:match-inf-envs $inf1 $inf2 $th1 $th2 $env) $rest1 $rest2 $th1 $th2)
            None))
      ($_ None))))

; ---- Equation & rewrite interference check ----------------------------------

(= (basis:type-base-sorts $ty)
   (case $ty
     (((tbase $s) (LCons $s LNil))
      ((tarrow $a $b) (basis:append (basis:type-base-sorts $a) (basis:type-base-sorts $b)))
      ((tcoll $_k $a) (basis:type-base-sorts $a))
      ((tmulti $a) (basis:type-base-sorts $a))
      ((tfamily $h $as) (LCons $h (basis:types-base-sorts $as)))
      ($_ LNil))))

(= (basis:types-base-sorts $ts)
   (case $ts
     ((LNil LNil)
      ((LCons $t $rest) (basis:append (basis:type-base-sorts $t) (basis:types-base-sorts $rest))))))

(= (basis:params-base-sorts $ps)
   (case $ps
     ((LNil LNil)
      ((LCons $p $rest)
        (let $ty (case $p (((psimple $_n $t) $t) ((pabs $_b $_n $t) $t) ((pmulti $_b $_n $t) $t)))
          (basis:append (basis:type-base-sorts $ty) (basis:params-base-sorts $rest)))))))

(= (basis:term-sorts $ctx (ThInfo $_s $terms $_n $_j $_i $_e $_r) $term)
   (case $term
     (((fvar $x)
       (case (basis:ctx-sort $x $ctx)
         (((Some $ty) (basis:type-base-sorts $ty))
          (None
            (case (basis:find-term $x $terms)
              (((Some (grule $_1 $rs $_ps $_a $_rep)) (LCons $rs LNil))
               (None LNil)))))))
      ((apply invoke $args) (basis:terms-sorts $ctx (ThInfo $_s $terms $_n $_j $_i $_e $_r) $args))
      ((apply $c $args)
       (let $below (basis:terms-sorts $ctx (ThInfo $_s $terms $_n $_j $_i $_e $_r) $args)
         (case (basis:find-term $c $terms)
           (((Some (grule $_1 $rs $_ps $_a $_rep)) (LCons $rs $below))
            (None $below)))))
      ((lambda $_h $body) (basis:term-sorts $ctx (ThInfo $_s $terms $_n $_j $_i $_e $_r) $body))
      ((mlambda $_k $_h $body) (basis:term-sorts $ctx (ThInfo $_s $terms $_n $_j $_i $_e $_r) $body))
      ((subst $b $a)
       (basis:append (basis:term-sorts $ctx (ThInfo $_s $terms $_n $_j $_i $_e $_r) $b)
                     (basis:term-sorts $ctx (ThInfo $_s $terms $_n $_j $_i $_e $_r) $a)))
      ((coll $_k $es $rest)
       (let $es-s (basis:terms-sorts $ctx (ThInfo $_s $terms $_n $_j $_i $_e $_r) $es)
         (case $rest
           (((some $rv) (basis:append (basis:term-sorts $ctx (ThInfo $_s $terms $_n $_j $_i $_e $_r) (fvar $rv)) $es-s))
            (none $es-s)))))
      ($_ LNil))))

(= (basis:terms-sorts $ctx $th $ts)
   (case $ts
     ((LNil LNil)
      ((LCons $t $rest) (basis:append (basis:term-sorts $ctx $th $t) (basis:terms-sorts $ctx $th $rest))))))

(= (basis:term-ctors $ctx $th $term)
   (case $term
     (((fvar $x) (if (basis:is-nullary-ref? $x $ctx $th) (LCons $x LNil) LNil))
      ((apply invoke $args) (basis:terms-ctors $ctx $th $args))
      ((apply $c $args) (LCons $c (basis:terms-ctors $ctx $th $args)))
      ((lambda $_h $body) (basis:term-ctors $ctx $th $body))
      ((mlambda $_k $_h $body) (basis:term-ctors $ctx $th $body))
      ((subst $b $a) (basis:append (basis:term-ctors $ctx $th $b) (basis:term-ctors $ctx $th $a)))
      ((coll $_k $es $_r) (basis:terms-ctors $ctx $th $es))
      ($_ LNil))))

(= (basis:terms-ctors $ctx $th $ts)
   (case $ts
     ((LNil LNil)
      ((LCons $t $rest) (basis:append (basis:term-ctors $ctx $th $t) (basis:terms-ctors $ctx $th $rest))))))

(= (basis:judg-sorts $j (ThInfo $_s $_t $_n $js $_i $_e $_r))
   (case (basis:find-judgment $j $js)
     (((Some (JDecl $_1 (PortTelescope $_h $ts) $_in $_k)) (basis:types-base-sorts $ts))
      ((Some (JDecl $_2 (scheme $_vs $ts) $_in2 $_k2)) (basis:types-base-sorts $ts))
      (None LNil))))

(= (basis:ctor-sorts $c (ThInfo $_s $terms $_n $_j $_i $_e $_r))
   (case (basis:find-term $c $terms)
     (((Some (grule $_1 $rs $ps $_a $_rep)) (LCons $rs (basis:params-base-sorts $ps)))
      (None LNil))))

(= (basis:slice-sorts (Env $sm $_cm $_jm) $cand-judg $cand-ctor $th2)
   (basis:dedup (basis:append (basis:map-vals $sm)
                  (basis:append (basis:judg-sorts $cand-judg $th2) (basis:ctor-sorts $cand-ctor $th2)))))

(= (basis:slice-ctors (Env $_sm $cm $_jm) $cand-ctor)
   (basis:dedup (LCons $cand-ctor (basis:map-vals $cm))))

(= (basis:eqs-affect? $sorts $ctors $th $eqs)
   (case $eqs
     ((LNil False)
      ((LCons (Eq $_n $ctx $_ps $l $r) $rest)
        (let* (($ls (basis:append (basis:term-sorts $ctx $th $l) (basis:term-sorts $ctx $th $r)))
               ($lc (basis:append (basis:term-ctors $ctx $th $l) (basis:term-ctors $ctx $th $r))))
          (if (or (basis:intersects? $ls $sorts) (basis:intersects? $lc $ctors))
              True
              (basis:eqs-affect? $sorts $ctors $th $rest)))))))

(= (basis:rews-affect? $sorts $ctors $th $rews)
   (case $rews
     ((LNil False)
      ((LCons (Rew $_n $ctx $_ps $l $r) $rest)
        (let* (($ls (basis:append (basis:term-sorts $ctx $th $l) (basis:term-sorts $ctx $th $r)))
               ($lc (basis:append (basis:term-ctors $ctx $th $l) (basis:term-ctors $ctx $th $r))))
          (if (or (basis:intersects? $ls $sorts) (basis:intersects? $lc $ctors))
              True
              (basis:rews-affect? $sorts $ctors $th $rest)))))))

(= (basis:filter-affecting-eqs $sorts $ctors $th $eqs)
   (case $eqs
     ((LNil LNil)
      ((LCons (Eq $n $ctx $ps $l $r) $rest)
        (let* (($ls (basis:append (basis:term-sorts $ctx $th $l) (basis:term-sorts $ctx $th $r)))
               ($lc (basis:append (basis:term-ctors $ctx $th $l) (basis:term-ctors $ctx $th $r)))
               ($more (basis:filter-affecting-eqs $sorts $ctors $th $rest)))
          (if (or (basis:intersects? $ls $sorts) (basis:intersects? $lc $ctors))
              (LCons (Eq $n $ctx $ps $l $r) $more)
              $more))))))

(= (basis:filter-affecting-rews $sorts $ctors $th $rews)
   (case $rews
     ((LNil LNil)
      ((LCons (Rew $n $ctx $ps $l $r) $rest)
        (let* (($ls (basis:append (basis:term-sorts $ctx $th $l) (basis:term-sorts $ctx $th $r)))
               ($lc (basis:append (basis:term-ctors $ctx $th $l) (basis:term-ctors $ctx $th $r)))
               ($more (basis:filter-affecting-rews $sorts $ctors $th $rest)))
          (if (or (basis:intersects? $ls $sorts) (basis:intersects? $lc $ctors))
              (LCons (Rew $n $ctx $ps $l $r) $more)
              $more))))))

(= (basis:expand-sorts-once $sorts $terms)
   (case $terms
     ((LNil $sorts)
      ((LCons (grule $_n $rs $ps $_alg $_rep) $rest)
        (let $more (basis:expand-sorts-once $sorts $rest)
          (if (basis:mem $rs $sorts)
              (basis:append (basis:params-base-sorts $ps) $more)
              $more))))))

; Downward transitive closure of observable sorts: any sort appearing in a
; constructor parameter whose result sort is observable can equate observable
; terms via congruence.
(= (basis:close-sorts-trans $sorts $terms)
   (let* (($cur (basis:dedup $sorts))
          ($next (basis:dedup (basis:expand-sorts-once $cur $terms))))
     (if (== (basis:len $next) (basis:len $cur))
         $cur
         (basis:close-sorts-trans $next $terms))))

(= (basis:algebra-ctors-on-sorts $sorts $terms)
   (case $terms
     ((LNil LNil)
      ((LCons (grule $n $rs $_ps $alg $_rep) $rest)
        (let $more (basis:algebra-ctors-on-sorts $sorts $rest)
          (if (and (basis:mem $rs $sorts) (not (== $alg none)))
              (LCons $n $more)
              $more))))))

(= (basis:all-in-list? $xs $ys)
   (case $xs
     ((LNil True)
      ((LCons $x $rest) (if (basis:mem $x $ys) (basis:all-in-list? $rest $ys) False)))))

(= (basis:check-laws-compat $th1 $th2 $env $cand-judg $cand-ctor)
   (let* (((ThInfo $_s1 $_t1 $_n1 $_j1 $_i1 $eqs1 $rews1) $th1)
          ((ThInfo $_s2 $t2 $_n2 $_j2 $_i2 $eqs2 $rews2) $th2)
          ($sorts0 (basis:slice-sorts $env $cand-judg $cand-ctor $th2))
          ($sorts (basis:close-sorts-trans $sorts0 $t2))
          ($ctors (basis:slice-ctors $env $cand-ctor))
          ($alg-ctors2 (basis:algebra-ctors-on-sorts $sorts $t2))
          ($aff-eqs2 (basis:filter-affecting-eqs $sorts $ctors $th2 $eqs2))
          ($aff-rews2 (basis:filter-affecting-rews $sorts $ctors $th2 $rews2)))
     (if (not (basis:all-in-list? $alg-ctors2 $ctors))
         (Some AffectedByConstructorAlgebra)
         (case (basis:match-eq-sets $eqs1 $aff-eqs2 $th1 $th2 $env)
           ((None (Some AffectedByEquation))
            ((Some $env1)
             (case (basis:match-rew-sets $rews1 $aff-rews2 $th1 $th2 $env1)
               ((None (Some AffectedByRewrite))
                ((Some $_env2) None)))))))))

; ---- Order-sensitivity check (`once` premises present in theory) ------------

(= (basis:prem-has-once? $p)
   (case $p
     (((onceof $_c) True)
      ((opening $_h $_t $ps) (basis:prems-has-once? $ps))
      ((assuming $_f $ps) (basis:prems-has-once? $ps))
      ($_ False))))

(= (basis:prems-has-once? $ps)
   (case $ps
     ((LNil False)
      ((LCons $p $rest) (if (basis:prem-has-once? $p) True (basis:prems-has-once? $rest))))))

(= (basis:infs-has-once? $infs)
   (case $infs
     ((LNil False)
      ((LCons (Inf $_n $_c $ps $_g) $rest)
        (if (basis:prems-has-once? $ps) True (basis:infs-has-once? $rest))))))

(= (basis:theory-has-once? $doc)
   (if (not (basis:valid-doc? $doc)) False
       (let (ThInfo $_s $_t $_n $_j $infs $_e $_r) (basis:summarize $doc)
         (basis:infs-has-once? $infs))))

; ---- Slice extraction for constructor(s) + reachable helper judgments -------
; Includes BOTH inferences whose input-0 head touches any target constructor AND
; any overlapping lexical wildcard inference on the target judgment (so a catch-all
; rule — even one whose variable shares a spelling with a nullary constructor! —
; ALWAYS disqualifies the op-code!).

(= (basis:arg0-touches-ctor? $ctor $ctx $th $arg0)
   (case $arg0
     (((apply $c $_args) (== $c $ctor))
      ((fvar $x) (if (basis:is-nullary-ref? $x $ctx $th) (== $x $ctor) True))
      ($_ False))))

(= (basis:arg0-touches-any? $ctors $ctx $th $arg0)
   (case $ctors
     ((LNil False)
      ((LCons $c $rest)
        (if (basis:arg0-touches-ctor? $c $ctx $th $arg0) True (basis:arg0-touches-any? $rest $ctx $th $arg0))))))

(= (basis:slice-infs-ctors $judg $ctors $th $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $inf $t)
        (case $inf
          (((Inf $n $ctx $prems (judgment $j (LCons $a0 $arest)))
             (if (and (== $j $judg) (basis:arg0-touches-any? $ctors $ctx $th $a0))
                 (LCons $inf (basis:slice-infs-ctors $judg $ctors $th $t))
                 (basis:slice-infs-ctors $judg $ctors $th $t)))
           ($_ (basis:slice-infs-ctors $judg $ctors $th $t))))))))

(= (basis:slice-infs $judg $ctor $th $xs)
   (basis:slice-infs-ctors $judg (LCons $ctor LNil) $th $xs))

; Extract non-primary constructors heading inferences of `$judg` (e.g. `Quote` in `Sequence`).
(= (basis:arg0-head-ctor $ctx $th $arg0)
   (case $arg0
     (((apply $c $_args) (Some $c))
      ((fvar $x) (if (basis:is-nullary-ref? $x $ctx $th) (Some $x) None))
      ($_ None))))

(= (basis:judg-head-ctors $judg $th $infs)
   (case $infs
     ((LNil LNil)
      ((LCons (Inf $_n $ctx $_ps (judgment $j (LCons $a0 $_ar))) $rest)
        (let $more (basis:judg-head-ctors $judg $th $rest)
          (if (== $j $judg)
              (case (basis:arg0-head-ctor $ctx $th $a0)
                (((Some $c) (LCons $c $more))
                 (None $more)))
              $more)))
      ((LCons $_ $rest) (basis:judg-head-ctors $judg $th $rest)))))

(= (basis:prem-ctors $ctx $th $p)
   (case $p
     (((judgment $_j $args) (basis:terms-ctors $ctx $th $args))
      ((proving $_o $_a $_b $l $r) (basis:append (basis:term-ctors $ctx $th $l) (basis:term-ctors $ctx $th $r)))
      ((absent $c) (basis:prem-ctors $ctx $th $c))
      ((onceof $c) (basis:prem-ctors $ctx $th $c))
      ((collecting $_vs $_v $c) (basis:prem-ctors $ctx $th $c))
      ((opening $_h $_t $ps) (basis:prems-ctors $ctx $th $ps))
      ((assuming $f $ps) (basis:append (basis:prem-ctors $ctx $th $f) (basis:prems-ctors $ctx $th $ps)))
      ($_ LNil))))

(= (basis:prems-ctors $ctx $th $ps)
   (case $ps
     ((LNil LNil)
      ((LCons $p $rest) (basis:append (basis:prem-ctors $ctx $th $p) (basis:prems-ctors $ctx $th $rest))))))

(= (basis:infs-referenced-ctors $th $infs)
   (case $infs
     ((LNil LNil)
      ((LCons (Inf $_n $ctx $ps $conc) $rest)
        (basis:append (basis:prems-ctors $ctx $th $ps)
          (basis:append (basis:prem-ctors $ctx $th $conc) (basis:infs-referenced-ctors $th $rest)))))))

(= (basis:remove-item $x $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $h $t) (if (== $h $x) (basis:remove-item $x $t) (LCons $h (basis:remove-item $x $t)))))))

(= (basis:filter-ctors-with-infs $ctors $judg $th $infs)
   (case $ctors
     ((LNil LNil)
      ((LCons $c $rest)
        (let $more (basis:filter-ctors-with-infs $rest $judg $th $infs)
          (if (== (basis:slice-infs $judg $c $th $infs) LNil) $more (LCons $c $more)))))))

; Collect judgment names referenced inside premises (for multi-judgment basis slices).
(= (basis:prem-judgs $p)
   (case $p
     (((judgment $j $_args) (LCons $j LNil))
      ((absent $c) (basis:prem-judgs $c))
      ((onceof $c) (basis:prem-judgs $c))
      ((collecting $_vs $_v $c) (basis:prem-judgs $c))
      ((opening $_h $_t $ps) (basis:prems-judgs $ps))
      ((assuming $f $ps) (basis:append (basis:prem-judgs $f) (basis:prems-judgs $ps)))
      ($_ LNil))))

(= (basis:prems-judgs $ps)
   (case $ps
     ((LNil LNil)
      ((LCons $p $t) (basis:append (basis:prem-judgs $p) (basis:prems-judgs $t))))))

(= (basis:infs-prem-judgs $infs)
   (case $infs
     ((LNil LNil)
      ((LCons (Inf $_n $_c $ps $_g) $t) (basis:append (basis:prems-judgs $ps) (basis:infs-prem-judgs $t))))))

(= (basis:infs-of-judg $j $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $inf $t)
        (case $inf
          (((Inf $_n $_c $_ps (judgment $head $_a))
             (if (== $head $j) (LCons $inf (basis:infs-of-judg $j $t)) (basis:infs-of-judg $j $t)))
           ($_ (basis:infs-of-judg $j $t))))))))

(= (basis:new-helpers $cand $primary $seen)
   (case $cand
     ((LNil LNil)
      ((LCons $j $t)
        (if (or (== $j $primary) (basis:mem $j $seen))
            (basis:new-helpers $t $primary $seen)
            (LCons $j (basis:new-helpers $t $primary (LCons $j $seen))))))))

(= (basis:collect-helper-infs $helpers $all-infs)
   (case $helpers
     ((LNil LNil)
      ((LCons $j $t) (basis:append (basis:infs-of-judg $j $all-infs) (basis:collect-helper-infs $t $all-infs))))))

(= (basis:close-helpers $primary $frontier $seen $all-infs $acc)
   (let $next (basis:new-helpers (basis:dedup (basis:infs-prem-judgs $frontier)) $primary $seen)
     (case $next
       ((LNil $acc)
        ($_
          (let $more (basis:collect-helper-infs $next $all-infs)
            (basis:close-helpers $primary $more (basis:append $next $seen) $all-infs (basis:append $acc $more))))))))

; ---- Public API -------------------------------------------------------------

(= (basis:valid-doc? $doc)
   (case $doc
     (((gslt:theory-document $_n $_v $_b) True)
      ($_ False))))

; ---- Match remaining unused sorts, judgments, and constructors (whole-theory isomorphism) ----

(= (basis:unmapped-left $names $map)
   (case $names
     ((LNil LNil)
      ((LCons $n $rest)
        (let $more (basis:unmapped-left $rest $map)
          (case (basis:map-fwd $n $map)
            (((Some $_v) $more)
             (None (LCons $n $more)))))))))

(= (basis:unmapped-right $names $map)
   (case $names
     ((LNil LNil)
      ((LCons $n $rest)
        (let $more (basis:unmapped-right $rest $map)
          (case (basis:map-rev $n $map)
            (((Some $_k) $more)
             (None (LCons $n $more)))))))))

(= (basis:term-names $terms)
   (case $terms
     ((LNil LNil)
      ((LCons (grule $n $_s $_p $_a $_r) $rest) (LCons $n (basis:term-names $rest))))))

(= (basis:judg-names $judgs)
   (case $judgs
     ((LNil LNil)
      ((LCons (JDecl $n $_pt $_in $_k) $rest) (LCons $n (basis:judg-names $rest))))))

(= (basis:try-pair-sort $s1 $r1 $s2-all $idx $s2-scan $env)
   (case $s2-scan
     ((LNil None)
      ((LCons $s2 $more)
        (let (Env $sm $cm $jm) $env
          (case (basis:bind-bij $s1 $s2 $sm)
            (((Some $sm2)
              (case (basis:match-unused-sorts $r1 (basis:drop-at $idx $s2-all) (Env $sm2 $cm $jm))
                (((Some $ef) (Some $ef))
                 (None (basis:try-pair-sort $s1 $r1 $s2-all (+ $idx 1) $more $env)))))
             (None (basis:try-pair-sort $s1 $r1 $s2-all (+ $idx 1) $more $env)))))))))

(= (basis:match-unused-sorts $us1 $us2 $env)
   (case ($us1 $us2)
     (((LNil LNil) (Some $env))
      (((LCons $s1 $r1) $ne2)
        (if (== (basis:len (LCons $s1 $r1)) (basis:len $ne2))
            (basis:try-pair-sort $s1 $r1 $ne2 0 $ne2 $env)
            None))
      ($_ None))))

(= (basis:try-pair-judg $j1 $r1 $j2-all $idx $j2-scan $th1 $th2 $env)
   (case $j2-scan
     ((LNil None)
      ((LCons $j2 $more)
        (case (basis:match-judg $j1 $j2 $th1 $th2 $env)
          (((Some $e1)
            (case (basis:match-unused-judgs $r1 (basis:drop-at $idx $j2-all) $th1 $th2 $e1)
              (((Some $ef) (Some $ef))
               (None (basis:try-pair-judg $j1 $r1 $j2-all (+ $idx 1) $more $th1 $th2 $env)))))
           (None (basis:try-pair-judg $j1 $r1 $j2-all (+ $idx 1) $more $th1 $th2 $env))))))))

(= (basis:match-unused-judgs $uj1 $uj2 $th1 $th2 $env)
   (case ($uj1 $uj2)
     (((LNil LNil) (Some $env))
      (((LCons $j1 $r1) $ne2)
        (if (== (basis:len (LCons $j1 $r1)) (basis:len $ne2))
            (basis:try-pair-judg $j1 $r1 $ne2 0 $ne2 $th1 $th2 $env)
            None))
      ($_ None))))

(= (basis:try-pair-ctor $c1 $r1 $c2-all $idx $c2-scan $th1 $th2 $env)
   (case $c2-scan
     ((LNil None)
      ((LCons $c2 $more)
        (case (basis:match-ctor $c1 $c2 $th1 $th2 $env)
          (((Some $e1)
            (case (basis:match-unused-ctors $r1 (basis:drop-at $idx $c2-all) $th1 $th2 $e1)
              (((Some $ef) (Some $ef))
               (None (basis:try-pair-ctor $c1 $r1 $c2-all (+ $idx 1) $more $th1 $th2 $env)))))
           (None (basis:try-pair-ctor $c1 $r1 $c2-all (+ $idx 1) $more $th1 $th2 $env))))))))

(= (basis:match-unused-ctors $uc1 $uc2 $th1 $th2 $env)
   (case ($uc1 $uc2)
     (((LNil LNil) (Some $env))
      (((LCons $c1 $r1) $ne2)
        (if (== (basis:len (LCons $c1 $r1)) (basis:len $ne2))
            (basis:try-pair-ctor $c1 $r1 $ne2 0 $ne2 $th1 $th2 $env)
            None))
      ($_ None))))

(= (basis:match-all-decls $th1 $th2 $env)
   (let* (((ThInfo $s1 $t1 $_n1 $j1 $_i1 $_e1 $_r1) $th1)
          ((ThInfo $s2 $t2 $_n2 $j2 $_i2 $_e2 $_r2) $th2)
          ((Env $sm $cm $jm) $env)
          ($uc1 (basis:unmapped-left (basis:term-names $t1) $cm))
          ($uc2 (basis:unmapped-right (basis:term-names $t2) $cm)))
     (case (basis:match-unused-ctors $uc1 $uc2 $th1 $th2 $env)
       ((None None)
        ((Some (Env $sm1 $cm1 $jm1))
         (let* (($uj1 (basis:unmapped-left (basis:judg-names $j1) $jm1))
                ($uj2 (basis:unmapped-right (basis:judg-names $j2) $jm1)))
           (case (basis:match-unused-judgs $uj1 $uj2 $th1 $th2 (Env $sm1 $cm1 $jm1))
             ((None None)
              ((Some (Env $sm2 $cm2 $jm2))
               (let* (($us1 (basis:unmapped-left $s1 $sm2))
                      ($us2 (basis:unmapped-right $s2 $sm2)))
                 (basis:match-unused-sorts $us1 $us2 (Env $sm2 $cm2 $jm2))))))))))))

; Whole-theory isomorphism up to renaming (including ALL sorts, constructors,
; judgments — used or unused — plus inferences, equations & rewrites).
(= (basis:match-theories $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor)
   (if (not (and (basis:valid-doc? $basis-doc) (basis:valid-doc? $cand-doc)))
       (BasisMismatchV1 InvalidDocument)
       (let* (($th1 (basis:summarize $basis-doc))
              ($th2 (basis:summarize $cand-doc))
              ((ThInfo $s1 $t1 $_n1 $j1 $infs1 $eqs1 $rews1) $th1)
              ((ThInfo $s2 $t2 $_n2 $j2 $infs2 $eqs2 $rews2) $th2))
         (if (not (and (== (basis:len $eqs1) (basis:len $eqs2)) (== (basis:len $rews1) (basis:len $rews2))))
             (BasisMismatchV1 AffectedByEquationOrRewrite)
             (if (not (and (== (basis:len $s1) (basis:len $s2))
                           (and (== (basis:len $t1) (basis:len $t2)) (== (basis:len $j1) (basis:len $j2)))))
                 (BasisMismatchV1 ExtraDeclarationMismatch)
                 (case (basis:match-judg $basis-judg $cand-judg $th1 $th2 (Env LNil LNil LNil))
                   ((None (BasisMismatchV1 JudgmentModeOrSortMismatch))
                    ((Some $e1)
                     (case (basis:match-ctor $basis-ctor $cand-ctor $th1 $th2 $e1)
                       ((None (BasisMismatchV1 ConstructorSignatureMismatch))
                        ((Some $e2)
                         (case (basis:match-inf-sets $infs1 $infs2 $th1 $th2 $e2)
                           (((Some $e3)
                             (case (basis:match-eq-sets $eqs1 $eqs2 $th1 $th2 $e3)
                               ((None (BasisMismatchV1 AffectedByEquation))
                                ((Some $e4)
                                 (case (basis:match-rew-sets $rews1 $rews2 $th1 $th2 $e4)
                                   ((None (BasisMismatchV1 AffectedByRewrite))
                                    ((Some $e5)
                                     (case (basis:match-all-decls $th1 $th2 $e5)
                                       (((Some (Env $sm $cm $jm)) (BasisMatchV1 $sm $cm $jm))
                                        (None (BasisMismatchV1 UnusedDeclarationMismatch)))))))))))
                            (None (BasisMismatchV1 InferenceMismatch)))))))))))))))

; ---- Structured per-judgment helper-closure matcher -------------------------
; Matches the primary judgment's slice first (ordered or bag), discovering the
; judgment bijection `$jm`, then closes over every basis helper judgment bound
; in `$jm`:
;   - 0-inference basis judgments (open extension ports like `step`, `call`,
;     `apply`) accept arbitrary host clauses.
;   - Defined basis helper judgments match their inferences 1-to-1; if a helper
;     judgment in `$th1` is strictly constructor-headed on arg0 (e.g. `evalK`),
;     orthogonal extension constructors in `$th2` (never wildcards, never
;     overlapping any matched constructor) are allowed.

(= (basis:infs-all-ctor-headed? $th $infs)
   (case $infs
     ((LNil True)
      ((LCons (Inf $_n $ctx $_ps (judgment $_j (LCons $a0 $_ar))) $rest)
        (case (basis:arg0-head-ctor $ctx $th $a0)
          (((Some $_c) (basis:infs-all-ctor-headed? $th $rest))
           (None False))))
      ($_ False))))

(= (basis:infs-all-disjoint-ctors? $used-ctors $th $infs)
   (case $infs
     ((LNil True)
      ((LCons (Inf $_n $ctx $_ps (judgment $_j (LCons $a0 $_ar))) $rest)
        (case (basis:arg0-head-ctor $ctx $th $a0)
          (((Some $c)
            (if (basis:mem $c $used-ctors) False (basis:infs-all-disjoint-ctors? $used-ctors $th $rest)))
           (None False))))
      ($_ False))))

; Match `$infs1` against a subset of `$infs2`, returning ALL `(SubMatch $env $leftover)`
; solutions so orthogonal leftover inferences can be verified disjoint from `$cm`!
(= (basis:try-envs-sub $envs $infs1-rest $infs2-rest $th1 $th2)
   (case $envs
     ((LNil LNil)
      ((LCons $e $more)
        (basis:append
          (basis:match-inf-subset $infs1-rest $infs2-rest $th1 $th2 $e)
          (basis:try-envs-sub $more $infs1-rest $infs2-rest $th1 $th2))))))

(= (basis:try-pair-sub $inf1 $infs1-rest $infs2-all $idx $infs2-scan $th1 $th2 $env)
   (case $infs2-scan
     ((LNil LNil)
      ((LCons $inf2 $more)
        (let* (($envs (basis:match-inf-envs $inf1 $inf2 $th1 $th2 $env))
               ($here (basis:try-envs-sub $envs $infs1-rest (basis:drop-at $idx $infs2-all) $th1 $th2))
               ($later (basis:try-pair-sub $inf1 $infs1-rest $infs2-all (+ $idx 1) $more $th1 $th2 $env)))
          (basis:append $here $later))))))

(= (basis:match-inf-subset $infs1 $infs2 $th1 $th2 $env)
   (case $infs1
     ((LNil (LCons (SubMatch $env $infs2) LNil))
      ((LCons $inf1 $rest1)
        (if (< (basis:len $infs2) (basis:len (LCons $inf1 $rest1)))
            LNil
            (basis:try-pair-sub $inf1 $rest1 $infs2 0 $infs2 $th1 $th2 $env))))))

(= (basis:filter-orthogonal-subs $subs $th2)
   (case $subs
     ((LNil LNil)
      ((LCons (SubMatch (Env $sm $cm $jm) $leftover) $rest)
        (let $more (basis:filter-orthogonal-subs $rest $th2)
          (if (basis:infs-all-disjoint-ctors? (basis:map-vals $cm) $th2 $leftover)
              (LCons (Env $sm $cm $jm) $more)
              $more))))))

(= (basis:match-inf-sets-all $infs1 $infs2 $th1 $th2 $env)
   (case ($infs1 $infs2)
     (((LNil LNil) (LCons $env LNil))
      (((LCons $inf1 $rest1) $ne2)
        (if (== (basis:len (LCons $inf1 $rest1)) (basis:len $ne2))
            (basis:try-pair-sets-all $inf1 $rest1 $ne2 0 $ne2 $th1 $th2 $env)
            LNil))
      ($_ LNil))))

(= (basis:try-envs-sets-all $envs $infs1-rest $infs2-rest $th1 $th2)
   (case $envs
     ((LNil LNil)
      ((LCons $e $more)
        (basis:append
          (basis:match-inf-sets-all $infs1-rest $infs2-rest $th1 $th2 $e)
          (basis:try-envs-sets-all $more $infs1-rest $infs2-rest $th1 $th2))))))

(= (basis:try-pair-sets-all $inf1 $infs1-rest $infs2-all $idx $infs2-scan $th1 $th2 $env)
   (case $infs2-scan
     ((LNil LNil)
      ((LCons $inf2 $more)
        (let* (($envs (basis:match-inf-envs $inf1 $inf2 $th1 $th2 $env))
               ($here (basis:try-envs-sets-all $envs $infs1-rest (basis:drop-at $idx $infs2-all) $th1 $th2))
               ($later (basis:try-pair-sets-all $inf1 $infs1-rest $infs2-all (+ $idx 1) $more $th1 $th2 $env)))
          (basis:append $here $later))))))

(= (basis:match-inf-ordered-all $infs1 $infs2 $th1 $th2 $env)
   (case ($infs1 $infs2)
     (((LNil LNil) (LCons $env LNil))
      (((LCons $inf1 $rest1) (LCons $inf2 $rest2))
        (if (== (basis:len $rest1) (basis:len $rest2))
            (basis:try-envs-ord-all (basis:match-inf-envs $inf1 $inf2 $th1 $th2 $env) $rest1 $rest2 $th1 $th2)
            LNil))
      ($_ LNil))))

(= (basis:try-envs-ord-all $envs $infs1-rest $infs2-rest $th1 $th2)
   (case $envs
     ((LNil LNil)
      ((LCons $e $more)
        (basis:append
          (basis:match-inf-ordered-all $infs1-rest $infs2-rest $th1 $th2 $e)
          (basis:try-envs-ord-all $more $infs1-rest $infs2-rest $th1 $th2))))))

; Find the next basis judgment mapped in `$jm` that has not been verified yet.
(= (basis:next-unseen-judg $jm $seen)
   (case $jm
     ((LNil None)
      ((LCons (Pair $bj $cj) $rest)
        (if (basis:mem $bj $seen)
            (basis:next-unseen-judg $rest $seen)
            (Some (Pair $bj $cj)))))))

(= (basis:close-helper-envs $envs $seen $th1 $th2)
   (case $envs
     ((LNil None)
      ((LCons $env $more)
        (case (basis:close-one-env $env $seen $th1 $th2)
          (((Some $ef) (Some $ef))
           (None (basis:close-helper-envs $more $seen $th1 $th2))))))))

(= (basis:close-one-env (Env $sm $cm $jm) $seen $th1 $th2)
   (case (basis:next-unseen-judg $jm $seen)
     ((None (Some (Env $sm $cm $jm)))
      ((Some (Pair $bj $cj))
        (let* (((ThInfo $_s1 $_t1 $_n1 $_j1 $infs1 $_e1 $_r1) $th1)
               ((ThInfo $_s2 $_t2 $_n2 $_j2 $infs2 $_e2 $_r2) $th2)
               ($b-infs (basis:infs-of-judg $bj $infs1))
               ($c-infs (basis:infs-of-judg $cj $infs2))
               ($seen2 (LCons $bj $seen)))
          (case $b-infs
            ; Open extension port (0 basis inferences, e.g. `step`, `call`, `apply`):
            ; host language may populate `$cj` freely.
            ((LNil (basis:close-one-env (Env $sm $cm $jm) $seen2 $th1 $th2))
             ($_
               (let $next-envs
                    (if (== (basis:len $b-infs) (basis:len $c-infs))
                        (basis:match-inf-sets-all $b-infs $c-infs $th1 $th2 (Env $sm $cm $jm))
                        (if (and (< (basis:len $b-infs) (basis:len $c-infs))
                                 (basis:infs-all-ctor-headed? $th1 $b-infs))
                            (basis:filter-orthogonal-subs
                              (basis:match-inf-subset $b-infs $c-infs $th1 $th2 (Env $sm $cm $jm))
                              $th2)
                            LNil))
                 (basis:close-helper-envs $next-envs $seen2 $th1 $th2))))))))))

; Core slice matcher parameterized by inference-list matching mode (`bag` or `ordered`).
; In `ordered` mode, primary-judgment inferences must match in exact clause order
; while closed helper judgments match up to renaming (and open extension ports
; with 0 basis inferences accept arbitrary host clauses).
(= (basis:match-slice-core $order-mode $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor $extra-cand-ctors $init-env)
   (if (not (and (basis:valid-doc? $basis-doc) (basis:valid-doc? $cand-doc)))
       (BasisMismatchV1 InvalidDocument)
       (let* (($th1 (basis:summarize $basis-doc))
              ($th2 (basis:summarize $cand-doc))
              ((ThInfo $_s1 $_t1 $_n1 $_j1 $infs1 $_e1 $_r1) $th1)
              ((ThInfo $_s2 $_t2 $_n2 $_j2 $infs2 $_e2 $_r2) $th2)
              ($b-prim (basis:infs-of-judg $basis-judg $infs1))
              ($c-prim (basis:slice-infs-ctors $cand-judg (LCons $cand-ctor $extra-cand-ctors) $th2 $infs2)))
         (case (basis:match-judg $basis-judg $cand-judg $th1 $th2 $init-env)
           ((None (BasisMismatchV1 JudgmentModeOrSortMismatch))
            ((Some $e1)
             (case (basis:match-ctor $basis-ctor $cand-ctor $th1 $th2 $e1)
               ((None (BasisMismatchV1 ConstructorSignatureMismatch))
                ((Some $e2)
                 (let* (($p-envs (if (== $order-mode ordered)
                                     (basis:match-inf-ordered-all $b-prim $c-prim $th1 $th2 $e2)
                                     (basis:match-inf-sets-all $b-prim $c-prim $th1 $th2 $e2)))
                        ($res (basis:close-helper-envs $p-envs (LCons $basis-judg LNil) $th1 $th2)))
                   (case $res
                     (((Some $env-final)
                       (case (basis:check-laws-compat $th1 $th2 $env-final $cand-judg $cand-ctor)
                         ((None (let (Env $sm $cm $jm) $env-final (BasisMatchV1 $sm $cm $jm)))
                          ((Some $why) (BasisMismatchV1 $why)))))
                      (None (BasisMismatchV1 (if (== $order-mode ordered) ClauseOrderOrSliceMismatch InferenceSliceMismatch)))))))))))))))

; Constructor-slice match (order-independent bags) with optional initial pinned bijection.
(= (basis:match-slice-pinned $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor $init-env)
   (basis:match-slice-core bag $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor LNil $init-env))

(= (basis:match-slice $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor)
   (basis:match-slice-core bag $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor LNil (Env LNil LNil LNil)))

(= (basis:match-slice-ordered $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor)
   (basis:match-slice-core ordered $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor LNil (Env LNil LNil LNil)))

; Multi-judgment / multi-constructor slice match.
(= (basis:match-slice-closed $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor $extra-cand-ctors $init-env)
   (basis:match-slice-core bag $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor $extra-cand-ctors $init-env))

(= (basis:match-slice-closed-ordered $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor $extra-cand-ctors $init-env)
   (basis:match-slice-core ordered $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor $extra-cand-ctors $init-env))

; Automatic closed slice match: inspects the basis module itself to discover
; whether the basis includes helper constructors on `$basis-judg` (such as
; `Quote` in `Sequence`/`SequenceMany`/`MatchBranches`/`Invoke`), discovers
; referenced candidate constructors automatically (even if renamed!), and
; matches with no manual hints.
(= (basis:auto-extra-ctors $basis-judg $basis-ctor $th1 $cand-judg $cand-ctor $th2)
   (let* (((ThInfo $_s1 $_t1 $_n1 $_j1 $infs1 $_e1 $_r1) $th1)
          ((ThInfo $_s2 $_t2 $_n2 $_j2 $infs2 $_e2 $_r2) $th2)
          ($b-extras (basis:remove-item $basis-ctor (basis:dedup (basis:judg-head-ctors $basis-judg $th1 $infs1)))))
     (case $b-extras
       ((LNil LNil)
        ($_
          (let* (($root (basis:slice-infs $cand-judg $cand-ctor $th2 $infs2))
                 ($closed (basis:close-helpers $cand-judg $root LNil $infs2 $root))
                 ($refs (basis:remove-item $cand-ctor (basis:dedup (basis:infs-referenced-ctors $th2 $closed)))))
            (basis:filter-ctors-with-infs $refs $cand-judg $th2 $infs2)))))))

(= (basis:match-slice-auto $order-mode $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor)
   (if (not (and (basis:valid-doc? $basis-doc) (basis:valid-doc? $cand-doc)))
       (BasisMismatchV1 InvalidDocument)
       (let* (($th1 (basis:summarize $basis-doc))
              ($th2 (basis:summarize $cand-doc))
              ($extras (basis:auto-extra-ctors $basis-judg $basis-ctor $th1 $cand-judg $cand-ctor $th2)))
         (basis:match-slice-core $order-mode $basis-doc $basis-judg $basis-ctor $cand-doc $cand-judg $cand-ctor $extras (Env LNil LNil LNil)))))
