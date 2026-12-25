; Reads MM0 libraries whose proofs are written as text (.mmu files).
;
;   (mm0:source-parser)                a parser compiled from langdef/mm0/MmuSyntax.module
;   (mm0:each-decl PARSER SOURCE DO)   streams SOURCE ((File PATH) or (Lines LINES)) in pieces that end
;                                      at a line end where all parentheses outside of comments are closed,
;                                      parses each unmodified piece with PARSER, normalizes its
;                                      declarations, and calls (DO DECL) in order. Returns done when every
;                                      DO answers true, otherwise what stops it: (Stopped LINE WHY) or
;                                      (NoFile FILE WHY).
;   (mm0:each-parsed PARSER SOURCE DO) the same walk with (DO LINE DECL) for each declaration as it was
;                                      parsed, so that DO sees also whether it is local
;
; Normalized declarations carry their starting line number LINE:
;   (Sort LINE NAME PURE STRICT PROVABLE FREE)
;   (Term LINE NAME BINDERS SORT FREE)
;   (Def LINE NAME BINDERS SORT FREE DUMMIES BODY)
;   (Axiom LINE NAME BINDERS HYPS CONCLUSION)
;   (Theorem LINE NAME BINDERS HYPS CONCLUSION DUMMIES PROOF)
;   (Io LINE KIND)
; Every :let node in a proof receives a fresh integer id for O(1) sharing during derivation building.
!(import! &self "checker_session.metta")
!(import! &self str)
!(import! &self fs)

!(bind! &mm0:line (new-state 0))
!(bind! &mm0:chunk-line (new-state 1))
!(bind! &mm0:depth (new-state 0))
!(bind! &mm0:buf-len (new-state 0))
!(bind! &mm0:buf-space (new-space))
!(bind! &mm0:let-id (new-state 0))

(= (mm0:source-parser) (checker:source-parser "mm0/MmuSyntax.module" "Library" "MmuFile"))

(= (mm0:clear-buf)
   (let* (($_e (checker:empty &mm0:buf-space (BufLine $_i $_l)))
          ($_n (change-state! &mm0:buf-len 0)))
     true))
(= (mm0:push-buf $line)
   (let* (($i (get-state &mm0:buf-len))
          ($_a (add-atom &mm0:buf-space (BufLine $i $line)))
          ($_n (change-state! &mm0:buf-len (+ $i 1))))
     true))
(= (mm0:take-buf $i $n)
   (if (== $i $n) ()
       (let* (((cons $line ()) (collapse (match &mm0:buf-space (BufLine $i $l) $l)))
              ($rest (mm0:take-buf (+ $i 1) $n)))
         (cons $line $rest))))

(= (mm0:each-decl $parser $source $do) (mm0:each-parsed $parser $source (mm0:normalized $do)))
(= (mm0:normalized $do $at $decl) (let $norm (mm0:norm-decl $at $decl) ($do $norm)))
(= (mm0:each-parsed $parser $source $do)
   (let* (($_l (change-state! &mm0:line 0))
          ($_cl (change-state! &mm0:chunk-line 1))
          ($_d (change-state! &mm0:depth 0))
          ($_b (mm0:clear-buf))
          ($_id (change-state! &mm0:let-id 0))
          ($res (checker:each-line $source (mm0:on-line $parser $do))))
     (if (== $res done)
         (let $tail (mm0:flush $parser $do)
           (if (== $tail true) done $tail))
         $res)))

; Line-boundary piece splitter: tracks parentheses outside of "--" line comments solely to find
; balanced top-level cuts without altering or dropping any byte of the text.
(= (mm0:vtab) (str:from-codepoints (11)))
(= (mm0:ff) (str:from-codepoints (12)))
(= (mm0:ws-chars) (str:join "" (" \t\r" (mm0:vtab) (mm0:ff))))
(= (mm0:is-sep $ch)
   (or (== $ch " ") (or (== $ch "\t") (or (== $ch "\r") (or (== $ch "(") (or (== $ch ")")
       (or (== $ch (mm0:vtab)) (== $ch (mm0:ff)))))))))
(= (mm0:strip-comment $line) (mm0:strip-comment-at $line 0 (str:byte-length $line)))
(= (mm0:strip-comment-at $line $from $len)
   (let $sub (if (== $from 0) $line (str:byte-slice $line $from $len))
     (case (str:find $sub "--")
       (((TextNotFound $_text) $line)
        ($rel
         (let $pos (+ $from $rel)
           (if (or (== $pos 0) (mm0:is-sep (str:byte-slice $line (- $pos 1) $pos)))
               (str:byte-slice $line 0 $pos)
               (mm0:strip-comment-at $line (+ $pos 2) $len))))))))
(= (mm0:char-count $ch $s) (- (size-atom (str:split $ch $s)) 1))

(= (mm0:on-line $parser $do $line)
   (let* (($n (+ (get-state &mm0:line) 1))
          ($_n (change-state! &mm0:line $n))
          ($blen (get-state &mm0:buf-len)))
     (if (and (== $blen 0) (== (str:trim-chars (mm0:ws-chars) "both" $line) ""))
         true
         (let* (($_cl (if (== $blen 0) (change-state! &mm0:chunk-line $n) true))
                ($code (mm0:strip-comment $line))
                ($d (+ (get-state &mm0:depth) (- (mm0:char-count "(" $code) (mm0:char-count ")" $code))))
                ($_d (change-state! &mm0:depth $d))
                ($_b (mm0:push-buf $line)))
           (if (<= $d 0) (mm0:flush $parser $do) true)))))

(= (mm0:flush $parser $do)
   (let $blen (get-state &mm0:buf-len)
     (if (== $blen 0) true
         (let* (($at (get-state &mm0:chunk-line))
                ($lines (mm0:take-buf 0 $blen))
                ($_b (mm0:clear-buf))
                ($_d (change-state! &mm0:depth 0))
                ($text (str:join "\n" $lines)))
           (case (checker:read $parser $text $at)
             (((Tree (MmuFileDecls $decls)) (mm0:run-decls $decls $at $do))
              ($why (Stopped ($at) $why))))))))

(= (mm0:run-decls $decls $at $do)
   (case $decls
     ((() true)
      ((cons $decl $more)
       (case ($do $at $decl)
         ((true (mm0:run-decls $more $at $do))
          ($stop $stop)))))))

; ---- AST normalization from MmuSyntax.module trees.
(= (mm0:name $n)
   (case $n
     (((MmuNameId $s) $s) ((MmuNameDash $s) $s) ((MmuNameDashId $s) $s)
      ((MmuNameSort) "sort") ((MmuNameTerm) "term") ((MmuNameAxiom) "axiom")
      ((MmuNameDef) "def") ((MmuNameTheorem) "theorem") ((MmuNamePub) "pub")
      ((MmuNameLocal) "local") ((MmuNameInput) "input") ((MmuNameOutput) "output")
      ((MmuNameString) "string") ((MmuNamePure) "pure") ((MmuNameStrict) "strict")
      ((MmuNameProvable) "provable") ((MmuNameFree) "free"))))
(= (mm0:names $xs)
   (case $xs
     ((() ())
      ((cons $x $more) (let* (($a (mm0:name $x)) ($r (mm0:names $more))) (cons $a $r))))))

(= (mm0:norm-binder (MmuBinding $x $s $d))
   (case $d
     (((MmuBound) (Bound (mm0:name $x) (mm0:name $s)))
      ((MmuRegular $ds) (Reg (mm0:name $x) (mm0:name $s) (mm0:names $ds))))))
(= (mm0:norm-binders $bs)
   (case $bs
     ((() ())
      ((cons $b $more) (let* (($a (mm0:norm-binder $b)) ($r (mm0:norm-binders $more))) (cons $a $r))))))

(= (mm0:norm-dummy (MmuDummyVar $x $s)) (Bound (mm0:name $x) (mm0:name $s)))
(= (mm0:norm-dummies $ds)
   (case $ds
     ((() ())
      ((cons $d $more) (let* (($a (mm0:norm-dummy $d)) ($r (mm0:norm-dummies $more))) (cons $a $r))))))

(= (mm0:norm-expr $e)
   (case $e
     (((MmuVar $x) (Var (mm0:name $x)))
      ((MmuApp $h $es) (App (mm0:name $h) (mm0:norm-exprs $es))))))
(= (mm0:norm-exprs $es)
   (case $es
     ((() ())
      ((cons $e $more) (let* (($a (mm0:norm-expr $e)) ($r (mm0:norm-exprs $more))) (cons $a $r))))))

(= (mm0:norm-hyp (MmuHypothesis $h $e)) ((mm0:name $h) (mm0:norm-expr $e)))
(= (mm0:norm-hyps $hs)
   (case $hs
     ((() ())
      ((cons $h $more) (let* (($a (mm0:norm-hyp $h)) ($r (mm0:norm-hyps $more))) (cons $a $r))))))
(= (mm0:axiom-hyps $es $i)
   (case $es
     ((() ())
      ((cons $e $more)
       (let* (($hn (str:concat "h" (str:number->string $i)))
              ($a (mm0:norm-expr $e))
              ($r (mm0:axiom-hyps $more (+ $i 1))))
         (cons ($hn $a) $r))))))

(= (mm0:norm-conv $c)
   (case $c
     (((MmuConvVar $x) (CVar (mm0:name $x)))
      ((MmuConvSym $inner) (CSym (mm0:norm-conv $inner)))
      ((MmuConvUnfold $t $es $ds $inner)
       (CUnfold (mm0:name $t) (mm0:norm-exprs $es) (mm0:names $ds) (mm0:norm-conv $inner)))
      ((MmuConvApp $t $cs) (CApp (mm0:name $t) (mm0:norm-convs $cs))))))
(= (mm0:norm-convs $cs)
   (case $cs
     ((() ())
      ((cons $c $more) (let* (($a (mm0:norm-conv $c)) ($r (mm0:norm-convs $more))) (cons $a $r))))))

(= (mm0:next-let-id)
   (let* (($n (+ (get-state &mm0:let-id) 1)) ($_ (change-state! &mm0:let-id $n))) $n))
(= (mm0:norm-proof $p)
   (case $p
     (((MmuSorry) Sorry)
      ((MmuHypRef $h) (Hyp (mm0:name $h)))
      ((MmuConvProof $e $c $sub)
       (Conv (mm0:norm-expr $e) (mm0:norm-conv $c) (mm0:norm-proof $sub)))
      ((MmuLetProof $x $p1 $p2)
       (let* (($id (mm0:next-let-id)) ($v (mm0:norm-proof $p1)) ($b (mm0:norm-proof $p2)))
         (Let $id (mm0:name $x) $v $b)))
      ((MmuThmProof $t $es $ps)
       (Cite (mm0:name $t) (mm0:norm-exprs $es) (mm0:norm-proofs $ps))))))
(= (mm0:norm-proofs $ps)
   (case $ps
     ((() ())
      ((cons $p $more) (let* (($a (mm0:norm-proof $p)) ($r (mm0:norm-proofs $more))) (cons $a $r))))))

(= (mm0:is-pure (MmuIsPure)) true)
(= (mm0:is-pure (MmuNotPure)) false)
(= (mm0:is-strict (MmuIsStrict)) true)
(= (mm0:is-strict (MmuNotStrict)) false)
(= (mm0:is-provable (MmuIsProvable)) true)
(= (mm0:is-provable (MmuNotProvable)) false)
(= (mm0:is-free (MmuIsFree)) true)
(= (mm0:is-free (MmuNotFree)) false)

(= (mm0:norm-decl $at $decl)
   (case $decl
     (((MmuSort $x $p $s $pr $f)
       (Sort $at (mm0:name $x) (mm0:is-pure $p) (mm0:is-strict $s) (mm0:is-provable $pr) (mm0:is-free $f)))
      ((MmuTerm $x $bs (MmuType $s $fs))
       (Term $at (mm0:name $x) (mm0:norm-binders $bs) (mm0:name $s) (mm0:names $fs)))
      ((MmuAxiom $x $bs $hs $c)
       (Axiom $at (mm0:name $x) (mm0:norm-binders $bs) (mm0:axiom-hyps $hs 0) (mm0:norm-expr $c)))
      ((MmuPlain $d) (mm0:norm-decl2 $at $d))
      ((MmuPub $d) (mm0:norm-decl2 $at $d))
      ((MmuLocal $d) (mm0:norm-decl2 $at $d))
      ((MmuInput) (Io $at input))
      ((MmuOutput) (Io $at output)))))
(= (mm0:norm-decl2 $at $decl)
   (case $decl
     (((MmuDef $x $bs (MmuType $s $fs) $ds $b)
       (Def $at (mm0:name $x) (mm0:norm-binders $bs) (mm0:name $s) (mm0:names $fs) (mm0:norm-dummies $ds) (mm0:norm-expr $b)))
      ((MmuTheorem $x $bs $hs $c $ds $p)
       (Theorem $at (mm0:name $x) (mm0:norm-binders $bs) (mm0:norm-hyps $hs) (mm0:norm-expr $c) (mm0:norm-dummies $ds) (mm0:norm-proof $p))))))
