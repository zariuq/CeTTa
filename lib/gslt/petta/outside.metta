; What a live PeTTa run answers for the open judgments of langdef/basis/PeTTa.module.
;
; Import this file beside the equations produced by
;   (gslt:to-metta "language" petta "langdef/basis/PeTTa.module" "PeTTa" LNil)
; and a program's equations from (gslt:asked-program $definition $text).
; Call (outside:use $definition) or (outside:use-program $definition $text) to
; share an already-loaded definition and program vocabulary; otherwise the
; PeTTa definition is loaded lazily on first use.

!(import! &self (library gslt_programs))

!(bind! &outside-definition (new-state none))
!(bind! &outside-program-words (new-state none))
!(bind! &outside-stopped (new-state none))
!(bind! &outside-halted (new-state False))
!(bind! &outside-lam-seq (new-state 0))
!(bind! &outside-space-seq (new-state 0))
!(bind! &outside-answers (new-state ()))
!(bind! &outside-vocab (new-space))
!(bind! &outside-spaces (new-space))
!(bind! &outside-states (new-space))
!(bind! &outside-tx (new-space))

; ---- definition and vocabulary setup ----

(= (outside:clear-space $sp)
   (let $_ (collapse (let $a (get-atoms $sp) (remove-atom $sp $a))) True))

(= (outside:seed-vocab LNil) True)
(= (outside:seed-vocab (LCons ($word $ctor) $rest))
   (let* (($_ (add-atom &outside-vocab (word-ctor $word $ctor)))
          ($_2 (outside:seed-vocab $rest)))
     True))

(= (outside:use $definition)
   (let* (($_ (change-state! &outside-definition (some $definition)))
          ($_2 (outside:clear-space &outside-vocab))
          ((Unfoldable $env $table $labels (Host $words $own $same)) $definition)
          ($_3 (outside:seed-vocab $words))
          ($_4 (change-state! &outside-program-words (some (Words LNil $labels (Host $words $own $same))))))
     True))

(= (outside:use-program $definition $program-text)
   (let* (($_ (outside:use $definition))
          ((Unfoldable $env $table $labels $host) $definition)
          ($words
           (case (program:read $program-text)
             (((Read $forms) (Words (program:functions-of $host $forms) $labels $host))
              ($_1 (Words LNil $labels $host)))))
          ($_2 (change-state! &outside-program-words (some $words))))
     True))

(= (outside:definition)
   (case (get-state &outside-definition)
     (((some $d) $d)
      (none
       (let* (($path (str:concat (system:runtime-root) "/langdef/basis/PeTTa.module"))
              ($d (gslt:definition-of $path "PeTTa" LNil))
              ($_ (outside:use $d)))
         $d)))))

(= (outside:program-words)
   (case (get-state &outside-program-words)
     (((some $w) $w)
      (none
       (let* (($d (outside:definition))
              ((Unfoldable $env $table $labels $host) $d)
              ($w (Words LNil $labels $host))
              ($_ (change-state! &outside-program-words (some $w))))
         $w)))))

(= (outside:reset)
   (let* (($_1 (collapse (match &outside-spaces (space $k $sp) (outside:clear-space $sp))))
          ($_2 (outside:clear-space &outside-spaces))
          ($_3 (outside:clear-space &outside-states))
          ($_4 (outside:clear-space &outside-tx))
          ($_5 (change-state! &outside-stopped none))
          ($_6 (change-state! &outside-halted False))
          ($_7 (change-state! &outside-lam-seq 0))
          ($_7b (change-state! &outside-space-seq 0))
          ($_8 (change-state! &outside-answers ())))
     True))

; ---- conversions between definition Terms and live host values ----

(= (outside:digits-to-int ("Zero")) 0)
(= (outside:digits-to-int ("Even" $more)) (* 2 (outside:digits-to-int $more)))
(= (outside:digits-to-int ("Odd" $more)) (+ 1 (* 2 (outside:digits-to-int $more))))

(= (outside:z-to-int ("zZero")) 0)
(= (outside:z-to-int ("zPos" $d)) (outside:digits-to-int $d))
(= (outside:z-to-int ("zNeg" $d)) (- 0 (outside:digits-to-int $d)))

(= (outside:int-to-digits $n)
   (if (== $n 0) ("Zero")
       (let $last (% $n 2)
         (if (== $last 0)
             ("Even" (outside:int-to-digits (/ $n 2)))
             ("Odd" (outside:int-to-digits (/ (- $n 1) 2)))))))

(= (outside:int-to-z $n)
   (if (== $n 0) ("zZero")
       (if (> $n 0)
           ("zPos" (outside:int-to-digits $n))
           ("zNeg" (outside:int-to-digits (- 0 $n))))))

(= (outside:f-to-num ("fZero")) 0.0)
(= (outside:f-to-num ("fNegZero")) -0.0)
(= (outside:f-to-num ("fPosInf")) inf)
(= (outside:f-to-num ("fNegInf")) -inf)
(= (outside:f-to-num ("fNaN")) nan)
(= (outside:f-to-num ("fFinite" $sign $digits $exp))
   (let* (($m (outside:digits-to-int $digits))
          ($e (outside:z-to-int $exp))
          ($mag (* $m (pow-math 2.0 $e))))
     (if (== $sign ("fMinus")) (- 0.0 $mag) $mag)))

(= (outside:ctor-to-word $ctor)
   (let $_ (outside:definition)
     (case (collapse (match &outside-vocab (word-ctor $word $ctor) $word))
       ((($w) (some $w))
        (($w $_rest) (some $w))
        ($_1 none)))))

(= (outside:word-to-ctor $word)
   (let $_ (outside:definition)
     (case (collapse (match &outside-vocab (word-ctor $word $ctor) $ctor))
       ((($c) (some $c))
        (($c $_rest) (some $c))
        ($_1 none)))))

(= (outside:termlist-to-host ("Nil")) ())
(= (outside:termlist-to-host ("Cons" $h $t))
   (let* (($hh (outside:to-host $h))
          ($ht (outside:termlist-to-host $t)))
     (cons-atom $hh $ht)))

(= (outside:symbol-text-to-host $s)
   (if (and (str:starts-with $s "\"") (str:ends-with $s "\""))
       (parse $s)
       (atom_concat $s "")))

(= (outside:to-host $t)
   (if (is-var $t) $t
       (case $t
         ((("True") True)
          (("False") False)
          (("Lit" ("Int" $z)) (outside:z-to-int $z))
          (("Lit" ("Float" $f)) (outside:f-to-num $f))
          (("Lit" ("Str" $s)) $s)
          (("Lit" ("Symbol" $s)) (outside:symbol-text-to-host $s))
          (("Lit" ($ctor))
           (case (outside:ctor-to-word $ctor)
             (((some $w) (atom_concat $w ""))
              (none (atom_concat $ctor "")))))
          (("Expr" $xs) (outside:termlist-to-host $xs))
          (("Partial" $f $gs) (partial (outside:to-host $f) (outside:termlist-to-host $gs)))
          (("Guarded" $fn $_rs) (outside:to-host $fn))
          (("Closure" $name $n $lam) (closure $name))
          ($other $other)))))

(= (outside:to-host-text $t)
   (if (is-var $t) (repr $t)
       (case $t
         ((("Lit" ("Float" ("fPosInf"))) "inf")
          (("Lit" ("Float" ("fNegInf"))) "-inf")
          (("Lit" ("Float" ("fNaN"))) "nan")
          (("Lit" ("Str" $s)) (repr $s))
          (("Closure" $name $n $lam) (gslt:format "(closure {})" $name))
          (("Guarded" $fn $_rs) (outside:to-host-text $fn))
          ($_ (repr (outside:to-host $t)))))))

(= (outside:list-to-def $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs)
         ("Cons" (outside:to-def $h) (outside:list-to-def $t)))))

(= (outside:to-def $v)
   (if (is-var $v) $v
       (if (== $v ()) ("Expr" ("Nil"))
           (let $mt (get-metatype $v)
             (if (== $mt Expression)
                 ("Expr" (outside:list-to-def $v))
                 (if (== $mt Grounded)
                     (let $ty (get-type $v)
                       (if (== $ty Bool)
                           (if $v ("True") ("False"))
                           (if (== $ty String)
                               ("Lit" ("Str" $v))
                               (if (== $ty Number)
                                   (let $s (repr $v)
                                     (if (program:integer? $s)
                                         ("Lit" ("Int" (outside:int-to-z $v)))
                                         (gslt:as-definition-has (outside:definition) $v)))
                                   (let $s (repr $v)
                                     (case (outside:word-to-ctor $s)
                                       (((some $ctor) ("Lit" ($ctor)))
                                        (none ("Lit" ("Symbol" $s))))))))))
                     (let $s (repr $v)
                       (case (outside:word-to-ctor $s)
                         (((some $ctor) ("Lit" ($ctor)))
                          (none ("Lit" ("Symbol" $s))))))))))))

; ---- isolated step-by-step spaces, states, and transactions ----

(= (outside:term-key $t) (repr $t))

(= (outside:find-space $space)
   (let $k (outside:term-key $space)
     (case (collapse (match &outside-spaces (space $k $sp) $sp))
       ((($sp) (some $sp))
        (($sp $_rest) (some $sp))
        ($_1 none)))))

(= (outside:ensure-space $space)
   (case (outside:find-space $space)
     (((some $sp) $sp)
      (none
       (let* (($k (outside:term-key $space))
              ($sp (str:string->symbol (str:concat "&outside-sp-" (system:uuid4-hex))))
              ($_ (add-atom &outside-spaces (space $k $sp))))
         $sp)))))

(= (outside:seed-self $atom)
   (let* (($sp (outside:ensure-space ("Lit" ("Symbol" "&self"))))
          ($def-atom (outside:to-def $atom)))
     (add-atom $sp $def-atom)))

(= (outside:bind-space $name-sym)
   (let* (($s (outside:to-def $name-sym))
          ($sp (outside:ensure-space $s)))
     (outside:clear-space $sp)))

(= (outside:valid-state-atom? $x)
   (if (is-var $x) False
       (case $x
         ((("True") True)
          (("False") True)
          (("Expr" ("Nil")) True)
          (("Expr" ("Cons" $_1 $_2)) False)
          (("Partial" $_1 $_2) False)
          (("Guarded" $_1 $_2) False)
          (("Closure" $_1 $_2 $_3) False)
          (("Lit" ("Int" $_)) False)
          (("Lit" ("Float" $_)) False)
          (("Lit" ("Str" $_)) False)
          (("Lit" $_) True)
          ($_ False)))))

(= (outside:find-state $name)
   (let $k (outside:term-key $name)
     (case (collapse (match &outside-states (state $k $cell) $cell))
       ((($c) (some $c))
        (($c $_rest) (some $c))
        ($_1 none)))))

(= (outside:bind-state $name-sym $val-def)
   (let* (($name (outside:to-def $name-sym))
          ($k (outside:term-key $name)))
     (case (outside:find-state $name)
       (((some $cell) (let $_ (change-state! $cell $val-def) True))
        (none
         (let* (($cell (str:string->symbol (str:concat "&outside-st-" (system:uuid4-hex))))
                ($_1 (change-state! $cell $val-def))
                ($_2 (add-atom &outside-states (state $k $cell))))
           True))))))

(= (outside:readd-atoms $sp $atoms)
   (if (== $atoms ()) True
       (let* ((($h $t) (decons-atom $atoms))
              ($_ (add-atom $sp $h)))
         (outside:readd-atoms $sp $t))))

; ---- spaces (SpacesOf) ----

(= (outside:space-type-error $space)
   (let $hole $any
     ("Expr" ("Cons" ("Lit" ("Symbol" "Error"))
              ("Cons" ("Expr" ("Cons" ("Lit" ("Symbol" "type_error"))
                               ("Cons" ("Lit" ("Symbol" "atom"))
                                ("Cons" $space ("Nil")))))
               ("Cons" ("Expr" ("Cons" ("Lit" ("Symbol" "context"))
                                ("Cons" ("Expr" ("Cons" ("Lit" ("Symbol" ":"))
                                                 ("Cons" ("Lit" ("Symbol" "system"))
                                                  ("Cons" ("Expr" ("Cons" (outside:to-def /)
                                                                   ("Cons" ("Lit" ("Symbol" "=.."))
                                                                    ("Cons" ("Lit" ("Int" ("zPos" ("Even" ("Odd" ("Zero"))))))
                                                                     ("Nil")))))
                                                   ("Nil")))))
                                 ("Cons" $hole ("Nil")))))
                ("Nil")))))))

(= (outside:typed-space? $space)
   (let $k (outside:term-key $space)
     (not (== (collapse (match &outside-spaces (typed-space $k) True)) ()))))

(= (language:holds $space)
   (if (and (not (is-var $space)) (not (outside:valid-state-atom? $space)))
       (language:stop (outside:space-type-error $space))
       (case (outside:find-space $space)
         (((some $sp)
           (if (outside:typed-space? $space)
               (outside:to-def (copy_term (get-atoms $sp)))
               (copy_term (get-atoms $sp))))
          (none (empty))))))

(= (outside:instantiation-error)
   (let $hole $any
     ("Expr" ("Cons" ("Lit" ("Symbol" "Error"))
              ("Cons" ("Lit" ("Symbol" "instantiation_error"))
               ("Cons" $hole ("Nil")))))))

(= (outside:unbound-equation-head? $space $atom)
   (if (== $space ("Lit" ("Symbol" "&self")))
       (case $atom
         ((("Expr" ("Cons" ("Lit" ("Unify")) ("Cons" $h ("Cons" $_b ("Nil"))))) (is-var $h))
          (("Expr" ("Cons" ("Lit" ("Symbol" "=")) ("Cons" $h ("Cons" $_b ("Nil"))))) (is-var $h))
          ($_ False)))
       False))

(= (language:added $space $atom)
   (if (is-var $atom)
       (language:stop (outside:instantiation-error))
       (let $sp (outside:ensure-space $space)
         (if (outside:typed-space? $space)
             (let $ha (outside:to-host $atom)
               (let $_ (add-atom $sp $ha) True))
             (add-atom $sp $atom)))))

(= (language:removed $space $atom)
   (if (or (is-var $atom) (outside:unbound-equation-head? $space $atom))
       (language:stop (outside:instantiation-error))
       (case (outside:find-space $space)
         (((some $sp)
           (if (outside:typed-space? $space)
               (let $ha (outside:to-host $atom)
                 (if (remove-atom $sp $ha) ("True") ("False")))
               (if (remove-atom $sp $atom) ("True") ("False"))))
          (none ("False"))))))

(= (outside:next-free-space-name)
   (let* (($k (+ (get-state &outside-space-seq) 1))
          ($_ (change-state! &outside-space-seq $k))
          ($cand ("Lit" ("Symbol" (str:concat "&space(" (str:concat (repr $k) ")"))))))
     (case (outside:find-space $cand)
       (((some $_sp) (outside:next-free-space-name))
        (none $cand)))))

(= (language:freshSpace ("Nil"))
   (let* (($s (outside:next-free-space-name))
          ($_ (outside:ensure-space $s)))
     $s))

(= (language:freshSpace ("Cons" $k $rest))
   (let* (($hopts (outside:termlist-to-host ("Cons" $k $rest)))
          ($sp (case $hopts
                 ((($a) (new-space $a))
                  (($a $b) (new-space $a $b))
                  (($a $b $c) (new-space $a $b $c)))))
          ($name (outside:next-free-space-name))
          ($registryKey (outside:term-key $name))
          ($_1 (add-atom &outside-spaces (space $registryKey $sp)))
          ($_2 (add-atom &outside-spaces (typed-space $registryKey))))
     $name))

; ---- typed spaces (TypedSpacesAllOf) ----

(= (language:spaceLen $space)
   (case (outside:find-space $space)
     (((some $sp) (outside:int-to-z (space-len $sp)))
      (none (empty)))))

(= (language:spaceCleared $space)
   (case (outside:find-space $space)
     (((some $sp) (outside:clear-space $sp))
      (none True))))

(= (outside:register-derived-space $sp $typed)
   (let* (($name (outside:next-free-space-name))
          ($k (outside:term-key $name))
          ($_1 (add-atom &outside-spaces (space $k $sp)))
          ($_2 (if $typed (add-atom &outside-spaces (typed-space $k)) True)))
     $name))

(= (language:spaceUnion $a $b)
   (case ((outside:find-space $a) (outside:find-space $b))
     ((((some $spA) (some $spB))
       (outside:register-derived-space (space-union $spA $spB)
         (or (outside:typed-space? $a) (outside:typed-space? $b))))
      ($_ (empty)))))

(= (language:spaceIntersection $a $b)
   (case ((outside:find-space $a) (outside:find-space $b))
     ((((some $spA) (some $spB))
       (outside:register-derived-space (space-intersection $spA $spB)
         (or (outside:typed-space? $a) (outside:typed-space? $b))))
      ($_ (empty)))))

(= (language:spaceMapShape $space)
   (case (outside:find-space $space)
     (((some $sp)
       (case (space:map:shape $sp)
         (((MapShape $_id $ks)
           ("Expr" ("Cons" ("Lit" ("Symbol" "MapShape")) ("Cons" (outside:to-def $ks) ("Nil")))))
          ($other (outside:to-def $other)))))
      (none (empty)))))

(= (outside:seq-res $op-name $res)
   (if (and (== (get-metatype $res) Expression) (== (car-atom $res) $op-name))
       ("SeqWrongKind")
       ("SeqVal" (outside:to-def $res))))

(= (language:seqPop $k $space)
   (case (outside:find-space $space)
     (((some $sp)
       (case $k
         ((("KindStack")    (outside:seq-res space:stack:pop    (space:stack:pop $sp)))
          (("KindQueue")    (outside:seq-res space:queue:pop    (space:queue:pop $sp)))
          (("KindPriority") (outside:seq-res space:priority:pop (space:priority:pop $sp))))))
      (none (empty)))))

(= (language:seqPeek $k $space)
   (case (outside:find-space $space)
     (((some $sp)
       (case $k
         ((("KindStack")    (outside:seq-res space:stack:peek    (space:stack:peek $sp)))
          (("KindQueue")    (outside:seq-res space:queue:peek    (space:queue:peek $sp)))
          (("KindPriority") (outside:seq-res space:priority:peek (space:priority:peek $sp))))))
      (none (empty)))))

(= (language:seqGet $k $space $z)
   (case (outside:find-space $space)
     (((some $sp)
       (let $i (outside:z-to-int $z)
         (case $k
           ((("KindStack")    (outside:seq-res space:stack:get    (space:stack:get $sp $i)))
            (("KindQueue")    (outside:seq-res space:queue:get    (space:queue:get $sp $i)))
            (("KindPriority") (outside:seq-res space:priority:get (space:priority:get $sp $i)))))))
      (none (empty)))))

(= (language:seqTruncate $k $space $z)
   (case (outside:find-space $space)
     (((some $sp)
       (let $i (outside:z-to-int $z)
         (case $k
           ((("KindStack")    (outside:seq-res space:stack:truncate    (space:stack:truncate $sp $i)))
            (("KindQueue")    (outside:seq-res space:queue:truncate    (space:queue:truncate $sp $i)))
            (("KindPriority") (outside:seq-res space:priority:truncate (space:priority:truncate $sp $i)))))))
      (none (empty)))))

; ---- bind! (BindStateOf) ----

(= (language:isNewStateSym ("Lit" ("Symbol" "new-state"))) True)
(= (language:isNewStateSym $_) (empty))

; ---- transactions (TransactionOf) ----
; PeTTa transactions roll back space mutations on abort; non-backtrackable
; state cells (`change-state!` / `nb_setval`) persist across transaction abort.

(= (language:txOpened ("Nil"))
   (let* (($tok ("Lit" ("Symbol" (str:concat "tx-" (system:uuid4-hex)))))
          ($_1 (collapse (match &outside-spaces (space $k $sp)
                           (let $as (collapse (get-atoms $sp))
                             (add-atom &outside-tx (tx-space $tok $k $sp $as)))))))
     $tok))

(= (language:txCommitted $tok)
   (let $_1 (collapse (match &outside-tx (tx-space $tok $k $sp $as)
                        (remove-atom &outside-tx (tx-space $tok $k $sp $as))))
     True))

(= (language:txAborted $tok)
   (let* (($_1 (collapse (match &outside-spaces (space $k $sp)
                           (let $_c (outside:clear-space $sp)
                             (case (collapse (match &outside-tx (tx-space $tok $k $sp $as) $as))
                               ((($saved) (outside:readd-atoms $sp $saved))
                                (() (remove-atom &outside-spaces (space $k $sp)))
                                ($_other True)))))))
          ($_2 (language:txCommitted $tok)))
     True))

; ---- mutable state (StateOf) ----

(= (language:stateRead $name)
   (if (outside:valid-state-atom? $name)
       (case (outside:find-state $name)
         (((some $cell) (get-state $cell))
          (none (empty))))
       (empty)))

(= (language:stateChanged $name $val)
   (if (outside:valid-state-atom? $name)
       (case (outside:find-state $name)
         (((some $cell) (let $_ (change-state! $cell $val) True))
          (none
           (let* (($k (outside:term-key $name))
                  ($cell (str:string->symbol (str:concat "&outside-st-" (system:uuid4-hex))))
                  ($_1 (change-state! $cell $val))
                  ($_2 (add-atom &outside-states (state $k $cell))))
             True))))
       (empty)))

; ---- unknowns, alpha-matching, and integer constraints (Unknowns / UnknownsExt) ----

(= (language:unknown ("Nil")) $any)

(= (language:isUnknown $x)
   (if (is-var $x) True (empty)))

(= (language:clpIsUnknown $x)
   (if (is-var $x) True (empty)))

(= (language:alphaMatch $p $x)
   (if (is-var $p)
       (if (is-var $x) (let $p $x True) (empty))
       (let $p $x True)))

(= (language:clpBin $op $a $b)
   (let* (($ha (outside:to-host $a))
          ($hb (outside:to-host $b))
          ($res
           (case $op
             ((("OpClpPlus") (#+ $ha $hb))
              (("OpClpMinus") (#- $ha $hb))
              (("OpClpTimes") (#* $ha $hb))
              (("OpClpDiv") (#div $ha $hb))
              (("OpClpTruncDiv") (#// $ha $hb))
              (("OpClpMod") (#mod $ha $hb))
              (("OpClpMin") (#min $ha $hb))
              (("OpClpMax") (#max $ha $hb))
              (("OpClpLt") (#< $ha $hb))
              (("OpClpGt") (#> $ha $hb))
              (("OpClpEq") (#= $ha $hb))
              (("OpClpNeq") (#\= $ha $hb))
              ($_ (empty))))))
     (outside:to-def $res)))

; ---- lambdas (LambdaOf) ----

(= (language:made ("Nil"))
   (let* (($k (+ (get-state &outside-lam-seq) 1))
          ($_ (change-state! &outside-lam-seq $k)))
     (str:concat "lambda_" (repr $k))))

; ---- runtime eval (EvaluationOf) ----

(= (outside:special-head? $h)
   (if (is-var $h) False
       (case $h
         ((("Lit" ("Symbol" $s))
           (case $s
             (("if" True) ("let" True) ("let*" True) ("chain" True)
              ("case" True) ("switch" True) ("match" True)
              ("add-atom" True) ("add-atoms" True) ("add-atom-nodup" True) ("remove-atom" True)
              ("superpose" True) ("collapse" True) ("once" True) ("empty" True)
              ("progn" True) ("prog1" True) ("eval" True) ("transaction" True)
              ("catch" True) ("foldall" True) ("forall" True) ("hyperpose" True)
              ("with_mutex" True) ("sealed" True) ("|->" True)
              ("unique" True) ("union" True) ("intersection" True) ("subtraction" True)
              ("alpha-unique" True) ("trace!" True) ("unify" True)
              ("evalc" True) ("eval-in" True) ("get-type-space" True)
              ("collect" True) ("reify" True) ("select" True)
              ("map-atom" True) ("filter-atom" True) ("foldl-atom" True)
              ($_1 False))))
          ($_2 False)))))

(= (outside:program-list ("Nil")) ("Nil"))
(= (outside:program-list ("Cons" $h $t))
   ("Cons" (language:program $h) (outside:program-list $t)))

(= (outside:program-via-reader $u)
   (let* (($src (outside:to-host-text $u))
          ($words (outside:program-words)))
     (case (program:read $src)
       (((Read (LCons $form LNil))
         (let $body (program:body $words LNil $form)
           (case (program:wrong (LCons $body LNil))
             (((some $_bad) (empty))
              (none (parse (gslt:transform-text (program:nameless $body))))))))
        ($_1 (empty))))))

(= (language:program $u)
   (if (is-var $u) ("Quote" $u)
       (case $u
         ((("True") $u)
          (("False") $u)
          (("Lit" $_) $u)
          (("Closure" $n $a $b) $u)
          (("Partial" $f $gs) ("Quote" $u))
          (("Guarded" $fn $rs) ("Quote" $u))
          (("Expr" ("Nil")) $u)
          (("Expr" ("Cons" ("Lit" ("Symbol" "quote")) ("Cons" $x ("Nil"))))
           ("Quote" $x))
          (("Expr" ("Cons" $h $args))
           (if (outside:special-head? $h)
               (outside:program-via-reader $u)
               ("Expr" ("Cons" (language:program $h) (outside:program-list $args)))))
          ($_ (outside:program-via-reader $u))))))

; ---- errors and catch (WrongBaseOf / Errors) ----

(= (language:errSym ("TagError")) ("Lit" ("Symbol" "Error")))
(= (language:errSym ("TagContext")) ("Lit" ("Symbol" "context")))
(= (language:errSym ("TagColon")) ("Lit" ("Symbol" ":")))
(= (language:errSym ("TagSystem")) ("Lit" ("Symbol" "system")))
(= (language:errSym ("TagTypeError")) ("Lit" ("Symbol" "type_error")))
(= (language:errSym ("TagEvalError")) ("Lit" ("Symbol" "evaluation_error")))
(= (language:errSym ("TagExistError")) ("Lit" ("Symbol" "existence_error")))
(= (language:errSym ("TagEvaluable")) ("Lit" ("Symbol" "evaluable")))
(= (language:errSym ("TagInteger")) ("Lit" ("Symbol" "integer")))
(= (language:errSym ("TagList")) ("Lit" ("Symbol" "list")))
(= (language:errSym ("TagAtom")) ("Lit" ("Symbol" "atom")))
(= (language:errSym ("TagVariable")) ("Lit" ("Symbol" "variable")))
(= (language:errSym ("TagZeroDiv")) ("Lit" ("Symbol" "zero_divisor")))
(= (language:errSym ("TagUndefined")) ("Lit" ("Symbol" "undefined")))
(= (language:errSym ("TagSlash")) (outside:to-def /))
(= (language:errSym ("TagMod")) ("Lit" ("Symbol" "mod")))
(= (language:errSym ("TagPow")) ("Lit" ("Symbol" "**")))
(= (language:errSym ("TagNumMin")) ("Lit" ("Symbol" "num_min")))
(= (language:errSym ("TagNumMax")) ("Lit" ("Symbol" "num_max")))
(= (language:errSym ("TagNbGetval")) ("Lit" ("Symbol" "nb_getval")))
(= (language:errSym ("TagNbSetval")) ("Lit" ("Symbol" "nb_setval")))
(= (language:errSym ("TagFloatOvf")) ("Lit" ("Symbol" "float_overflow")))

(= (language:stop $err)
   (let* (($_ (change-state! &outside-stopped (some $err)))
          ($_2 (/ 1 0)))
     (empty)))

(= (outside:arity-to-int ("NoMore")) 0)
(= (outside:arity-to-int ("Operand" $n)) (+ 1 (outside:arity-to-int $n)))

(= (outside:termlist-len ("Nil")) 0)
(= (outside:termlist-len ("Cons" $_ $t)) (+ 1 (outside:termlist-len $t)))

(= (outside:fn-name-for-excess $f)
   (case $f
     ((("Closure" $name $_n $_lam) (atom_concat $name ""))
      (("Guarded" $fn $_rs) (outside:fn-name-for-excess $fn))
      ($_ (outside:to-host $f)))))

(= (language:excess $f $us)
   (let* (($fname (outside:fn-name-for-excess $f))
          ($arities (sort (collapse (let $a (language:arity-normal $f) (outside:arity-to-int $a)))))
          ($got (outside:termlist-len $us))
          ($err (outside:to-def (Error (domain_error (function_input_arities $fname $arities) $got) none))))
     (language:stop $err)))

; A call whose function only a run gives. An unbound variable in head position
; builds an inert data expression without unifying against function arities.
; Too many operands for a known function are an error of the call. An error
; inside of it takes away the answer it happens in and no other one, and CeTTa
; does the same for a call through a variable.
(= (language:quietly $f $us)
   (if (is-var $f) ("Expr" ("Cons" $f $us))
       (if (outside:too-many? $f $us) (language:excess $f $us)
           (let* (($before (get-state &outside-stopped)) ($call language:apply-normal))
             (case ($call $f $us)
               ((Empty (let $_ (change-state! &outside-stopped $before) (empty)))
                ($v (let $_1 (change-state! &outside-stopped $before) $v))))))))
; Whether it takes operands, and never as many as these.
(= (outside:too-many? $f $us)
   (let* (($got (outside:termlist-len $us)) ($arities (collapse (let $a (language:arity-normal $f) (outside:arity-to-int $a)))))
     (and (not (== $arities ())) (outside:all-less? $arities $got))))
(= (outside:all-less? $counts $n)
   (if (== $counts ()) True (and (< (car-atom $counts) $n) (outside:all-less? (cdr-atom $counts) $n))))

(= (language:attempted $term)
   (let* (($prev (get-state &outside-stopped))
          ($_ (change-state! &outside-stopped none))
          ($res (catch (let $v (language:value-normal $term) ("Answered" $v)))))
     (case $res
       ((("Answered" $v) ("Answered" $v))
        ($host-err
         (let* (($stopped (get-state &outside-stopped))
                ($_2 (change-state! &outside-stopped $prev)))
           (case $stopped
             (((some $e) ("Stopped" $e))
              (none ("Stopped" (outside:to-def $host-err)))))))))))

; ---- sorting (SortingOf) ----

(= (language:nameLess $a $b)
   (if (and (not (== $a $b)) (== (msort ($a $b)) ($a $b))) True (empty)))

(= (language:boolName ("False")) "false")
(= (language:boolName ("True")) "true")

(= (language:valName ("Str" $s)) $s)
(= (language:valName ($ctor))
   (case (outside:ctor-to-word $ctor)
     (((some $w) $w)
      (none $ctor))))

; ---- repr and text conversions (ReprOf / TextOf) ----

(= (language:termRepr $x) (repr (outside:to-host $x)))

(= (language:termRepra $x) (repr (repra (outside:to-host $x))))

(= (language:textConcat $a $b)
   (repr (atom_concat (outside:to-host $a) (outside:to-host $b))))

(= (outside:chars-to-termlist $cs)
   (if (== $cs ()) ("Nil")
       (let ($h $t) (decons-atom $cs)
         ("Cons" ("Lit" ("Symbol" (repr $h))) (outside:chars-to-termlist $t)))))

(= (language:textChars $a)
   (outside:chars-to-termlist (atom_chars (outside:to-host $a))))

(= (language:textParse $a)
   (outside:to-def (parse (outside:to-host $a))))

; ---- type reflection (TypeOfCoreOf) ----

(= (outside:dedup-contains? $x $xs)
   (if (== $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (if (== $x $h) True (outside:dedup-contains? $x $t)))))

(= (outside:dedup-list $xs $seen)
   (if (== $xs ()) ()
       (let ($h $t) (decons-atom $xs)
         (if (outside:dedup-contains? $h $seen)
             (outside:dedup-list $t $seen)
             (cons-atom $h (outside:dedup-list $t (cons-atom $h $seen)))))))

(= (language:declaredIn $space $x)
   (case (outside:find-space $space)
     (((some $sp)
       (let $raw
         (if (outside:typed-space? $space)
             (collapse (match $sp (: $subj $ty)
                         (let ($s2 $t2) (copy_term ((outside:to-def $subj) (outside:to-def $ty)))
                           (let $x $s2 (pair $s2 $t2)))))
             (collapse (match $sp ("Expr" ("Cons" ("Lit" ("Symbol" ":")) ("Cons" $subj ("Cons" $ty ("Nil")))))
                         (let ($s2 $t2) (copy_term ($subj $ty))
                           (let $x $s2 (pair $s2 $t2))))))
         (let $uniq (outside:dedup-list $raw ())
           (let (pair $x $ty) (superpose $uniq) $ty))))
      (none (empty)))))

(= (language:declared $x)
   (language:declaredIn ("Lit" ("Symbol" "&self")) $x))

; ---- space-scoped evaluation (EvalInSpaceOf) ----

(= (language:evalInSpace $space $u)
   (if (== $space ("Lit" ("Symbol" "&self")))
       (language:value-normal (language:program-normal $u))
       (case (outside:find-space $space)
         (((some $sp)
           (let* (($tmp (new-space))
                  ($typed (outside:typed-space? $space))
                  ($_ (collapse (let* (($a (copy_term (get-atoms $sp)))
                                       ($ha (if $typed $a (outside:to-host $a))))
                                  (add-atom $tmp $ha))))
                  ($hu (outside:to-host $u))
                  ($res (evalc $hu $tmp)))
             (outside:to-def $res)))
          (none $u)))))

; ---- bounded stream selection (BoundedStreamOf) ----

(= (outside:def-list-to-termlist $xs)
   (if (== $xs ()) ("Nil")
       (let ($h $t) (decons-atom $xs)
         ("Cons" $h (outside:def-list-to-termlist $t)))))

(= (language:selectBounded $z $body)
   (let $k (outside:z-to-int $z)
     (outside:def-list-to-termlist (select $k (language:value-normal $body)))))

(= (language:selectBadBound $nv $u)
   ("Expr" ("Cons" ("Lit" ("Symbol" "Error"))
     ("Cons" ("Expr" ("Cons" ("Lit" ("Symbol" "select")) ("Cons" $nv ("Cons" $u ("Nil")))))
       ("Cons" ("Lit" ("Symbol" "UnsignedIntegerIsExpected")) ("Nil"))))))

(= (language:registered ("Lit" ("Symbol" "let"))) True)
(= (language:registered ("Lit" ("Symbol" "let*"))) True)
(= (language:registered ("Lit" ("Symbol" "match"))) True)
(= (language:registered ("Lit" ("Symbol" "add-atom"))) True)
(= (language:registered ("Lit" ("Symbol" "remove-atom"))) True)
(= (language:registered ("Lit" ("Symbol" "eval"))) True)
(= (language:registered ("Lit" ("Symbol" "superpose"))) True)
(= (language:registered ("Lit" ("Symbol" "empty"))) True)
(= (language:registered ("Lit" ("Symbol" "bind!"))) True)
(= (language:registered ("Lit" ("Symbol" "import!"))) True)
(= (language:registered ("Lit" ("Symbol" "transfer!"))) True)

; ---- outside effects and testing (OutsideOf / TestingOf) ----

(= (language:printed $x)
   (let $_ (println! (outside:to-host $x)) True))

(= (language:time ("Nil"))
   (outside:to-def (current-time)))

(= (language:tested $got $expected)
   (test (outside:to-host $got) (outside:to-host $expected)))

(= (language:asserted $cond)
   (assert (outside:to-host $cond)))

; ---- plain-MeTTa extensions (PlainWords.module) ----

(= (language:alphaSame $a $b)
   (if (=alpha $a $b) True (empty)))

(= (language:copiedTerm $x)
   (copy_term $x))

(= (language:isSpaceRef $x)
   (if (is-var $x) (empty)
       (case $x
         ((("Lit" ("Symbol" $s)) (if (str:starts-with $s "&") True (empty)))
          ($_ (empty))))))

(= (language:addedNodup $space $atom)
   (if (is-var $atom)
       (language:stop (outside:instantiation-error))
       (let* (($sp (outside:ensure-space $space))
              ($dups (collapse (let $old (get-atoms $sp) (if (=alpha $old $atom) hit (empty))))))
         (if (== $dups ()) (let $_ (add-atom $sp $atom) True) True))))

(= (language:textFormat $fmt $args)
   (format-args $fmt (outside:termlist-to-host $args)))

; ---- math constants, transcendentals, logic ops, and host runtime ----------

(= (outside:float-to-f64 $x)
   (if (isnan-math $x) ("fNaN")
       (if (isinf-math $x) (if (> $x 0.0) ("fPosInf") ("fNegInf"))
           (case (gslt:as-definition-has (outside:definition) $x)
             ((("Lit" ("Float" $f)) $f)
              (("Lit" ("Int" $_z)) (let ("Lit" ("Float" $f2)) (gslt:as-definition-has (outside:definition) (+ $x 0.0)) $f2))
              ($_ ("fNaN")))))))

(= (language:mathConst $name)
   (case $name
     (("pi"      ("fFinite" ("fPlus") (outside:int-to-digits 7074237752028440) (outside:int-to-z -51)))
      ("e"       ("fFinite" ("fPlus") (outside:int-to-digits 6121026514868073) (outside:int-to-z -51)))
      ("epsilon" ("fFinite" ("fPlus") (outside:int-to-digits 4503599627370496) (outside:int-to-z -104)))
      ("inf"     ("fPosInf"))
      ("-inf"    ("fNegInf"))
      ("nan"     ("fNaN"))
      ($_        (empty)))))

(= (outside:classify-fmath $r)
   (case $r
     (((Error $f $_c)
       (case (repr $f)
         (("(evaluation_error float_overflow)" ("FMathOverflow"))
          ("(evaluation_error zero_divisor)"   ("FMathZeroDiv"))
          ("(evaluation_error undefined)"      ("FMathUndef"))
          ($_                                  ("FMathUndef")))))
      ($num ("FMathOk" (outside:float-to-f64 $num))))))

(= (language:fUnaryMath $w $fa)
   (let* (($x (outside:f-to-num $fa))
          ($r (catch
                (case $w
                  ((("ExpOp")    (exp $x))
                   (("SinMath")  (sin-math $x))
                   (("CosMath")  (cos-math $x))
                   (("TanMath")  (tan-math $x))
                   (("AsinMath") (asin-math $x))
                   (("AcosMath") (acos-math $x))
                   (("AtanMath") (atan-math $x))
                   ($_           (empty)))))))
     (outside:classify-fmath $r)))

(= (language:fLogMath $fa $fb)
   (let* (($a (outside:f-to-num $fa))
          ($b (outside:f-to-num $fb))
          ($r (catch (log-math $a $b))))
     (outside:classify-fmath $r)))

(= (language:canUnify $a $b)
   (if (=? $a $b) True (empty)))

(= (language:hashTerm1 $x)
   (let $h (term_hash (outside:to-host $x))
     (if (is-var $h) $h (outside:to-def $h))))

(= (language:hashTerm3 $x $d $r)
   (let $res (catch (term_hash (outside:to-host $x) (outside:to-host $d) (outside:to-host $r)))
     (case $res
       (((Error $_f $_c) ("HashErr" (outside:to-def (parse (repr $res)))))
        ($h ("HashOk" (if (is-var $h) $h (outside:to-def $h))))))))

(= (language:argvAt $z)
   (let $a (argv (outside:z-to-int $z))
     (outside:to-def $a)))

(= (language:rngHandle $h)
   (if (== $h ("Lit" ("Symbol" "&rng"))) True (empty)))

(= (language:randIntBetween $lo $hi)
   (outside:int-to-z (random-int (outside:z-to-int $lo) (outside:z-to-int $hi))))

(= (language:randFloatBetween $fa $fb)
   (outside:float-to-f64 (random-float (outside:f-to-num $fa) (outside:f-to-num $fb))))

(= (language:formattedTime $fmt)
   (repr (format-time $fmt)))

; ---- top-level evaluation helper (captures uncaught language:stop cleanly) ----

(= (outside:record-answer $v)
   (let $_ (change-state! &outside-answers (cons-atom $v (get-state &outside-answers))) True))

(= (outside:reverse-list $xs $acc)
   (if (== $xs ()) $acc
       (let ($h $t) (decons-atom $xs)
         (outside:reverse-list $t (cons-atom $h $acc)))))

(= (outside:print-list $xs)
   (if (== $xs ()) True
       (let* ((($h $t) (decons-atom $xs))
              ($_ (println! $h)))
         (outside:print-list $t))))

(= (outside:flush-answers)
   (if (get-state &outside-halted) True
       (let* (($xs (outside:reverse-list (get-state &outside-answers) ()))
              ($_1 (change-state! &outside-answers ())))
         (outside:print-list $xs))))

(= (outside:eval-question $q)
   (let* (($_ (change-state! &outside-stopped none))
          ($res (catch (let $v (eval $q) (Ok $v)))))
     (case $res
       (((Ok $v) (Ok (outside:to-host-text $v)))
        ($host-err
         (let $stopped (get-state &outside-stopped)
           (case $stopped
             (((some $e) (Stopped (outside:to-host-text $e)))
              (none (Stopped (repr $host-err)))))))))))

(= (outside:emit-question $q)
   (if (get-state &outside-halted) (empty)
       (let* (($_ (change-state! &outside-stopped none))
              ($res (catch (let $v (eval $q) (Ok $v)))))
         (case $res
           (((Ok $v) (outside:record-answer (outside:to-host $v)))
            ($host-err
             (let* (($stopped (get-state &outside-stopped))
                    ($_2 (change-state! &outside-halted True))
                    ($_3 (change-state! &outside-answers ())))
               (case $stopped
                 (((some $e) (println! (outside:stopped (outside:to-host $e))))
                  (none (println! (outside:stopped $host-err))))))))))))
