; What a live run answers for the open judgments of langdef/basis/HE.module.
;
; Import this file beside the equations produced by
;   (gslt:to-metta "language" petta "langdef/basis/HE.module" "HE" LNil)
; and a program's equations from (gslt:asked-program $definition $text).
; Call (outside:use $definition) or (outside:use-program $definition $text) to
; share an already-loaded definition and program vocabulary; otherwise HE.module
; is loaded lazily on first use.

!(import! &self (library gslt_programs))

!(bind! &outside-definition (new-state none))
!(bind! &outside-program-words (new-state none))
!(bind! &outside-halted (new-state False))
!(bind! &outside-he-mode (new-state "rust"))
!(bind! &outside-sp-seq (new-state 0))
!(bind! &outside-st-seq (new-state 0))
!(bind! &outside-vocab (new-space))
!(bind! &outside-spaces (new-space))
!(bind! &outside-states (new-space))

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
       (let* (($path (str:concat (system:runtime-root) "/langdef/basis/HE.module"))
              ($d (gslt:definition-of $path "HE" LNil))
              ($_ (outside:use $d)))
         $d)))))

(= (outside:set-he-mode $mode)
   (let $_ (change-state! &outside-he-mode $mode) True))

(= (outside:reset)
   (let* (($_1 (collapse (match &outside-spaces (space $k $sp) (outside:clear-space $sp))))
          ($_2 (outside:clear-space &outside-spaces))
          ($_3 (outside:clear-space &outside-states))
          ($_4 (change-state! &outside-halted False))
          ($_5 (change-state! &outside-sp-seq 0))
          ($_6 (change-state! &outside-st-seq 0)))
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
          ($other $other)))))

(= (outside:format-he-float ("fZero")) "0.0")
(= (outside:format-he-float ("fNegZero")) "-0.0")
(= (outside:format-he-float ("fPosInf")) "inf")
(= (outside:format-he-float ("fNegInf")) "-inf")
(= (outside:format-he-float ("fNaN")) "NaN")
(= (outside:format-he-float $f) (repr (outside:f-to-num $f)))

(= (outside:format-he-list ("Nil")) "")
(= (outside:format-he-list ("Cons" $h ("Nil"))) (outside:format-he $h))
(= (outside:format-he-list ("Cons" $h ("Cons" $h2 $t)))
   (str:concat (outside:format-he $h)
     (str:concat " " (outside:format-he-list ("Cons" $h2 $t)))))

(= (outside:format-he $t)
   (if (is-var $t) (repr $t)
       (case (outside:find-state $t)
         (((some $cell)
           (str:concat "(State " (str:concat (outside:format-he (get-state $cell)) ")")))
          (none
           (case $t
             ((("True") "True")
              (("False") "False")
              (("Lit" ("Int" $z)) (repr (outside:z-to-int $z)))
              (("Lit" ("Float" $f)) (outside:format-he-float $f))
              (("Lit" ("Str" $s)) (repr $s))
              (("Lit" ("Symbol" $s)) $s)
              (("Lit" ($ctor))
               (case (outside:ctor-to-word $ctor)
                 (((some $w) $w)
                  (none $ctor))))
              (("Expr" ("Nil")) "()")
              (("Expr" $xs) (str:concat "(" (str:concat (outside:format-he-list $xs) ")")))
              ($other (repr (outside:to-host $other))))))))))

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

; ---- isolated step-by-step spaces and first-class states ----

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
              ($sp (str:string->symbol (str:concat "&outside-he-sp-" (system:uuid4-hex))))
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

(= (outside:find-state $handle)
   (let $k (outside:term-key $handle)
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
         (let* (($cell (str:string->symbol (str:concat "&outside-he-st-" (system:uuid4-hex))))
                ($_1 (change-state! $cell $val-def))
                ($_2 (add-atom &outside-states (state $k $cell))))
           True))))))

; ---- HE error tags, type tags, and formatted error messages ----

(= (language:heErrSym ("HEError"))          ("Lit" ("Symbol" "Error")))
(= (language:heErrSym ("HEBadArgType"))     ("Lit" ("Symbol" "BadArgType")))
(= (language:heErrSym ("HEIncorrectArity")) ("Lit" ("Symbol" "IncorrectNumberOfArguments")))
(= (language:heErrSym ("HEDivByZero"))      ("Lit" ("Symbol" "DivisionByZero")))
(= (language:heErrSym ("HENumberTy"))       ("Lit" ("Symbol" "Number")))
(= (language:heErrSym ("HEBoolTy"))         ("Lit" ("Symbol" "Bool")))
(= (language:heErrSym ("HEStringTy"))       ("Lit" ("Symbol" "String")))
(= (language:heErrSym ("HEExprTy"))         ("Lit" ("Symbol" "Expression")))
(= (language:heErrSym ("HEAtomTy"))         ("Lit" ("Symbol" "Atom")))
(= (language:heErrSym ("HEUndefTy"))        ("Lit" ("Symbol" "%Undefined%")))
(= (language:heErrSym ("HEArrowSym"))       ("Lit" ("Symbol" "->")))
(= (language:heErrSym ("HEGroundedMT"))     ("Lit" ("Symbol" "Grounded")))
(= (language:heErrSym ("HESymbolMT"))       ("Lit" ("Symbol" "Symbol")))
(= (language:heErrSym ("HEExprMT"))         ("Lit" ("Symbol" "Expression")))
(= (language:heErrSym ("HEVarMT"))          ("Lit" ("Symbol" "Variable")))
(= (language:heErrSym ("HEMsgCarNonEmpty")) ("Lit" ("Str" "car-atom expects a non-empty expression as an argument")))
(= (language:heErrSym ("HEMsgCdrNonEmpty")) ("Lit" ("Str" "cdr-atom expects a non-empty expression as an argument")))
(= (language:heErrSym ("HEMsgNotExpr"))     ("Lit" ("Symbol" "Atom is not an ExpressionAtom")))
(= (language:heErrSym ("HEMsgIdxOob"))      ("Lit" ("Symbol" "Index is out of bounds")))
(= (language:heErrSym ("HEMsgIdxArgs"))     ("Lit" ("Symbol" "index-atom expects two arguments: expression and atom")))
(= (language:heErrSym ("HEMsgMinEmpty"))    ("Lit" ("Symbol" "Empty expression")))
(= (language:heErrSym ("HEMsgAbsNum"))      ("Lit" ("Symbol" "abs-math expects one argument: number")))
(= (language:heErrSym ("HEMsgPowNum"))      ("Lit" ("Symbol" "pow-math expects two arguments: number (base) and number (power)")))
(= (language:heErrSym ("HEMsgFloorNum"))    ("Lit" ("Symbol" "floor-math expects one argument: input number")))
(= (language:heErrSym ("HEMsgCeilNum"))     ("Lit" ("Symbol" "ceil-math expects one argument: input number")))
(= (language:heErrSym ("HEMsgTruncNum"))    ("Lit" ("Symbol" "trunc-math expects one argument: input number")))
(= (language:heErrSym ("HEMsgRoundNum"))    ("Lit" ("Symbol" "round-math expects one argument: input number")))
(= (language:heErrSym ("HEMsgSqrtNum"))     ("Lit" ("Symbol" "sqrt-math expects one argument: number")))
(= (language:heErrSym ("HEMsgIsNaNNum"))    ("Lit" ("Symbol" "isnan-math expects one argument: input number")))
(= (language:heErrSym ("HEMsgIsInfNum"))    ("Lit" ("Symbol" "isinf-math expects one argument: input number")))

(= (language:heErrWithTerm ("HEMsgMinOnlyNum") $t)
   ("Lit" ("Symbol" (str:concat "Only numbers are allowed in expression: " (outside:format-he $t)))))
(= (language:heErrWithTerm ("HEMsgConsExpect") $t)
   ("Lit" ("Symbol" (str:concat "expected: (cons-atom <head> (: <tail> Expression)), found: " (outside:format-he $t)))))
(= (language:heErrWithTerm ("HEMsgDeconsExpect") $t)
   ("Lit" ("Symbol" (str:concat "expected: (decons-atom (: <expr> Expression)), found: " (outside:format-he $t)))))

(= (language:heTypeSym ("HEBadType"))   ("Lit" ("Symbol" "BadType")))
(= (language:heTypeSym ("HEErrorType")) ("Lit" ("Symbol" "ErrorType")))

; ---- spaces, first-class state, repr, declared, printed, unknown ----

(= (language:holds $space)
   (case (outside:find-space $space)
     (((some $sp) (get-atoms $sp))
      (none (empty)))))

(= (language:added $space $atom)
   (let $sp (outside:ensure-space $space)
     (let $_ (add-atom $sp $atom) True)))

(= (language:removedHE $space $atom)
   (case (outside:find-space $space)
     (((some $sp) (let $_ (remove-atom $sp $atom) True))
      (none True))))

(= (language:freshSpace ("Nil"))
   (let* (($k (+ (get-state &outside-sp-seq) 1))
          ($_1 (change-state! &outside-sp-seq $k))
          ($s ("Lit" ("Symbol" (str:concat "&space-" (repr $k)))))
          ($_2 (outside:ensure-space $s)))
     $s))

(= (language:isSpaceHandle $x)
   (if (is-var $x) (empty)
       (case (outside:find-space $x)
         (((some $_sp) True)
          (none
           (case $x
             ((("Lit" ("Symbol" $s)) (if (str:starts-with $s "&") True (empty)))
              ($_ (empty)))))))))

(= (language:stateMade $init)
   (let* (($k (+ (get-state &outside-st-seq) 1))
          ($_1 (change-state! &outside-st-seq $k))
          ($h ("Expr" ("Cons" ("Lit" ("Symbol" "State"))
                      ("Cons" ("Lit" ("Symbol" (str:concat "state-" (repr $k)))) ("Nil")))))
          ($tk (outside:term-key $h))
          ($cell (str:string->symbol (str:concat "&outside-he-st-" (system:uuid4-hex))))
          ($_2 (change-state! $cell $init))
          ($_3 (add-atom &outside-states (state $tk $cell))))
     $h))

(= (language:stateRead $handle)
   (case (outside:find-state $handle)
     (((some $cell) (get-state $cell))
      (none (empty)))))

(= (language:stateChangedHE $handle $val)
   (case (outside:find-state $handle)
     (((some $cell) (let $_ (change-state! $cell $val) $handle))
      (none (empty)))))

(= (language:printed $x)
   (let $_ (println! (atom_concat (outside:format-he $x) "")) True))

(= (language:termRepr $x) (outside:format-he $x))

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

(= (language:heIsVar $x)
   (if (is-var $x) True (empty)))

(= (language:declared $x)
   (if (is-var $x) (empty)
       (case (outside:find-state $x)
         (((some $cell)
           ("Expr" ("Cons" ("Lit" ("Symbol" "StateMonad"))
                    ("Cons" (language:heTypeOf-normal (get-state $cell)) ("Nil")))))
          (none
           (case (outside:find-space ("Lit" ("Symbol" "&self")))
             (((some $sp)
               (let $raw (collapse (match $sp ("Expr" ("Cons" ("Lit" ("Symbol" ":")) ("Cons" $x ("Cons" $ty ("Nil"))))) $ty))
                 (let $uniq (outside:dedup-list $raw ())
                   (superpose $uniq))))
              (none (empty)))))))))

(= (language:unknown ("Nil")) $any)

; ---- top-level HE query emitter ----

(= (outside:he-is-error? $t)
   (if (is-var $t) False
       (case $t
         ((("Expr" ("Cons" ("Lit" ("Symbol" "Error")) ("Cons" $_1 ("Cons" $_2 ("Nil"))))) True)
          ($_ False)))))

(= (outside:he-any-error? $xs)
   (if (== $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (if (outside:he-is-error? $h) True (outside:he-any-error? $t)))))

(= (outside:he-join-comma ()) "")
(= (outside:he-join-comma $xs)
   (let ($h $t) (decons-atom $xs)
     (if (== $t ()) $h
         (str:concat $h (str:concat ", " (outside:he-join-comma $t))))))

(= (outside:he-format-list $xs)
   (if (== $xs ()) ()
       (let ($h $t) (decons-atom $xs)
         (cons-atom (outside:format-he $h) (outside:he-format-list $t)))))

(= (outside:emit-he $q)
   (if (get-state &outside-halted) True
       (let* (($vals (collapse (eval $q)))
              ($strs (outside:he-format-list $vals))
              ($mode (get-state &outside-he-mode))
              ($suppress (if (== $mode "cetta")
                             (or (== $strs ()) (== $strs ("()")))
                             False))
              ($_1 (if $suppress True
                       (println! (atom_concat (str:concat "[" (str:concat (outside:he-join-comma $strs) "]")) ""))))
              ($_2 (if (and (== $mode "rust") (outside:he-any-error? $vals))
                       (change-state! &outside-halted True)
                       True)))
         True)))
