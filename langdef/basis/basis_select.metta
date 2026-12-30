; Authoritative table-driven op-code selector reading
; `lib/gslt_execution_contracts.metta` directly in pure MeTTa (single source of
; truth, zero duplicated tables, zero Python, zero HE evaluation of table forms).
;
; Given a candidate `.module` theory document and target dialect (`petta` or `he`),
; matches each constructor slice up to renaming against the basis modules named
; in `lib/gslt_execution_contracts.metta` (`operation-basis` and
; `operation-basis-variant`), returning either:
;   (BasisSelectV1 $op $variant $cand-judg $cand-ctor PrefixExact $sm $cm $jm)
; or:
;   (BasisFallbackV1 $cand-judg $cand-ctor $reason)
;
; Every function is single-equation deterministic (safe in both PeTTa and HE).
!(import! &self "basis_match.metta")

; ---- Read authoritative table from `lib/gslt_execution_contracts.metta` -----

(= (sel:table-path) "lib/gslt_execution_contracts.metta")

(= (sel:tuple-to-list $xs)
   (if (== $xs ()) LNil
       (let ($h $t) (decons-atom $xs)
         (LCons $h (sel:tuple-to-list $t)))))

(= (sel:nth-str $i $xs)
   (case $xs
     ((LNil "")
      ((LCons $h $t) (if (== $i 0) $h (sel:nth-str (- $i 1) $t))))))

(= (sel:strip-close-parens $s)
   (let $n (str:char-length $s)
     (if (and (> $n 0) (== (str:char-slice $s (- $n 1) $n) ")"))
         (sel:strip-close-parens (str:char-slice $s 0 (- $n 1)))
         $s)))

(= (sel:clean-lines $lines)
   (case $lines
     ((LNil LNil)
      ((LCons $raw $rest)
        (let* (($line (str:trim $raw))
               ($more (sel:clean-lines $rest)))
          (if (or (== $line "") (str:starts-with $line ";"))
              $more
              (LCons $line $more)))))))

; Slice ONLY the `(gslt execution-control-plans` section (~130 lines) before
; line-splitting, avoiding 1,489-element lists on every table read.
(= (sel:read-control-lines)
   (let $text (fs:read-text (sel:table-path))
     (if (== (get-type $text) String)
         (let $parts (str:split "(gslt execution-control-plans" $text)
           (if (< (size-atom $parts) 2) LNil
               (let* ((($_before $after-tuple) (decons-atom $parts))
                      (($after $_rest) (decons-atom $after-tuple))
                      ($block-parts (str:split "\n(gslt " $after))
                      (($block $_after-block) (decons-atom $block-parts)))
                 (sel:clean-lines (sel:tuple-to-list (str:split "\n" $block))))))
         LNil)))

(= (sel:parse-basis-line $line)
   (case (parse $line)
     (((operation-basis $op $path $th $judg $ctor)
       (Some (BasisEntry $op "primary" $path $th $judg $ctor)))
      ($_ None))))

(= (sel:parse-variant-line $line)
   (case (parse $line)
     (((operation-basis-variant $op $var $path $th $judg $ctor)
       (Some (BasisEntry $op $var $path $th $judg $ctor)))
      ($_ None))))

(= (sel:extract-bases $lines)
   (case $lines
     ((LNil LNil)
      ((LCons $line $rest)
        (let $more (sel:extract-bases $rest)
          (if (str:starts-with $line "(operation-basis ")
              (case (sel:parse-basis-line $line)
                (((Some $entry) (LCons $entry $more))
                 (None $more)))
              $more))))))

(= (sel:extract-variants $lines)
   (case $lines
     ((LNil LNil)
      ((LCons $line $rest)
        (let $more (sel:extract-variants $rest)
          (if (str:starts-with $line "(operation-basis-variant ")
              (case (sel:parse-variant-line $line)
                (((Some $entry) (LCons $entry $more))
                 (None $more)))
              $more))))))

(= (sel:extract-non-language $lines)
   (case $lines
     ((LNil LNil)
      ((LCons $line $rest)
        (let $more (sel:extract-non-language $rest)
          (if (str:starts-with $line "(operation-non-language ")
              (let $words (sel:tuple-to-list (str:split-whitespace $line))
                (let $op-str (sel:strip-close-parens (sel:nth-str 1 $words))
                  (LCons (NonLanguageEntry (parse $op-str) $line) $more)))
              $more))))))

; Extract operations available in BOTH dialects (`source-head` and
; `implicit-operation` only; `dialect-form petta ...` and `variadic-form petta ...`
; are PeTTa-only!). Uses string splitting so `(fold ...)` is never evaluated.
(= (sel:extract-shared-ops $lines)
   (case $lines
     ((LNil LNil)
      ((LCons $line $rest)
        (let $more (sel:extract-shared-ops $rest)
          (if (str:starts-with $line "(source-head ")
              (let $words (sel:tuple-to-list (str:split-whitespace $line))
                (LCons (parse (sel:strip-close-parens (sel:nth-str 3 $words))) $more))
              (if (str:starts-with $line "(implicit-operation ")
                  (let $words (sel:tuple-to-list (str:split-whitespace $line))
                    (LCons (parse (sel:strip-close-parens (sel:nth-str 1 $words))) $more))
                  $more)))))))

(= (sel:primary-entries) (sel:extract-bases (sel:read-control-lines)))
(= (sel:variant-entries) (sel:extract-variants (sel:read-control-lines)))
(= (sel:non-language-entries) (sel:extract-non-language (sel:read-control-lines)))

(= (sel:has-variant? $op $var $variants)
   (case $variants
     ((LNil False)
      ((LCons (BasisEntry $o $v $_p $_t $_j $_c) $rest)
        (if (and (== $o $op) (== $v $var)) True (sel:has-variant? $op $var $rest))))))

(= (sel:filter-variants-by-name $var $variants)
   (case $variants
     ((LNil LNil)
      ((LCons (BasisEntry $o $v $p $t $j $c) $rest)
        (let $more (sel:filter-variants-by-name $var $rest)
          (if (== $v $var) (LCons (BasisEntry $o $v $p $t $j $c) $more) $more))))))

(= (sel:filter-variants-not-name $var $variants)
   (case $variants
     ((LNil LNil)
      ((LCons (BasisEntry $o $v $p $t $j $c) $rest)
        (let $more (sel:filter-variants-not-name $var $rest)
          (if (== $v $var) $more (LCons (BasisEntry $o $v $p $t $j $c) $more)))))))

; Filter primaries for `he`: exclude ops that have an `"he"` variant AND
; exclude `petta`-only forms (`handle`, `dispatch`, `sequence-first`,
; `sequence-last`, `scoped-commit`).
(= (sel:primaries-for-he $prims $vars $shared-ops)
   (case $prims
     ((LNil LNil)
      ((LCons (BasisEntry $o $v $p $t $j $c) $rest)
        (let $more (sel:primaries-for-he $rest $vars $shared-ops)
          (if (and (not (sel:has-variant? $o "he" $vars)) (basis:mem $o $shared-ops))
              (LCons (BasisEntry $o $v $p $t $j $c) $more)
              $more))))))

(= (sel:filter-he-variants-shared $vars $shared-ops)
   (case $vars
     ((LNil LNil)
      ((LCons (BasisEntry $o $v $p $t $j $c) $rest)
        (let $more (sel:filter-he-variants-shared $rest $shared-ops)
          (if (and (== $v "he") (basis:mem $o $shared-ops))
              (LCons (BasisEntry $o $v $p $t $j $c) $more)
              $more))))))

; Dialect-filtered basis entries directly from `lib/gslt_execution_contracts.metta`.
(= (basis:table-entries $dialect)
   (let* (($lines (sel:read-control-lines))
          ($prims (sel:extract-bases $lines))
          ($vars (sel:extract-variants $lines))
          ($shared (sel:extract-shared-ops $lines)))
     (if (== $dialect he)
         (basis:append
           (sel:filter-he-variants-shared $vars $shared)
           (sel:primaries-for-he $prims $vars $shared))
         (basis:append $prims (sel:filter-variants-not-name "he" $vars)))))

; ---- Live verification of every table row against `gslt:read-theory-in` -----

(= (sel:verify-one (BasisEntry $op $var $path $th $judg $ctor))
   (let $doc (gslt:read-theory-in $path $th LNil)
     (if (not (basis:valid-doc? $doc))
         (TableInvalid $op $var InvalidTheory $path $th)
         (let (ThInfo $_s $terms $_n $judgs $_i $_e $_r) (basis:summarize $doc)
           (case (basis:find-judgment $judg $judgs)
             ((None (TableInvalid $op $var MissingJudgment $th $judg))
              ((Some $_jd)
               (case (basis:find-term $ctor $terms)
                 ((None (TableInvalid $op $var MissingCtor $th $ctor))
                  ((Some $_td) TableOk))))))))))

(= (sel:verify-entries $xs)
   (case $xs
     ((LNil TableAllOk)
      ((LCons $e $rest)
        (case (sel:verify-one $e)
          ((TableOk (sel:verify-entries $rest))
           ($bad $bad)))))))

(= (basis:verify-table)
   (let* (($lines (sel:read-control-lines))
          ($prims (sel:extract-bases $lines))
          ($vars (sel:extract-variants $lines))
          ($nonlang (sel:extract-non-language $lines)))
     (if (not (and (== (basis:len $prims) 17) (and (== (basis:len $vars) 10) (== (basis:len $nonlang) 1))))
         (TableCountMismatch (basis:len $prims) (basis:len $vars) (basis:len $nonlang))
         (sel:verify-entries (basis:append $prims $vars)))))

; ---- Structural op-code selection against authoritative table ---------------

; Op-codes with order-sensitive overlapping or asymmetric `not` primary clauses
; (`ordered-choice`, `match-branches`, `return-scope`) require exact clause order
; so finite prefixes under `once` and termination observations are preserved.
(= (sel:order-mode-for $op)
   (if (or (== $op ordered-choice) (or (== $op match-branches) (== $op return-scope)))
       ordered
       bag))

; On PeTTa, native `once`, `superpose`, `branch`, and single-pass `case`
; preserve lazy finite prefixes (`PrefixExact`). On HE host (whether guest
; dialect is `he` or the compiled base uses HE `-raw`/`-normal-raw` wrappers),
; host `once`, `superpose`, and `case` (used by both `match-branches` and
; `branch`) evaluate alternatives eagerly, so they claim only
; `CompletingBagOnly`: a conditional guarantee on total/completing producers,
; strictly weaker than bag preservation under non-terminating sub-producers
; (e.g. `once(good | loop)`).
(= (sel:admission-strength-host $he-host? $op)
   (if (and $he-host?
            (or (== $op first-success)
                (or (== $op ordered-choice)
                    (or (== $op match-branches) (== $op branch)))))
       CompletingBagOnly
       PrefixExact))

(= (sel:admission-strength $dialect $op)
   (sel:admission-strength-host (== $dialect he) $op))

(= (sel:load-entries $entries)
   (case $entries
     ((LNil LNil)
      ((LCons (BasisEntry $op $var $path $th $b-judg $b-ctor) $rest)
        (LCons (LoadedBasis $op $var (gslt:read-theory-in $path $th LNil) $b-judg $b-ctor)
               (sel:load-entries $rest))))))

(= (sel:try-loaded-host $he-host? $loaded $cand-doc $cand-judg $cand-ctor)
   (case $loaded
     ((LNil (BasisFallbackV1 $cand-judg $cand-ctor NoMatchingBasis))
      ((LCons (LoadedBasis $op $var $b-doc $b-judg $b-ctor) $rest)
        (let $mode (sel:order-mode-for $op)
          (case (basis:match-slice-auto $mode $b-doc $b-judg $b-ctor $cand-doc $cand-judg $cand-ctor)
            (((BasisMatchV1 $sm $cm $jm)
              (BasisSelectV1 $op $var $cand-judg $cand-ctor (sel:admission-strength-host $he-host? $op) $sm $cm $jm))
             ($_ (sel:try-loaded-host $he-host? $rest $cand-doc $cand-judg $cand-ctor)))))))))

(= (sel:try-loaded $dialect $loaded $cand-doc $cand-judg $cand-ctor)
   (sel:try-loaded-host (== $dialect he) $loaded $cand-doc $cand-judg $cand-ctor))

(= (sel:try-entries-host $he-host? $entries $cand-doc $cand-judg $cand-ctor)
   (case $entries
     ((LNil (BasisFallbackV1 $cand-judg $cand-ctor NoMatchingBasis))
      ((LCons (BasisEntry $op $var $path $th $b-judg $b-ctor) $rest)
        (let* (($b-doc (gslt:read-theory-in $path $th LNil))
               ($mode (sel:order-mode-for $op)))
          (case (basis:match-slice-auto $mode $b-doc $b-judg $b-ctor $cand-doc $cand-judg $cand-ctor)
            (((BasisMatchV1 $sm $cm $jm)
              (BasisSelectV1 $op $var $cand-judg $cand-ctor (sel:admission-strength-host $he-host? $op) $sm $cm $jm))
             ($_ (sel:try-entries-host $he-host? $rest $cand-doc $cand-judg $cand-ctor)))))))))

(= (sel:try-entries $dialect $entries $cand-doc $cand-judg $cand-ctor)
   (sel:try-entries-host (== $dialect he) $entries $cand-doc $cand-judg $cand-ctor))

(= (basis:select-ctor $cand-doc $cand-judg $cand-ctor $dialect)
   (if (not (basis:valid-doc? $cand-doc))
       (BasisFallbackV1 $cand-judg $cand-ctor InvalidDocument)
       (sel:try-entries $dialect (basis:table-entries $dialect) $cand-doc $cand-judg $cand-ctor)))

(= (sel:entries-for-op $op $entries)
   (case $entries
     ((LNil LNil)
      ((LCons (BasisEntry $o $v $p $t $j $c) $rest)
        (let $more (sel:entries-for-op $op $rest)
          (if (== $o $op) (LCons (BasisEntry $o $v $p $t $j $c) $more) $more))))))

(= (basis:select-op $op $cand-doc $cand-judg $cand-ctor $dialect)
   (if (not (basis:valid-doc? $cand-doc))
       (BasisFallbackV1 $cand-judg $cand-ctor InvalidDocument)
       (sel:try-entries $dialect (sel:entries-for-op $op (basis:table-entries $dialect)) $cand-doc $cand-judg $cand-ctor)))

; ---- Direct flagged native-vs-equation emission for Goal 3 controls ---------
; Emits an inspectable plan tagging `NativeOpcode` (with an actual String CeTTa
; equation synthesized via `gslt:formatted` using the discovered bijection `$cm`
; — works even under arbitrary constructor/judgment renaming!) vs
; `EquationFallback` (leaving the constructor to ordinary equations).

(= (sel:suffix-judg $j $suf) (if (== $suf "") $j (str:concat $j $suf)))

; Emit a native op-code equation defining `$cand-judg` + `$def-suf` (e.g.
; `value`, `value-normal`, `value-raw`, `value-normal-raw`) while all internal
; recursive and helper calls target `$call-suf` (`""` or `"-normal"`, never
; `"-raw"` so HE's `binding:answered` guards stay in force!).
(= (sel:he-host? $dialect $def-suf)
   (or (== $dialect he) (or (== $def-suf "-raw") (== $def-suf "-normal-raw"))))

(= (sel:emit-native-eqn-sufs $dialect $op $var $prefix $cand-judg $cand-ctor $cm $jm $def-suf $call-suf)
   (let* (($dj (sel:suffix-judg $cand-judg $def-suf))
          ($cj (sel:suffix-judg $cand-judg $call-suf)))
     (case $op
       ((branch
          (if (== $var "primary")
              (case (basis:map-fwd "True" $cm)
                (((Some $c-true)
                  (Some (gslt:formatted
                          "(= ({}:{} (\"{}\" $c $a $b)) (case ({}:{} $c) (((\"{}\") ({}:{} $a)) ($_gslt_u ({}:{} $b)))))"
                          ($prefix $dj $cand-ctor $prefix $cj $c-true $prefix $cj $prefix $cj))))
                 (None None)))
              (if (== $var "he")
                  (case ((basis:map-fwd "True" $cm) (basis:map-fwd "False" $cm))
                    ((((Some $c-true) (Some $c-false))
                      (Some (gslt:formatted
                              "(= ({}:{} (\"{}\" $c $a $b)) (case ({}:{} $c) (((\"{}\") ({}:{} $a)) ((\"{}\") ({}:{} $b)) ($_gslt_u (\"{}\" $_gslt_u $a $b)))))"
                              ($prefix $dj $cand-ctor $prefix $cj $c-true $prefix $cj $c-false $prefix $cj $cand-ctor))))
                     ($_ None)))
                  (if (== $var "petta-2")
                      (case (basis:map-fwd "True" $cm)
                        (((Some $c-true)
                          (Some (gslt:formatted
                                  "(= ({}:{} (\"{}\" $c $a)) (case ({}:{} $c) (((\"{}\") ({}:{} $a)) ($_gslt_u (empty)))))"
                                  ($prefix $dj $cand-ctor $prefix $cj $c-true $prefix $cj))))
                         (None None)))
                      None))))
        (return-value
          (Some (gslt:formatted "(= ({}:{} (\"{}\" $x)) (\"{}\" $x))" ($prefix $dj $cand-ctor $cand-ctor))))
        (return-scope
          (case ((basis:map-fwd "Return" $cm)
                 ((basis:map-fwd "NoReturn" $cm) (basis:map-fwd "isReturn" $jm)))
            ((((Some $c-ret) ((Some $c-noret) (Some $j-ir)))
              (Some (gslt:formatted
                      "(= ({}:{} (\"{}\" $body)) (let $u ({}:{} $body) (case $u (((\"{}\" $v) $v) ($other (if (== (collapse (let True ({}:{} $other) found)) ()) (\"{}\" $body $other) (empty)))))))"
                      ($prefix $dj $cand-ctor $prefix $cj $c-ret $prefix (sel:suffix-judg $j-ir $call-suf) $c-noret))))
             ($_ None))))
        (force
          (if (== $var "primary")
              (Some (gslt:formatted "(= ({}:{} (\"{}\" $a)) (let $t ({}:{} $a) ({}:{} $t)))"
                      ($prefix $dj $cand-ctor $prefix $cj $prefix $cj)))
              (if (== $var "he")
                  (case (basis:map-fwd "step" $jm)
                    (((Some $j-step)
                      (Some (gslt:formatted "(= ({}:{} (\"{}\" $a)) ({}:{} $a))"
                              ($prefix $dj $cand-ctor $prefix (sel:suffix-judg $j-step $call-suf)))))
                     (None None)))
                  None)))
        (failure
          (Some (gslt:formatted "(= ({}:{} (\"{}\")) (empty))" ($prefix $dj $cand-ctor))))
        (collect
          (case (basis:map-fwd "Bag" $cm)
            (((Some $c-bag)
              (Some (gslt:formatted
                      "(= ({}:{} (\"{}\" $a)) (collection:of \"{}\" (collection:bag (collapse ({}:{} $a)))))"
                      ($prefix $dj $cand-ctor $c-bag $prefix $cj))))
             (None None))))
        (first-success
          (if (sel:he-host? $dialect $def-suf)
              (Some (gslt:formatted
                      "(= ({}:{} (\"{}\" $a)) (let $xs (collapse ({}:{} $a)) (if (== $xs ()) (empty) (car-atom $xs))))"
                      ($prefix $dj $cand-ctor $prefix $cj)))
              (Some (gslt:formatted
                      "(= ({}:{} (\"{}\" $a)) (once ({}:{} $a)))"
                      ($prefix $dj $cand-ctor $prefix $cj)))))
        (sequence
          (if (== $var "primary")
              (case (basis:map-fwd "Quote" $cm)
                (((Some $c-quote)
                  (Some (gslt:formatted
                          "(= ({}:{} (\"{}\" $e $b)) (let $u ({}:{} $e) ({}:{} (binding:at $b (\"{}\" $u)))))"
                          ($prefix $dj $cand-ctor $prefix $cj $prefix $cand-judg $c-quote))))
                 (None None)))
              (if (== $var "he")
                  (Some (gslt:formatted
                          "(= ({}:{} (\"{}\" $e $b)) (let $u ({}:{} $e) ({}:{} (binding:at $b $u))))"
                          ($prefix $dj $cand-ctor $prefix $cj $prefix $cand-judg)))
                  None)))
        (sequence-first
          (case ((basis:map-fwd "Cons" $cm) (basis:map-fwd "discard" $jm))
            ((((Some $c-cons) (Some $j-disc))
              (Some (gslt:formatted
                      "(= ({}:{} (\"{}\" $xs)) (case $xs (((\"{}\" $first $rest) (let $v ({}:{} $first) (let True ({}:{} $rest) $v))) ($_ (empty)))))"
                      ($prefix $dj $cand-ctor $c-cons $prefix $cj $prefix (sel:suffix-judg $j-disc $call-suf)))))
             ($_ None))))
        (sequence-last
          (case (basis:map-fwd "prognItems" $jm)
            (((Some $j-pi)
              (Some (gslt:formatted "(= ({}:{} (\"{}\" $xs)) ({}:{} $xs))"
                      ($prefix $dj $cand-ctor $prefix (sel:suffix-judg $j-pi $call-suf)))))
             (None None))))
        (sequence-many
          (case (basis:map-fwd "evalBindings" $jm)
            (((Some $j-eb)
              (Some (gslt:formatted "(= ({}:{} (\"{}\" $bs)) ({}:{} $bs))"
                      ($prefix $dj $cand-ctor $prefix (sel:suffix-judg $j-eb $call-suf)))))
             (None None))))
        (invoke
          (if (== $var "held")
              (case (basis:map-fwd "callHeld" $jm)
                (((Some $j-ch)
                  (Some (gslt:formatted "(= ({}:{} (\"{}\" $f $args)) ({}:{} $f $args))"
                          ($prefix $dj $cand-ctor $prefix (sel:suffix-judg $j-ch $call-suf)))))
                 (None None)))
              (case ((basis:map-fwd "evalArgs" $jm) (basis:map-fwd "call" $jm))
                ((((Some $j-ea) (Some $j-call))
                  (Some (gslt:formatted "(= ({}:{} (\"{}\" $f $args)) (let $vals ({}:{} $args) ({}:{} $f $vals)))"
                          ($prefix $dj $cand-ctor $prefix (sel:suffix-judg $j-ea $call-suf) $prefix (sel:suffix-judg $j-call $call-suf)))))
                 ($_ None)))))
        (dispatch
          (if (== $var "held")
              (case ((basis:map-fwd "App" $cm) (basis:map-fwd "apply" $jm))
                ((((Some $c-app) (Some $j-app))
                  (Some (gslt:formatted
                          "(= ({}:{} (\"{}\" $a)) (let $u ({}:{} $a) (case $u (((\"{}\" $f $rawArgs) ({}:{} $f $rawArgs)) ($_ (empty))))))"
                          ($prefix $dj $cand-ctor $prefix $cj $c-app $prefix (sel:suffix-judg $j-app $call-suf)))))
                 ($_ None)))
              (case ((basis:map-fwd "dispatchArgs" $jm) (basis:map-fwd "apply" $jm))
                ((((Some $j-da) (Some $j-app))
                  (Some (gslt:formatted "(= ({}:{} (\"{}\" $f $args)) (let $vals ({}:{} $args) ({}:{} $f $vals)))"
                          ($prefix $dj $cand-ctor $prefix (sel:suffix-judg $j-da $call-suf) $prefix (sel:suffix-judg $j-app $call-suf)))))
                 ($_ None)))))
        (construct
          (case ((basis:map-fwd "callable" $jm) (basis:map-fwd "dataArgs" $jm))
            ((((Some $j-cb) (Some $j-da))
              (Some (gslt:formatted
                      "(= ({}:{} (\"{}\" $h $args)) (if (== (collapse (let True ({}:{} $h) found)) ()) (let $vals ({}:{} $args) (\"{}\" $h $vals)) (empty)))"
                      ($prefix $dj $cand-ctor $prefix (sel:suffix-judg $j-cb $call-suf) $prefix (sel:suffix-judg $j-da $call-suf) $cand-ctor))))
             ($_ None))))
        (match-branches
          (case ((basis:map-fwd "selectArm" $jm) (basis:map-fwd "selectEmpty" $jm))
            ((((Some $j-sa) (Some $j-se))
              (if (sel:he-host? $dialect $def-suf)
                  (Some (gslt:formatted
                          "(= ({}:{} (\"{}\" $scrut $arms)) (case (let $_gslt_u ({}:{} $scrut) (quote (\"__gslt_val\" $_gslt_u))) ((Empty ({}:{} $arms)) ((quote (\"__gslt_val\" $_gslt_v)) ({}:{} $_gslt_v $arms)))))"
                          ($prefix $dj $cand-ctor $prefix $cj $prefix (sel:suffix-judg $j-se $call-suf) $prefix (sel:suffix-judg $j-sa $call-suf))))
                  (Some (gslt:formatted
                          "(= ({}:{} (\"{}\" $scrut $arms)) (case (let $_gslt_u ({}:{} $scrut) (cons-atom \"__gslt_val\" (cons-atom $_gslt_u ()))) ((Empty ({}:{} $arms)) ((\"__gslt_val\" $_gslt_v) ({}:{} $_gslt_v $arms)))))"
                          ($prefix $dj $cand-ctor $prefix $cj $prefix (sel:suffix-judg $j-se $call-suf) $prefix (sel:suffix-judg $j-sa $call-suf))))))
             ($_ None))))
        (handle
          (if (== $var "primary")
              (case ((basis:map-fwd "evalK" $jm)
                     ((basis:map-fwd "KDone" $cm)
                      ((basis:map-fwd "FDone" $cm) (basis:map-fwd "HTop" $cm))))
                ((((Some $j-ek) ((Some $c-kd) ((Some $c-fd) (Some $c-ht))))
                  (Some (gslt:formatted
                          "(= ({}:{} $a) ({}:{} $a (\"{}\") (\"{}\") (\"{}\")))"
                          ($prefix $dj $prefix (sel:suffix-judg $j-ek $call-suf) $c-kd $c-fd $c-ht))))
                 ($_ None)))
              None))
        (ordered-choice
          (case (basis:map-fwd "Cons" $cm)
            (((Some $c-cons)
              (Some (gslt:formatted
                      "(= ({}:{} (\"{}\" $xs)) (case $xs (((\"{}\" $x $rest) (superpose (({}:{} $x) ({}:{} (\"{}\" $rest))))) ($_ (empty)))))"
                      ($prefix $dj $cand-ctor $c-cons $prefix $cj $prefix $cj $cand-ctor))))
             (None None))))
        ($_ None)))))

(= (sel:emit-native-eqn $dialect $op $var $prefix $cand-judg $cand-ctor $cm $jm)
   (sel:emit-native-eqn-sufs $dialect $op $var $prefix $cand-judg $cand-ctor $cm $jm "" ""))

(= (sel:plan-ctor-sufs $prefix $cand-doc $cand-judg $cand-ctor $dialect $def-suf $call-suf)
   (let $he-host? (sel:he-host? $dialect $def-suf)
     (case (if (not (basis:valid-doc? $cand-doc))
               (BasisFallbackV1 $cand-judg $cand-ctor InvalidDocument)
               (sel:try-entries-host $he-host? (basis:table-entries $dialect) $cand-doc $cand-judg $cand-ctor))
       (((BasisSelectV1 $op $var $j $c $strength $sm $cm $jm)
         (case (sel:emit-native-eqn-sufs $dialect $op $var $prefix $cand-judg $cand-ctor $cm $jm $def-suf $call-suf)
           (((Some $eqn)
             (if (== (get-type $eqn) String)
                 (BasisPlanV1 NativeOpcode $op $var $cand-ctor $strength $eqn $cm)
                 (BasisPlanV1 EquationFallback InvalidEmittedEquation $cand-ctor)))
            (None (BasisPlanV1 AdmittedNoEmitter $op $var $cand-ctor $strength $cm)))))
        ((BasisFallbackV1 $j $c $reason)
         (BasisPlanV1 EquationFallback $reason $cand-ctor))))))

(= (basis:plan-ctor $prefix $cand-doc $cand-judg $cand-ctor $dialect)
   (sel:plan-ctor-sufs $prefix $cand-doc $cand-judg $cand-ctor $dialect "" ""))

(= (basis:plan-op $op $prefix $cand-doc $cand-judg $cand-ctor $dialect)
   (case (basis:select-op $op $cand-doc $cand-judg $cand-ctor $dialect)
     (((BasisSelectV1 $op2 $var $j $c $strength $sm $cm $jm)
       (case (sel:emit-native-eqn $dialect $op2 $var $prefix $cand-judg $cand-ctor $cm $jm)
         (((Some $eqn)
           (if (== (get-type $eqn) String)
               (BasisPlanV1 NativeOpcode $op2 $var $cand-ctor $strength $eqn $cm)
               (BasisPlanV1 EquationFallback InvalidEmittedEquation $cand-ctor)))
          (None (BasisPlanV1 AdmittedNoEmitter $op2 $var $cand-ctor $strength $cm)))))
      ((BasisFallbackV1 $j $c $reason)
       (BasisPlanV1 EquationFallback $reason $cand-ctor)))))

; Plan every constructor in `$ctors` against the authoritative op-code table
; (returns an `LList` of `BasisPlanV1` entries).
(= (sel:plan-ctor-loaded $prefix $cand-doc $cand-judg $cand-ctor $dialect $loaded $def-suf $call-suf)
   (let $he-host? (sel:he-host? $dialect $def-suf)
     (case (if (not (basis:valid-doc? $cand-doc))
               (BasisFallbackV1 $cand-judg $cand-ctor InvalidDocument)
               (sel:try-loaded-host $he-host? $loaded $cand-doc $cand-judg $cand-ctor))
       (((BasisSelectV1 $op $var $j $c $strength $sm $cm $jm)
         (case (sel:emit-native-eqn-sufs $dialect $op $var $prefix $cand-judg $cand-ctor $cm $jm $def-suf $call-suf)
           (((Some $eqn)
             (if (== (get-type $eqn) String)
                 (BasisPlanV1 NativeOpcode $op $var $cand-ctor $strength $eqn $cm)
                 (BasisPlanV1 EquationFallback InvalidEmittedEquation $cand-ctor)))
            (None (BasisPlanV1 AdmittedNoEmitter $op $var $cand-ctor $strength $cm)))))
        ((BasisFallbackV1 $j $c $reason)
         (BasisPlanV1 EquationFallback $reason $cand-ctor))))))

(= (sel:plan-ctors-loaded $prefix $cand-doc $cand-judg $ctors $dialect $loaded $def-suf $call-suf)
   (case $ctors
     ((LNil LNil)
      ((LCons $c $rest)
        (LCons (sel:plan-ctor-loaded $prefix $cand-doc $cand-judg $c $dialect $loaded $def-suf $call-suf)
               (sel:plan-ctors-loaded $prefix $cand-doc $cand-judg $rest $dialect $loaded $def-suf $call-suf))))))

(= (sel:plan-ctors-sufs $prefix $cand-doc $cand-judg $ctors $dialect $def-suf $call-suf)
   (let $loaded (sel:load-entries (basis:table-entries $dialect))
     (sel:plan-ctors-loaded $prefix $cand-doc $cand-judg $ctors $dialect $loaded $def-suf $call-suf)))

(= (basis:plan-ctors $prefix $cand-doc $cand-judg $ctors $dialect)
   (sel:plan-ctors-sufs $prefix $cand-doc $cand-judg (basis:dedup (same:to-list $ctors)) $dialect "" ""))

(= (sel:has-head-suffix? $prefix $judg $suf $eqns)
   (let $probe (str:concat "(= (" (str:concat $prefix (str:concat ":" (str:concat $judg (str:concat $suf " ")))))
     (sel:any-starts-with? $probe $eqns)))

; Detect exact `(DefCall $def-suf $call-suf)` used by `gslt:to-metta` for `$prefix:$judg`:
;   - `DepthThreaded`: `-under` / `-under-raw` (carries extra depth argument; keep equations)
;   - `(DefCall "-normal-raw" "-normal")`: HE + normal-form
;   - `(DefCall "-raw" "")`: HE + lawless
;   - `(DefCall "-normal" "-normal")`: PeTTa + normal-form
;   - `(DefCall "" "")`: PeTTa + lawless
;   - `PrefixMismatch`: `$base-prog` has no equation for `$prefix:$judg` at all (never invent!)
(= (sel:detect-suffixes $prefix $judg $eqns)
   (if (or (sel:has-head-suffix? $prefix $judg "-under-raw" $eqns)
           (sel:has-head-suffix? $prefix $judg "-under" $eqns))
       DepthThreaded
       (if (sel:has-head-suffix? $prefix $judg "-normal-raw" $eqns)
           (DefCall "-normal-raw" "-normal")
           (if (sel:has-head-suffix? $prefix $judg "-raw" $eqns)
               (DefCall "-raw" "")
               (if (sel:has-head-suffix? $prefix $judg "-normal" $eqns)
                   (DefCall "-normal" "-normal")
                   (if (sel:has-head-suffix? $prefix $judg "" $eqns)
                       (DefCall "" "")
                       PrefixMismatch))))))

(= (sel:has-any-suffix? $prefix $judg $eqns)
   (not (== (sel:detect-suffixes $prefix $judg $eqns) PrefixMismatch)))

(= (sel:resolve-called $called $theory $judg $eqns)
   (case $called
     ((own $theory)
      ((texts $name)
       (let $terms (str:concat $name "-terms")
         (if (sel:has-any-suffix? $terms $judg $eqns) $terms $name)))
      ($name $name))))

(= (sel:any-eqn-replaced? $prefix $target-judg $c $repl-var? $eqns)
   (case $eqns
     ((LNil False)
      ((LCons $e $rest)
        (if (sel:eqn-is-replaced? $prefix $target-judg (LCons $c LNil) $repl-var? $e)
            True
            (sel:any-eqn-replaced? $prefix $target-judg $c $repl-var? $rest))))))

; Guard invariant: never emit a native replacement for `$c` unless `$eqns`
; actually contains at least one `$prefix:$target-judg` equation that it removes
; (except `failure`, whose basis has zero inferences and whose native equation
; returns `(empty)`).
(= (sel:guard-plans $prefix $target-judg $plans $eqns)
   (case $plans
     ((LNil LNil)
      ((LCons (BasisPlanV1 NativeOpcode $op $var $c $st $eqn $cm) $rest)
        (let $more (sel:guard-plans $prefix $target-judg $rest $eqns)
          (if (or (== $op failure)
                  (sel:any-eqn-replaced? $prefix $target-judg $c (== $op handle) $eqns))
              (LCons (BasisPlanV1 NativeOpcode $op $var $c $st $eqn $cm) $more)
              (LCons (BasisPlanV1 EquationFallback NoTargetEquation $c) $more))))
      ((LCons $other $rest)
        (LCons $other (sel:guard-plans $prefix $target-judg $rest $eqns))))))

(= (sel:fallback-all $ctors $reason)
   (case $ctors
     ((LNil LNil)
      ((LCons $c $rest) (LCons (BasisPlanV1 EquationFallback $reason $c) (sel:fallback-all $rest $reason))))))

(= (sel:any-starts-with? $probe $eqns)
   (case $eqns
     ((LNil False)
      ((LCons $e $rest) (if (str:starts-with $e $probe) True (sel:any-starts-with? $probe $rest))))))

; Extract only the emitted native equation strings from a list of `BasisPlanV1`.
(= (basis:native-equations $plans)
   (case $plans
     ((LNil LNil)
      ((LCons (BasisPlanV1 NativeOpcode $_op $_var $_c $_st $eqn $_cm) $rest)
        (LCons $eqn (basis:native-equations $rest)))
      ((LCons $_other $rest)
        (basis:native-equations $rest)))))

; Extract the constructor names whose native equations were selected.
(= (basis:native-ctors $plans)
   (case $plans
     ((LNil LNil)
      ((LCons (BasisPlanV1 NativeOpcode $_op $_var $c $_st $_eqn $_cm) $rest)
        (LCons $c (basis:native-ctors $rest)))
      ((LCons $_other $rest)
        (basis:native-ctors $rest)))))

; Filter out compiled `gslt:to-metta` equation strings for `$prefix:$judg`
; whose input-0 constructor is in `$native-ctors`, replacing them with the
; selected native op-code equations (preserving all helper, guard, and fallback rules!).
(= (sel:has-handle-native? $plans)
   (case $plans
     ((LNil False)
      ((LCons (BasisPlanV1 NativeOpcode handle $_var $_c $_st $_eqn $_cm) $_rest) True)
      ((LCons $_other $rest) (sel:has-handle-native? $rest)))))

(= (sel:eqn-is-replaced? $prefix $judg $native-ctors $replace-var-head? $eqn-str)
   (if (and $replace-var-head?
            (str:starts-with $eqn-str (str:concat "(= (" (str:concat $prefix (str:concat ":" (str:concat $judg " $"))))))
       True
       (case $native-ctors
         ((LNil False)
          ((LCons $c $rest)
            (let $head (str:concat "(= (" (str:concat $prefix (str:concat ":" (str:concat $judg (str:concat " (\"" (str:concat $c "\""))))))
              (if (str:starts-with $eqn-str $head)
                  True
                  (sel:eqn-is-replaced? $prefix $judg $rest False $eqn-str))))))))

(= (sel:filter-kept-eqns $prefix $judg $native-ctors $replace-var-head? $eqns)
   (case $eqns
     ((LNil LNil)
      ((LCons $e $rest)
        (if (sel:eqn-is-replaced? $prefix $judg $native-ctors $replace-var-head? $e)
            (sel:filter-kept-eqns $prefix $judg $native-ctors $replace-var-head? $rest)
            (LCons $e (sel:filter-kept-eqns $prefix $judg $native-ctors $replace-var-head? $rest)))))))

; Build a combined `MeTTa` program for `$theory`: uses `basis:plan-ctors` to
; emit native op-code equations for every matched constructor in `$ctors`
; (matching `gslt:to-metta`'s `-normal` / `-raw` / `-normal-raw` conventions
; while preserving HE `binding:answered` guards, refusing prefix mismatches
; without polluting any other prefix, and falling back cleanly on depth-threaded
; `-under` judgments). Pass an optional leading `$called` (`own`, `"Name"`, or
; `(texts "Name")`) when `$base-prog` was compiled with a custom prefix.
(= (basis:selected-program $file $theory $judg $ctors $dialect $base-prog)
   (basis:selected-program own $file $theory $judg $ctors $dialect $base-prog))

(= (basis:selected-program $called $file $theory $judg $ctors $dialect $base-prog)
   (let* (($doc (gslt:read-theory-in $file $theory LNil))
          ($clist (basis:dedup (same:to-list $ctors))))
     (case $base-prog
       (((MeTTa $orig-count $eqns)
         (let $prefix (sel:resolve-called $called $theory $judg $eqns)
           (case (sel:detect-suffixes $prefix $judg $eqns)
             ((DepthThreaded
               (SelectedProgramV1 (sel:fallback-all $clist DepthThreadedJudgment) (MeTTa $orig-count $eqns)))
              (PrefixMismatch
               (SelectedProgramV1 (sel:fallback-all $clist PrefixMismatch) (MeTTa $orig-count $eqns)))
              ((DefCall $def-suf $call-suf)
               (let* (($target-judg (sel:suffix-judg $judg $def-suf))
                      ($raw-plans (sel:plan-ctors-sufs $prefix $doc $judg $clist $dialect $def-suf $call-suf))
                      ($plans (sel:guard-plans $prefix $target-judg $raw-plans $eqns))
                      ($nat-eqns (basis:native-equations $plans))
                      ($nat-ctors (basis:native-ctors $plans))
                      ($repl-var (sel:has-handle-native? $plans))
                      ($kept (sel:filter-kept-eqns $prefix $target-judg $nat-ctors $repl-var $eqns))
                      ($merged (basis:append $nat-eqns $kept)))
                 (SelectedProgramV1 $plans (MeTTa $orig-count $merged))))))))
        ($other (SelectedProgramV1 (basis:plan-ctors $theory $doc $judg $clist $dialect) $other))))))

; ---- Pinned-identity theory equivalence for Goal 2 (e.g. `Numbers.module`) --
; `(basis:same-theory $cand-doc $ref-doc $judgments)`:
;   Checks that every inference of every judgment in `$judgments`, and every
;   judgment they transitively ask, is the same in `$cand-doc` and `$ref-doc`
;   up to variable renaming (preserving exact sort/constructor/judgment names,
;   judgment modes/sorts, constructor signatures & algebras, clause order where
;   order-sensitive under `once`, and checking zero interfering equations or
;   rewrites). Returns `True` or `(Difference $reason $detail)`.
;
; `(basis:same-theory-extensible $cand-doc $ref-doc $judgments)`:
;   Same check, except the root `$judgments` (e.g. `call` in `Numbers`) may
;   have additional candidate inferences (such as user-defined functions) ONLY
;   when every extra inference's input patterns are provably structurally
;   disjoint from every reference inference of that judgment! Transitively asked
;   helper judgments (`zAdd`, `zSub`, `zMul`, `zLess`, ...) remain strictly 1-to-1.

(= (same:to-list $xs)
   (case $xs
     ((LNil LNil)
      ((LCons $h $t) (LCons $h $t))
      ($_ (if (== $xs ()) LNil
              (if (== (get-metatype $xs) Expression)
                  (sel:tuple-to-list $xs)
                  (LCons $xs LNil)))))))

(= (same:collect-inf-ctors $th $infs)
   (basis:dedup (basis:infs-referenced-ctors $th $infs)))

(= (same:collect-inf-sorts-raw $th $infs)
   (case $infs
     ((LNil LNil)
      ((LCons (Inf $_n $ctx $_ps (judgment $j $_args)) $rest)
        (basis:append (basis:judg-sorts $j $th)
          (basis:append (same:ctx-sorts (basis:ctx-formals $ctx))
            (same:collect-inf-sorts-raw $th $rest)))))))

(= (same:collect-inf-sorts $th $infs)
   (basis:dedup (same:collect-inf-sorts-raw $th $infs)))

(= (same:ctx-sorts $fs)
   (case $fs
     ((LNil LNil)
      ((LCons ($_v $ty) $rest) (basis:append (basis:type-base-sorts $ty) (same:ctx-sorts $rest))))))

(= (same:collect-ctors-sorts-raw $ctors $th)
   (case $ctors
     ((LNil LNil)
      ((LCons $c $rest)
        (basis:append (basis:ctor-sorts $c $th) (same:collect-ctors-sorts-raw $rest $th))))))

(= (same:collect-ctors-sorts $ctors $th)
   (basis:dedup (same:collect-ctors-sorts-raw $ctors $th)))

(= (same:eqs-prem-judgs $eqs)
   (case $eqs
     ((LNil LNil)
      ((LCons (Eq $_n $_c $ps $_l $_r) $rest)
        (basis:append (basis:prems-judgs $ps) (same:eqs-prem-judgs $rest))))))

(= (same:rews-prem-judgs $rews)
   (case $rews
     ((LNil LNil)
      ((LCons (Rew $_n $_c $ps $_l $_r) $rest)
        (basis:append (basis:prems-judgs $ps) (same:rews-prem-judgs $rest))))))

(= (same:all-alg-names $terms)
   (case $terms
     ((LNil LNil)
      ((LCons (grule $n $_rs $_ps $alg $_rep) $rest)
        (let $more (same:all-alg-names $rest)
          (if (== $alg none) $more (LCons $n $more)))))))

; ---- Fast pinned-identity declaration & alpha-equivalence checks ------------
; Names (sorts, constructors, judgments) are pinned to themselves ($O(1)$ `==`
; instead of threading an 80-pair association list); only inference variables
; are alpha-renamed via `$vmap`.

(= (same:param-eq? $p1 $p2)
   (case ($p1 $p2)
     ((((psimple $_n1 $t1) (psimple $_n2 $t2)) (== (Key $t1) (Key $t2)))
      (((pabs $_b1 $_n1 $t1) (pabs $_b2 $_n2 $t2)) (== (Key $t1) (Key $t2)))
      (((pmulti $_b1 $_n1 $t1) (pmulti $_b2 $_n2 $t2)) (== (Key $t1) (Key $t2)))
      ($_ False))))

(= (same:params-eq? $ps1 $ps2)
   (case ($ps1 $ps2)
     (((LNil LNil) True)
      (((LCons $p1 $r1) (LCons $p2 $r2))
        (if (same:param-eq? $p1 $p2) (same:params-eq? $r1 $r2) False))
      ($_ False))))

(= (same:algebra-eq? $a1 $a2 $th-ref $th-cand)
   (case ($a1 $a2)
     (((none none) True)
      (((algebra $f1 none) (algebra $f2 none)) (== $f1 $f2))
      (((algebra $f1 (some $u1)) (algebra $f2 (some $u2)))
        (if (and (== $f1 $f2) (== $u1 $u2))
            (same:ctor-eq? $u1 $th-ref $th-cand)
            False))
      ($_ (== (Key $a1) (Key $a2))))))

(= (same:ctor-eq? $c (ThInfo $_s1 $t1 $_n1 $_j1 $_i1 $_e1 $_r1) (ThInfo $_s2 $t2 $_n2 $_j2 $_i2 $_e2 $_r2))
   (case ((basis:find-term $c $t1) (basis:find-term $c $t2))
     ((((Some (grule $_1 $rs1 $ps1 $a1 $_rep1)) (Some (grule $_2 $rs2 $ps2 $a2 $_rep2)))
       (if (and (== $rs1 $rs2) (same:params-eq? $ps1 $ps2))
           (same:algebra-eq? $a1 $a2
             (ThInfo $_s1 $t1 $_n1 $_j1 $_i1 $_e1 $_r1)
             (ThInfo $_s2 $t2 $_n2 $_j2 $_i2 $_e2 $_r2))
           False))
      ($_ False))))

(= (same:check-ctors-eq $ctors $th-ref $th-cand)
   (case $ctors
     ((LNil None)
      ((LCons $c $rest)
        (if (same:ctor-eq? $c $th-ref $th-cand)
            (same:check-ctors-eq $rest $th-ref $th-cand)
            (Some (Difference ConstructorMismatch $c)))))))

(= (same:check-judg-eq $j (ThInfo $_s1 $_t1 $_n1 $js1 $_i1 $_e1 $_r1) (ThInfo $_s2 $_t2 $_n2 $js2 $_i2 $_e2 $_r2))
   (case ((basis:find-judgment $j $js1) (basis:find-judgment $j $js2))
     ((((Some (JDecl $_1 (PortTelescope $h1 $ts1) $in1 $k1))
        (Some (JDecl $_2 (PortTelescope $h2 $ts2) $in2 $k2)))
       (if (and (== $in1 $in2)
                (and (== $k1 $k2)
                     (and (== (basis:len $h1) (basis:len $h2))
                          (== (Key $ts1) (Key $ts2)))))
           None
           (Some (Difference JudgmentSignatureMismatch $j))))
      ($_ (Some (Difference JudgmentSignatureMismatch $j))))))

; Pinned-identity variable/pattern/premise alpha-matcher (threads only `$vmap`).
(= (same:mvar $v1 $v2 $ctx1 $ctx2 $vmap)
   (case (basis:bind-bij $v1 $v2 $vmap)
     ((None LNil)
      ((Some $vm2)
        (case ((basis:ctx-sort $v1 $ctx1) (basis:ctx-sort $v2 $ctx2))
          ((((Some $ty1) (Some $ty2))
            (if (== (Key $ty1) (Key $ty2)) (LCons $vm2 LNil) LNil))
           ((None None) (LCons $vm2 LNil))
           ($_ LNil)))))))

(= (same:mrest $r1 $r2 $ctx1 $ctx2 $vmap)
   (case ($r1 $r2)
     (((none none) (LCons $vmap LNil))
      (((some $v1) (some $v2)) (same:mvar $v1 $v2 $ctx1 $ctx2 $vmap))
      ($_ LNil))))

(= (same:restore-vms $v1 $v2 $vms $vm-outer)
   (case $vms
     ((LNil LNil)
      ((LCons $vm-in $more)
        (let* (($stripped (basis:unbind-pair $v1 $v2 $vm-in))
               ($with1 (basis:reinsert-fwd $v1 $vm-outer $stripped))
               ($with2 (basis:reinsert-rev $v2 $vm-outer $with1)))
          (LCons $with2 (same:restore-vms $v1 $v2 $more $vm-outer)))))))

(= (same:mpat-pair-from $vms $a1 $a2 $th1 $th2 $ctx1 $ctx2)
   (case $vms
     ((LNil LNil)
      ((LCons $vm $more)
        (basis:append
          (same:mpat $a1 $a2 $th1 $th2 $ctx1 $ctx2 $vm)
          (same:mpat-pair-from $more $a1 $a2 $th1 $th2 $ctx1 $ctx2))))))

(= (same:mpats-from $vms $ps1 $ps2 $th1 $th2 $ctx1 $ctx2)
   (case $vms
     ((LNil LNil)
      ((LCons $vm $more)
        (basis:append
          (same:mpats $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $vm)
          (same:mpats-from $more $ps1 $ps2 $th1 $th2 $ctx1 $ctx2))))))

(= (same:mpats $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $vmap)
   (case ($ps1 $ps2)
     (((LNil LNil) (LCons $vmap LNil))
      (((LCons $p1 $r1) (LCons $p2 $r2))
        (same:mpats-from
          (same:mpat $p1 $p2 $th1 $th2 $ctx1 $ctx2 $vmap)
          $r1 $r2 $th1 $th2 $ctx1 $ctx2))
      ($_ LNil))))

(= (same:try-pair-pat $p1 $ps1-rest $ps2-all $idx $ps2-scan $th1 $th2 $ctx1 $ctx2 $vmap)
   (case $ps2-scan
     ((LNil LNil)
      ((LCons $p2 $more)
        (basis:append
          (same:mpat-bag-from
            (same:mpat $p1 $p2 $th1 $th2 $ctx1 $ctx2 $vmap)
            $ps1-rest (basis:drop-at $idx $ps2-all) $th1 $th2 $ctx1 $ctx2)
          (same:try-pair-pat $p1 $ps1-rest $ps2-all (+ $idx 1) $more $th1 $th2 $ctx1 $ctx2 $vmap))))))

(= (same:mpat-bag-from $vms $ps1 $ps2 $th1 $th2 $ctx1 $ctx2)
   (case $vms
     ((LNil LNil)
      ((LCons $vm $more)
        (basis:append
          (same:mpat-bag $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $vm)
          (same:mpat-bag-from $more $ps1 $ps2 $th1 $th2 $ctx1 $ctx2))))))

(= (same:mpat-bag $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $vmap)
   (case ($ps1 $ps2)
     (((LNil LNil) (LCons $vmap LNil))
      (((LCons $p1 $r1) $ne2)
        (if (== (basis:len (LCons $p1 $r1)) (basis:len $ne2))
            (same:try-pair-pat $p1 $r1 $ne2 0 $ne2 $th1 $th2 $ctx1 $ctx2 $vmap)
            LNil))
      ($_ LNil))))

(= (same:mpat $p1 $p2 $th1 $th2 $ctx1 $ctx2 $vmap)
   (let* (($n1 (basis:norm-nullary $p1 $ctx1 $vmap left $th1))
          ($n2 (basis:norm-nullary $p2 $ctx2 $vmap right $th2)))
     (case ($n1 $n2)
       ((((NullRef $c1) (NullRef $c2))
          (if (== $c1 $c2) (LCons $vmap LNil) LNil))
        (((VarRef $x1) (VarRef $x2))
          (same:mvar $x1 $x2 $ctx1 $ctx2 $vmap))
        (((bvar $i1) (bvar $i2))
          (if (== $i1 $i2) (LCons $vmap LNil) LNil))
        (((strlit $s1) (strlit $s2))
          (if (== $s1 $s2) (LCons $vmap LNil) LNil))
        (((intlit $i1) (intlit $i2))
          (if (== $i1 $i2) (LCons $vmap LNil) LNil))
        (((lambda $_n1 $b1) (lambda $_n2 $b2))
          (same:mpat $b1 $b2 $th1 $th2 $ctx1 $ctx2 $vmap))
        (((mlambda $k1 $_n1 $b1) (mlambda $k2 $_n2 $b2))
          (if (== $k1 $k2) (same:mpat $b1 $b2 $th1 $th2 $ctx1 $ctx2 $vmap) LNil))
        (((subst $b1 $a1) (subst $b2 $a2))
          (same:mpat-pair-from
            (same:mpat $b1 $b2 $th1 $th2 $ctx1 $ctx2 $vmap)
            $a1 $a2 $th1 $th2 $ctx1 $ctx2))
        (((coll $k1 $es1 $r1) (coll $k2 $es2 $r2))
          (if (== $k1 $k2)
              (let $rst (same:mrest $r1 $r2 $ctx1 $ctx2 $vmap)
                (if (== $k1 vec)
                    (same:mpats-from $rst $es1 $es2 $th1 $th2 $ctx1 $ctx2)
                    (same:mpat-bag-from $rst $es1 $es2 $th1 $th2 $ctx1 $ctx2)))
              LNil))
        (((apply $c1 $args1) (apply $c2 $args2))
          (if (== $c1 $c2)
              (same:mpats $args1 $args2 $th1 $th2 $ctx1 $ctx2 $vmap)
              LNil))
        ($_ LNil)))))

(= (same:mproving-sides $op $l1 $r1 $l2 $r2 $th1 $th2 $ctx1 $ctx2 $vmap)
   (let $direct
        (same:mpat-pair-from
          (same:mpat $l1 $l2 $th1 $th2 $ctx1 $ctx2 $vmap)
          $r1 $r2 $th1 $th2 $ctx1 $ctx2)
     (if (or (== $op "=") (== $op "/="))
         (basis:append $direct
           (same:mpat-pair-from
             (same:mpat $l1 $r2 $th1 $th2 $ctx1 $ctx2 $vmap)
             $r1 $l2 $th1 $th2 $ctx1 $ctx2))
         $direct)))

(= (same:mprem $p1 $p2 $th1 $th2 $ctx1 $ctx2 $vmap)
   (case ($p1 $p2)
     ((((judgment $j1 $a1) (judgment $j2 $a2))
        (if (== $j1 $j2)
            (same:mpats $a1 $a2 $th1 $th2 $ctx1 $ctx2 $vmap)
            LNil))
      (((proving $op1 $s1a $s1b $l1 $r1) (proving $op2 $s2a $s2b $l2 $r2))
        (if (and (== $op1 $op2)
                 (and (== (Key $s1a) (Key $s2a)) (== (Key $s1b) (Key $s2b))))
            (same:mproving-sides $op1 $l1 $r1 $l2 $r2 $th1 $th2 $ctx1 $ctx2 $vmap)
            LNil))
      (((absent $c1) (absent $c2))
        (same:mprem $c1 $c2 $th1 $th2 $ctx1 $ctx2 $vmap))
      (((onceof $c1) (onceof $c2))
        (same:mprem $c1 $c2 $th1 $th2 $ctx1 $ctx2 $vmap))
      (((collecting $vs1 $v1 $c1) (collecting $vs2 $v2 $c2))
        (case (same:mvar $vs1 $vs2 $ctx1 $ctx2 $vmap)
          (((LCons $vm1 $_rest)
            (let* (($local-vm (LCons (Pair $v1 $v2) (basis:unbind-pair $v1 $v2 $vm1)))
                   ($ctx1-sh (basis:ctx-drop $v1 $ctx1))
                   ($ctx2-sh (basis:ctx-drop $v2 $ctx2)))
              (same:restore-vms $v1 $v2
                (same:mprem $c1 $c2 $th1 $th2 $ctx1-sh $ctx2-sh $local-vm)
                $vm1)))
           (LNil LNil))))
      (((opening $_h1 $ty1 $body1) (opening $_h2 $ty2 $body2))
        (if (== (Key $ty1) (Key $ty2))
            (same:mprems $body1 $body2 $th1 $th2 $ctx1 $ctx2 $vmap)
            LNil))
      (((assuming $f1 $body1) (assuming $f2 $body2))
        (same:mprems-from
          (same:mprem $f1 $f2 $th1 $th2 $ctx1 $ctx2 $vmap)
          $body1 $body2 $th1 $th2 $ctx1 $ctx2))
      ($_ LNil))))

(= (same:mprems-from $vms $ps1 $ps2 $th1 $th2 $ctx1 $ctx2)
   (case $vms
     ((LNil LNil)
      ((LCons $vm $more)
        (basis:append
          (same:mprems $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $vm)
          (same:mprems-from $more $ps1 $ps2 $th1 $th2 $ctx1 $ctx2))))))

(= (same:mprems $ps1 $ps2 $th1 $th2 $ctx1 $ctx2 $vmap)
   (case ($ps1 $ps2)
     (((LNil LNil) (LCons $vmap LNil))
      (((LCons $p1 $r1) (LCons $p2 $r2))
        (same:mprems-from
          (same:mprem $p1 $p2 $th1 $th2 $ctx1 $ctx2 $vmap)
          $r1 $r2 $th1 $th2 $ctx1 $ctx2))
      ($_ LNil))))

; Single-inference pinned alpha-match with O(1) exact-AST fast path!
(= (same:inf-matches? (Inf $_n1 $ctx1 $prems1 $conc1) (Inf $_n2 $ctx2 $prems2 $conc2) $th-ref $th-cand)
   (if (and (== (Key $conc1) (Key $conc2))
            (and (== (Key $prems1) (Key $prems2))
                 (== (Key $ctx1) (Key $ctx2))))
       True
       (not (== (same:mprems-from
                  (same:mprem $conc1 $conc2 $th-ref $th-cand $ctx1 $ctx2 LNil)
                  $prems1 $prems2 $th-ref $th-cand $ctx1 $ctx2)
                LNil))))

(= (same:eq-matches? (Eq $_n1 $ctx1 $ps1 $l1 $r1) (Eq $_n2 $ctx2 $ps2 $l2 $r2) $th-ref $th-cand)
   (not (== (same:mprems-from
              (same:mproving-sides "=" $l1 $r1 $l2 $r2 $th-ref $th-cand $ctx1 $ctx2 LNil)
              $ps1 $ps2 $th-ref $th-cand $ctx1 $ctx2)
            LNil)))

(= (same:rew-matches? (Rew $_n1 $ctx1 $ps1 $l1 $r1) (Rew $_n2 $ctx2 $ps2 $l2 $r2) $th-ref $th-cand)
   (not (== (same:mprems-from
              (same:mproving-sides "~>" $l1 $r1 $l2 $r2 $th-ref $th-cand $ctx1 $ctx2 LNil)
              $ps1 $ps2 $th-ref $th-cand $ctx1 $ctx2)
            LNil)))

(= (same:find-eq-idx $e1 $es2 $idx $th-ref $th-cand)
   (case $es2
     ((LNil None)
      ((LCons $e2 $rest)
        (if (same:eq-matches? $e1 $e2 $th-ref $th-cand)
            (Some $idx)
            (same:find-eq-idx $e1 $rest (+ $idx 1) $th-ref $th-cand))))))

(= (same:match-eq-sets $es1 $es2 $th-ref $th-cand)
   (case ($es1 $es2)
     (((LNil LNil) True)
      (((LCons $e1 $rest1) $ne2)
        (if (== (basis:len (LCons $e1 $rest1)) (basis:len $ne2))
            (case (same:find-eq-idx $e1 $ne2 0 $th-ref $th-cand)
              ((None False)
               ((Some $idx) (same:match-eq-sets $rest1 (basis:drop-at $idx $ne2) $th-ref $th-cand))))
            False))
      ($_ False))))

(= (same:find-rew-idx $r1 $rs2 $idx $th-ref $th-cand)
   (case $rs2
     ((LNil None)
      ((LCons $r2 $rest)
        (if (same:rew-matches? $r1 $r2 $th-ref $th-cand)
            (Some $idx)
            (same:find-rew-idx $r1 $rest (+ $idx 1) $th-ref $th-cand))))))

(= (same:match-rew-sets $rs1 $rs2 $th-ref $th-cand)
   (case ($rs1 $rs2)
     (((LNil LNil) True)
      (((LCons $r1 $rest1) $ne2)
        (if (== (basis:len (LCons $r1 $rest1)) (basis:len $ne2))
            (case (same:find-rew-idx $r1 $ne2 0 $th-ref $th-cand)
              ((None False)
               ((Some $idx) (same:match-rew-sets $rest1 (basis:drop-at $idx $ne2) $th-ref $th-cand))))
            False))
      ($_ False))))

; Fast-path: try matching same-named candidate inference first ($O(1)$ on unchanged
; theories!), then fall back to scanning remaining candidates of the same judgment.
(= (same:find-by-name-idx $name $cands $idx)
   (case $cands
     ((LNil None)
      ((LCons (Inf $n $_c $_p $_g) $rest)
        (if (== $n $name) (Some (Pair $idx (Inf $n $_c $_p $_g)))
            (same:find-by-name-idx $name $rest (+ $idx 1)))))))

(= (same:scan-matching-inf $inf-ref $cands $idx $th-ref $th-cand)
   (case $cands
     ((LNil None)
      ((LCons $inf-cand $rest)
        (if (same:inf-matches? $inf-ref $inf-cand $th-ref $th-cand)
            (Some $idx)
            (same:scan-matching-inf $inf-ref $rest (+ $idx 1) $th-ref $th-cand))))))

(= (same:pick-matching-inf $inf-ref $cands $th-ref $th-cand)
   (let (Inf $rname $_c $_p $_g) $inf-ref
     (case (same:find-by-name-idx $rname $cands 0)
       (((Some (Pair $idx $cand-same))
         (if (same:inf-matches? $inf-ref $cand-same $th-ref $th-cand)
             (Some $idx)
             (same:scan-matching-inf $inf-ref $cands 0 $th-ref $th-cand)))
        (None (same:scan-matching-inf $inf-ref $cands 0 $th-ref $th-cand))))))

(= (same:match-infs-bag $j $refs $cands $th-ref $th-cand)
   (case $refs
     ((LNil (OkLeftover $cands))
      ((LCons $inf-ref $rest-ref)
        (case (same:pick-matching-inf $inf-ref $cands $th-ref $th-cand)
          ((None
            (let (Inf $rname $_c $_p $_g) $inf-ref
              (Difference MissingInference ($j $rname))))
           ((Some $idx)
            (same:match-infs-bag $j $rest-ref (basis:drop-at $idx $cands) $th-ref $th-cand))))))))

; ---- Provable structural disjointness of input patterns ---------------------
; Conservative & sound: returns `False` ONLY when a concrete constructor clash
; proves the two patterns cannot unify (lexical variables and algebra-bearing
; constructors ALWAYS overlap!).

(= (same:take-n $n $xs)
   (if (<= $n 0) LNil
       (case $xs
         ((LNil LNil)
          ((LCons $h $t) (LCons $h (same:take-n (- $n 1) $t)))))))

(= (same:pat-head-form $p $ctx $th $alg-names)
   (case $p
     (((apply $c $args)
       (if (basis:mem $c $alg-names) AnyForm (CtorForm $c $args)))
      ((fvar $x)
       (if (basis:is-nullary-ref? $x $ctx $th)
           (if (basis:mem $x $alg-names) AnyForm (CtorForm $x LNil))
           AnyForm))
      ($_ AnyForm))))

(= (same:pats-overlap? $p1 $ctx1 $th1 $a1 $p2 $ctx2 $th2 $a2)
   (case ((same:pat-head-form $p1 $ctx1 $th1 $a1) (same:pat-head-form $p2 $ctx2 $th2 $a2))
     ((((CtorForm $c1 $as1) (CtorForm $c2 $as2))
       (if (and (== $c1 $c2) (== (basis:len $as1) (basis:len $as2)))
           (same:pat-lists-overlap? $as1 $ctx1 $th1 $a1 $as2 $ctx2 $th2 $a2)
           False))
      ($_ True))))

(= (same:pat-lists-overlap? $ps1 $ctx1 $th1 $a1 $ps2 $ctx2 $th2 $a2)
   (case ($ps1 $ps2)
     (((LNil LNil) True)
      (((LCons $p1 $r1) (LCons $p2 $r2))
        (if (same:pats-overlap? $p1 $ctx1 $th1 $a1 $p2 $ctx2 $th2 $a2)
            (same:pat-lists-overlap? $r1 $ctx1 $th1 $a1 $r2 $ctx2 $th2 $a2)
            False))
      ($_ True))))

(= (same:inf-inputs $in-arity (Inf $_n $ctx $_ps (judgment $_j $args)))
   (Pair $ctx (same:take-n $in-arity $args)))

(= (same:infs-overlap? $in-arity $i1 $th1 $a1 $i2 $th2 $a2)
   (let* (((Pair $ctx1 $ins1) (same:inf-inputs $in-arity $i1))
          ((Pair $ctx2 $ins2) (same:inf-inputs $in-arity $i2)))
     (same:pat-lists-overlap? $ins1 $ctx1 $th1 $a1 $ins2 $ctx2 $th2 $a2)))

; Dispatch-head (`arg_0`) overlap for root extensions: if `in-arity == 0`,
; every extra inference overlaps; otherwise `arg_0` must be provably disjoint
; from every reference clause's `arg_0` so wrong-arity or ill-typed calls on
; an existing reference operator head (e.g. `(+ True True)`) cannot be hijacked.
(= (same:head-infs-overlap? $in-arity $i1 $th1 $a1 $i2 $th2 $a2)
   (if (<= $in-arity 0)
       True
       (let* (((Pair $ctx1 $ins1) (same:inf-inputs $in-arity $i1))
              ((Pair $ctx2 $ins2) (same:inf-inputs $in-arity $i2)))
         (case ($ins1 $ins2)
           ((((LCons $p1 $_r1) (LCons $p2 $_r2)) (same:pats-overlap? $p1 $ctx1 $th1 $a1 $p2 $ctx2 $th2 $a2))
            ($_ True))))))

(= (same:any-pair-overlaps? $in-arity $infs $th $algs)
   (case $infs
     ((LNil False)
      ((LCons $i $rest)
        (if (same:hits-any-inf? $in-arity $i $th $algs $rest $th $algs)
            True
            (same:any-pair-overlaps? $in-arity $rest $th $algs))))))

(= (same:hits-any-inf? $in-arity $i1 $th1 $a1 $infs2 $th2 $a2)
   (case $infs2
     ((LNil False)
      ((LCons $i2 $rest)
        (if (same:infs-overlap? $in-arity $i1 $th1 $a1 $i2 $th2 $a2)
            True
            (same:hits-any-inf? $in-arity $i1 $th1 $a1 $rest $th2 $a2))))))

(= (same:hits-any-head? $in-arity $c $th-cand $a-cand $refs $th-ref $a-ref)
   (case $refs
     ((LNil False)
      ((LCons $r $rest)
        (if (same:head-infs-overlap? $in-arity $c $th-cand $a-cand $r $th-ref $a-ref)
            True
            (same:hits-any-head? $in-arity $c $th-cand $a-cand $rest $th-ref $a-ref))))))

; Partition candidate clauses into `(PartRel $rel $has-ext?)` preserving exact
; original order of `$rel`, where every dropped clause is provably head-disjoint
; from every reference clause.
(= (same:partition-by-head $in-arity $cands $refs $th-cand $a-cand $th-ref $a-ref)
   (case $cands
     ((LNil (PartRel LNil False))
      ((LCons $c $rest)
        (let (PartRel $rel-rest $ext-rest) (same:partition-by-head $in-arity $rest $refs $th-cand $a-cand $th-ref $a-ref)
          (if (same:hits-any-head? $in-arity $c $th-cand $a-cand $refs $th-ref $a-ref)
              (PartRel (LCons $c $rel-rest) $ext-rest)
              (PartRel $rel-rest True)))))))

(= (same:index-list $xs $idx)
   (case $xs
     ((LNil LNil)
      ((LCons $h $t) (LCons (Pair $idx $h) (same:index-list $t (+ $idx 1)))))))

(= (same:take-earliest-match $inf-ref $indexed $th-ref $th-cand)
   (case $indexed
     ((LNil None)
      ((LCons (Pair $pos $cand) $rest)
        (if (same:inf-matches? $inf-ref $cand $th-ref $th-cand)
            (Some (Pair $pos $rest))
            (case (same:take-earliest-match $inf-ref $rest $th-ref $th-cand)
              ((None None)
               ((Some (Pair $p2 $rem)) (Some (Pair $p2 (LCons (Pair $pos $cand) $rem)))))))))))

(= (same:match-infs-indexed $j $refs $indexed $th-ref $th-cand)
   (case $refs
     ((LNil (OkIndexed LNil $indexed))
      ((LCons $inf-ref $rest-ref)
        (case (same:take-earliest-match $inf-ref $indexed $th-ref $th-cand)
          ((None
            (let (Inf $rname $_c $_p $_g) $inf-ref
              (Difference MissingInference ($j $rname))))
           ((Some (Pair $pos $rem))
            (case (same:match-infs-indexed $j $rest-ref $rem $th-ref $th-cand)
              (((OkIndexed $pairs $leftover) (OkIndexed (LCons (Pair $inf-ref $pos) $pairs) $leftover))
               ($diff $diff))))))))))

(= (same:check-one-order $j $in-arity $r1 $p1 $rest $th-ref $a-ref)
   (case $rest
     ((LNil None)
      ((LCons (Pair $r2 $p2) $more)
        (if (and (same:infs-overlap? $in-arity $r1 $th-ref $a-ref $r2 $th-ref $a-ref) (> $p1 $p2))
            (let (Inf $rname $_c $_p $_g) $r1
              (Some (Difference ClauseOrderOrInferenceMismatch ($j $rname))))
            (same:check-one-order $j $in-arity $r1 $p1 $more $th-ref $a-ref))))))

(= (same:check-overlap-order $j $in-arity $pairs $th-ref $a-ref)
   (case $pairs
     ((LNil None)
      ((LCons (Pair $r1 $p1) $rest)
        (case (same:check-one-order $j $in-arity $r1 $p1 $rest $th-ref $a-ref)
          (((Some $diff) (Some $diff))
           (None (same:check-overlap-order $j $in-arity $rest $th-ref $a-ref))))))))

(= (same:judg-in-arity $j (ThInfo $_s $_t $_n $js $_i $_e $_r))
   (case (basis:find-judgment $j $js)
     (((Some (JDecl $_1 $_pt $in $_k)) $in)
      (None 0))))

; ---- Recursive judgment closure check ---------------------------------------

(= (same:check-one-judg $ext-root? $j $th-ref $a-ref $th-cand $a-cand)
   (case (same:check-judg-eq $j $th-ref $th-cand)
     (((Some $diff) $diff)
      (None
        (let* (((ThInfo $_s1 $_t1 $_n1 $_j1 $all-ref $_e1 $_r1) $th-ref)
               ((ThInfo $_s2 $_t2 $_n2 $_j2 $all-cand $_e2 $_r2) $th-cand)
               ($r-infs (basis:infs-of-judg $j $all-ref))
               ($c-infs (basis:infs-of-judg $j $all-cand))
               ($in-ar (same:judg-in-arity $j $th-ref))
               ((PartRel $c-rel $has-ext?)
                (if $ext-root?
                    (same:partition-by-head $in-ar $c-infs $r-infs $th-cand $a-cand $th-ref $a-ref)
                    (PartRel $c-infs False)))
               ($has-overlap (same:any-pair-overlaps? $in-ar $r-infs $th-ref $a-ref)))
          (if $has-overlap
              (case (same:match-infs-indexed $j $r-infs (same:index-list $c-rel 0) $th-ref $th-cand)
                (((OkIndexed $pairs $leftover)
                  (case $leftover
                    ((LNil
                      (case (same:check-overlap-order $j $in-ar $pairs $th-ref $a-ref)
                        ((None (OkJudg $r-infs $has-ext?))
                         ((Some $diff) $diff))))
                     ((LCons (Pair $_idx (Inf $ename $_1 $_2 $_3)) $_more)
                      (if $ext-root?
                          (Difference OverlappingExtension ($j $ename))
                          (Difference ExtraInference ($j $ename)))))))
                 ($diff $diff)))
              (case (same:match-infs-bag $j $r-infs $c-rel $th-ref $th-cand)
                (((OkLeftover $leftover)
                  (case $leftover
                    ((LNil (OkJudg $r-infs $has-ext?))
                     ((LCons (Inf $ename $_1 $_2 $_3) $_more)
                      (if $ext-root?
                          (Difference OverlappingExtension ($j $ename))
                          (Difference ExtraInference ($j $ename)))))))
                 ($diff $diff)))))))))

(= (same:check-ext-non-recursive $ext-used $all-asked)
   (case $ext-used
     ((LNil None)
      ((LCons $j $rest)
        (if (basis:mem $j $all-asked)
            (Some (Difference RecursiveExtensibleRoot $j))
            (same:check-ext-non-recursive $rest $all-asked))))))

(= (same:queue-new $cand $seen $queue)
   (case $cand
     ((LNil $queue)
      ((LCons $j $rest)
        (if (or (basis:mem $j $seen) (basis:mem $j $queue))
            (same:queue-new $rest $seen $queue)
            (same:queue-new $rest $seen (LCons $j $queue)))))))

(= (same:walk-closure $ext-roots $queue $seen $acc-infs $ext-used $asked-acc $th-ref $a-ref $th-cand $a-cand)
   (case $queue
     ((LNil (OkClosure $acc-infs $ext-used $asked-acc))
      ((LCons $j $rest)
        (let $is-ext (basis:mem $j $ext-roots)
          (case (same:check-one-judg $is-ext $j $th-ref $a-ref $th-cand $a-cand)
            (((OkJudg $matched-ref $has-ext?)
              (let* (($asked (basis:dedup (basis:infs-prem-judgs $matched-ref)))
                     ($seen2 (LCons $j $seen))
                     ($queue2 (same:queue-new $asked $seen2 $rest))
                     ($ext2 (if $has-ext? (LCons $j $ext-used) $ext-used)))
                (same:walk-closure $ext-roots $queue2 $seen2 (basis:append $matched-ref $acc-infs)
                  $ext2 (basis:append $asked $asked-acc) $th-ref $a-ref $th-cand $a-cand)))
             ($diff $diff))))))))

(= (same:check-core $extensible? $cand-doc $ref-doc $judgments)
   (if (not (basis:valid-doc? $cand-doc))
       (Difference InvalidDocument candidate)
       (if (not (basis:valid-doc? $ref-doc))
           (Difference InvalidDocument reference)
           (let* (($jlist (basis:dedup (same:to-list $judgments)))
                  ($th-ref (basis:summarize $ref-doc))
                  ($th-cand (basis:summarize $cand-doc))
                  ((ThInfo $_s1 $t-ref $_n1 $_j1 $_i1 $eqs-ref $rews-ref) $th-ref)
                  ((ThInfo $_s2 $t-cand $_n2 $_j2 $_i2 $eqs-cand $rews-cand) $th-cand)
                  ($a-ref (same:all-alg-names $t-ref))
                  ($a-cand (same:all-alg-names $t-cand))
                  ($ext-roots (if $extensible? $jlist LNil)))
             (case (same:walk-closure $ext-roots $jlist LNil LNil LNil LNil $th-ref $a-ref $th-cand $a-cand)
               (((OkClosure $ref-infs $ext-used $asked-infs)
                 (let* (($ctors (same:collect-inf-ctors $th-ref $ref-infs))
                        ($sorts0 (basis:dedup (basis:append (same:collect-inf-sorts $th-ref $ref-infs)
                                                            (same:collect-ctors-sorts $ctors $th-ref))))
                        ($sorts (basis:close-sorts-trans $sorts0 (basis:append $t-ref $t-cand)))
                        ($alg-r (basis:algebra-ctors-on-sorts $sorts $t-ref))
                        ($alg-c (basis:algebra-ctors-on-sorts $sorts $t-cand)))
                   (case (same:check-ctors-eq $ctors $th-ref $th-cand)
                     (((Some $diff) $diff)
                      (None
                        (if (not (== (basis:len $alg-r) (basis:len $alg-c)))
                            (Difference AffectedByConstructorAlgebra (Pair $alg-r $alg-c))
                            (case (same:check-ctors-eq (basis:dedup (basis:append $alg-r $alg-c)) $th-ref $th-cand)
                              (((Some $_adiff) (Difference AffectedByConstructorAlgebra (Pair $alg-r $alg-c)))
                               (None
                                 (let* (($aff-eqs-r (basis:filter-affecting-eqs $sorts $ctors $th-ref $eqs-ref))
                                        ($aff-eqs-c (basis:filter-affecting-eqs $sorts $ctors $th-cand $eqs-cand))
                                        ($aff-rews-r (basis:filter-affecting-rews $sorts $ctors $th-ref $rews-ref))
                                        ($aff-rews-c (basis:filter-affecting-rews $sorts $ctors $th-cand $rews-cand))
                                        ($all-asked (basis:dedup (basis:append $asked-infs
                                                                   (basis:append (same:eqs-prem-judgs $aff-eqs-r)
                                                                                 (same:rews-prem-judgs $aff-rews-r))))))
                                   (case (same:check-ext-non-recursive $ext-used $all-asked)
                                     (((Some $diff) $diff)
                                      (None
                                        (if (not (same:match-eq-sets $aff-eqs-r $aff-eqs-c $th-ref $th-cand))
                                            (Difference AffectedByEquation $sorts)
                                            (if (not (same:match-rew-sets $aff-rews-r $aff-rews-c $th-ref $th-cand))
                                                (Difference AffectedByRewrite $sorts)
                                                True)))))))))))))))
                ($diff $diff)))))))

; Strict equivalence on `$judgments` and every judgment they transitively ask.
(= (basis:same-theory $cand-doc $ref-doc $judgments)
   (same:check-core False $cand-doc $ref-doc $judgments))

; Equivalence allowing provably input-disjoint extra inferences on root `$judgments`
; (e.g. user-defined functions on `call` extending `Numbers.module`), while keeping
; all reference inferences and all transitively asked helpers strictly identical.
(= (basis:same-theory-extensible $cand-doc $ref-doc $judgments)
   (same:check-core True $cand-doc $ref-doc $judgments))
